import WUP.FermionicPool.Table3ShotsBase
namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-! ### 1.5 Zero-HOAS `SRamProg` Majorana-Braid Permutation & Sign Tracker (`sramBraidTrack`) -/

/-- Zero-HOAS `SRamProg` computing BOTH `a = π(c₀)` (into `rCur`) and the exact braid-sign bit
    `decide (majoranaSwapListSign (fisherYatesSwaps m tup) (π c₀) = -1)` (into `rFlip`)
    by unwinding the `m` Fisher-Yates swaps stored at `mem[fyBase .. fyBase + m - 1]` (`0` coins,
    `O(m * (clog M + W))` bitOps)! -/
def sramBraidTrack {R M_mem W : ℕ} (m fyBase c0 : ℕ)
    (rCur rFlip rK rAddr rTup rV rCmp1 rCmp2 rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rCur (sramWrap W c0)),
    .instr (.loadConst rFlip (sramZero W)),
    .instr (.loadConst rK (sramWrap W m)),
    .repeatN m (SRamProg.seqList [
      .instr (.subMod rK rK rOne),
      .instr (.loadConst rAddr (sramWrap W fyBase)),
      .instr (.addMod rAddr rAddr rK),
      .instr (.loadMem rTup rAddr),
      .ifNz rTup (SRamProg.seqList [
        .instr (.addMod rV rK rTup),
        .instr (.cmpEq rCmp1 rCur rV),
        .ifNz rCmp1 (SRamProg.seqList [
          .instr (.mov rCur rK),
          .instr (.bitXor rFlip rFlip rOne)
        ]) (SRamProg.seqList [
          .instr (.cmpEq rCmp2 rCur rK),
          .ifNz rCmp2 (.instr (.mov rCur rV)) .nop
        ])
      ]) .nop
    ])
  ]

lemma sramBraidTrack_maxCoins {R M_mem W : ℕ} (m fyBase c0 : ℕ)
    (rCur rFlip rK rAddr rTup rV rCmp1 rCmp2 rOne : Fin R) :
    sramMaxCoins (sramBraidTrack (M_mem := M_mem) (W := W) m fyBase c0
      rCur rFlip rK rAddr rTup rV rCmp1 rCmp2 rOne) = 0 := by
  simp [sramBraidTrack, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramBraidTrack_worstBitOps {R M_mem W : ℕ} (m fyBase c0 : ℕ)
    (rCur rFlip rK rAddr rTup rV rCmp1 rCmp2 rOne : Fin R) :
    sramWorstBitOps (sramBraidTrack (M_mem := M_mem) (W := W) m fyBase c0
      rCur rFlip rK rAddr rTup rV rCmp1 rCmp2 rOne) ≤
      (48 * m + 16) * sramWordWidth W + m * sramMemOpCost M_mem W := by
  simp only [sramBraidTrack, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost,
    max_eq_left (Nat.zero_le _)]
  have hm : max (4 * sramWordWidth W + 4 * sramWordWidth W)
      (4 * sramWordWidth W + (sramWordWidth W + 4 * sramWordWidth W)) ≤
      10 * sramWordWidth W := max_le (by omega) (by omega)
  nlinarith [sramWordWidth_pos W, sramMemOpCost_ge_two M_mem W]

/-- Zero-HOAS `SRamProg` evaluating all `n` matching Z-readouts for a Fisher-Yates tuple at `fyBase`
    and raw measurement bits at `measBase`, storing bit `j ∈ Fin n` into `mem[outBase + j]` (`0` coins)! -/
def sramBraidReadoutLoop {R M_mem W : ℕ} (n fyBase measBase outBase : ℕ)
    (rCurA rFlipA rCurB rFlipB rK rAddr rTup rV rCmp1 rCmp2 rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList ((List.finRange n).map fun j : Fin n =>
    SRamProg.seqList [
      sramBraidTrack (2 * n) fyBase (2 * j.val) rCurA rFlipA rK rAddr rTup rV rCmp1 rCmp2 rOne,
      sramBraidTrack (2 * n) fyBase (2 * j.val + 1) rCurB rFlipB rK rAddr rTup rV rCmp1 rCmp2 rOne,
      .instr (.cmpLt rCmp1 rCurA rCurB),
      .instr (.bitXor rFlipA rFlipA rFlipB),
      .instr (.bitXor rFlipA rFlipA rCmp1),
      .instr (.loadConst rAddr (sramWrap W (measBase + j.val))),
      .instr (.loadMem rTup rAddr),
      .instr (.bitXor rFlipA rFlipA rTup),
      .instr (.bitXor rFlipA rFlipA rOne),
      .instr (.loadConst rAddr (sramWrap W (outBase + j.val))),
      .instr (.storeMem rAddr rFlipA)
    ])

lemma sramBraidReadoutLoop_maxCoins {R M_mem W : ℕ} (n fyBase measBase outBase : ℕ)
    (rCurA rFlipA rCurB rFlipB rK rAddr rTup rV rCmp1 rCmp2 rOne : Fin R) :
    sramMaxCoins (sramBraidReadoutLoop (M_mem := M_mem) (W := W) n fyBase measBase outBase
      rCurA rFlipA rCurB rFlipB rK rAddr rTup rV rCmp1 rCmp2 rOne) = 0 := by
  unfold sramBraidReadoutLoop
  rw [SRamProg.seqList_maxCoins, List.map_map]
  exact List.sum_eq_zero fun x hx => by
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    simp [SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramBraidTrack_maxCoins]

lemma sramBraidReadoutLoop_worstBitOps {R M_mem W : ℕ} (n fyBase measBase outBase : ℕ)
    (rCurA rFlipA rCurB rFlipB rK rAddr rTup rV rCmp1 rCmp2 rOne : Fin R) :
    sramWorstBitOps (sramBraidReadoutLoop (M_mem := M_mem) (W := W) n fyBase measBase outBase
      rCurA rFlipA rCurB rFlipB rK rAddr rTup rV rCmp1 rCmp2 rOne) ≤
      n * ((200 * n + 64) * sramWordWidth W + (4 * n + 2) * sramMemOpCost M_mem W) := by
  unfold sramBraidReadoutLoop
  rw [SRamProg.seqList_worstBitOps, List.map_map]
  have hle : ∀ x ∈ (List.finRange n).map (sramWorstBitOps (M_mem := M_mem) (W := W) ∘ fun j : Fin n =>
      SRamProg.seqList [
        sramBraidTrack (2 * n) fyBase (2 * j.val) rCurA rFlipA rK rAddr rTup rV rCmp1 rCmp2 rOne,
        sramBraidTrack (2 * n) fyBase (2 * j.val + 1) rCurB rFlipB rK rAddr rTup rV rCmp1 rCmp2 rOne,
        .instr (.cmpLt rCmp1 rCurA rCurB),
        .instr (.bitXor rFlipA rFlipA rFlipB),
        .instr (.bitXor rFlipA rFlipA rCmp1),
        .instr (.loadConst rAddr (sramWrap W (measBase + j.val))),
        .instr (.loadMem rTup rAddr),
        .instr (.bitXor rFlipA rFlipA rTup),
        .instr (.bitXor rFlipA rFlipA rOne),
        .instr (.loadConst rAddr (sramWrap W (outBase + j.val))),
        .instr (.storeMem rAddr rFlipA)
      ]),
      x ≤ (200 * n + 64) * sramWordWidth W + (4 * n + 2) * sramMemOpCost M_mem W := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    simp only [Function.comp_apply, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
    have h1 := sramBraidTrack_worstBitOps (M_mem := M_mem) (W := W) (2 * n) fyBase (2 * j.val)
      rCurA rFlipA rK rAddr rTup rV rCmp1 rCmp2 rOne
    have h2 := sramBraidTrack_worstBitOps (M_mem := M_mem) (W := W) (2 * n) fyBase (2 * j.val + 1)
      rCurB rFlipB rK rAddr rTup rV rCmp1 rCmp2 rOne
    nlinarith [sramWordWidth_pos W, sramMemOpCost_ge_two M_mem W]
  refine (List.sum_le_length_nsmul _ _ hle).trans_eq ?_
  simp

lemma fisherYatesSwaps_eq_reverse_finRange :
    ∀ (m : ℕ) (tup : FisherYatesTuple m),
      fisherYatesSwaps m tup =
        ((List.finRange m).reverse).map (fun k : Fin m =>
          (k, (⟨k.val + (tup k).val, by have := (tup k).isLt; omega⟩ : Fin m)))
  | 0, _ => rfl
  | m + 1, tup => by
      let rest : FisherYatesTuple m := fun k => ⟨(tup k.succ).val, by have := (tup k.succ).isLt; dsimp at this; omega⟩
      rw [fisherYatesSwaps, fisherYatesSwaps_eq_reverse_finRange m rest, List.map_map]
      have hfin : (List.finRange (m + 1)).reverse =
          ((List.finRange m).reverse).map Fin.succ ++ [0] := by
        rw [List.finRange_succ, List.reverse_cons]
        simp [List.map_reverse]
      rw [hfin, List.map_append, List.map_map, List.map_singleton]
      congr 1
      · refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_apply, Prod.mk.injEq, true_and, rest]
        ext; simp; omega
      · simp only [List.cons.injEq, and_true]
        exact Prod.ext rfl (Fin.ext (by simp))

lemma majoranaSwapListSign_append {n : ℕ}
    (l₁ l₂ : List (Fin (2 * n) × Fin (2 * n))) (c : Fin (2 * n)) :
    majoranaSwapListSign (l₁ ++ l₂) c =
      majoranaSwapListSign l₁ (swapListPerm l₂ c) * majoranaSwapListSign l₂ c := by
  induction l₁ with
  | nil => simp [majoranaSwapListSign]
  | cons p rest ih =>
      simp only [List.cons_append, majoranaSwapListSign, swapListPerm_append, Equiv.Perm.mul_apply, ih]
      ring

lemma braidTrack_step_math {n : ℕ} (k v cur : Fin (2 * n)) (hkv : k < v)
    (_l_rest : List (Fin (2 * n) × Fin (2 * n))) :
    let cur' : Fin (2 * n) := Equiv.swap k v cur
    let flipBit : Bool := decide (cur = v)
    (if flipBit then (-1 : ℝ) else 1) = majoranaSwapSign k v cur' := by
  intro cur' flipBit
  have hne : k ≠ v := ne_of_lt hkv
  dsimp only [majoranaSwapSign, cur', flipBit]
  rw [ite_eq_right hne]
  by_cases hcv : cur = v
  · subst hcv
    simp [Equiv.swap_apply_right, hkv]
  · by_cases hck : cur = k
    · subst hck
      simp [Equiv.swap_apply_left, hne.symm, hkv, hne]
    · simp [Equiv.swap_apply_of_ne_of_ne hck hcv, hck, hcv]

/-- Exact functional specification of `sramBraidTrack` for `m = 2 * n`:
    computes `rCur = (fisherYatesEquiv (2 * n) tup c0).val` AND
    `rFlip = decide (majoranaSwapListSign (fisherYatesSwaps (2 * n) tup) (π c0) = -1)`! -/
theorem sramBraidTrack_spec {R M_mem W n : ℕ} (hW : 1 ≤ W)
    {fyBase : ℕ} (hfy_fit : fyBase + 2 * n ≤ M_mem) (hM_lt : M_mem < 2 ^ W)
    (h2n_lt : 2 * n < 2 ^ W) (c0 : Fin (2 * n))
    {rCur rFlip rK rAddr rTup rV rCmp1 rCmp2 rOne : Fin R}
    (hRegs : [rCur, rFlip, rK, rAddr, rTup, rV, rCmp1, rCmp2, rOne].Nodup)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (tup : FisherYatesTuple (2 * n))
    (htup : ∀ k : Fin (2 * n), (st.mem ⟨fyBase + k.val, by omega⟩).val = (tup k).val) :
    let st' := sramFinalState
      (sramBraidTrack (2 * n) fyBase c0.val rCur rFlip rK rAddr rTup rV rCmp1 rCmp2 rOne) coins st
    let π := fisherYatesEquiv (2 * n) tup
    (st'.regs rCur).val = (π c0).val ∧
    (st'.regs rFlip).val =
      (if decide (majoranaSwapListSign (fisherYatesSwaps (2 * n) tup) (π c0) = -1) then 1 else 0) ∧
    (st'.regs rOne).val = 1 ∧
    (∀ r : Fin R, r ≠ rCur → r ≠ rFlip → r ≠ rK → r ≠ rAddr → r ≠ rTup → r ≠ rV →
      r ≠ rCmp1 → r ≠ rCmp2 → r ≠ rOne → st'.regs r = st.regs r) ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hM_pos : 0 < M_mem := by have := c0.isLt; omega
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hc0_ltW : c0.val < 2 ^ W := lt_trans c0.isLt h2n_lt
  have hfy_ltW : fyBase < 2 ^ W := by omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
  rcases hRegs with ⟨⟨h01, h02, h03, h04, h05, h06, h07, h08⟩,
    ⟨h12, h13, h14, h15, h16, h17, h18⟩,
    ⟨h23, h24, h25, h26, h27, h28⟩,
    ⟨h34, h35, h36, h37, h38⟩,
    ⟨h45, h46, h47, h48⟩,
    ⟨h56, h57, h58⟩, ⟨h67, h68⟩, h78, _⟩
  let swapOf : Fin (2 * n) → Fin (2 * n) × Fin (2 * n) := fun k =>
    (k, ⟨k.val + (tup k).val, by have := (tup k).isLt; omega⟩)
  let prefList : ℕ → List (Fin (2 * n) × Fin (2 * n)) := fun t =>
    ((List.finRange (2 * n)).reverse.take t).map swapOf
  let body : SRamProg R M_mem W := SRamProg.seqList [
    .instr (.subMod rK rK rOne),
    .instr (.loadConst rAddr (sramWrap W fyBase)),
    .instr (.addMod rAddr rAddr rK),
    .instr (.loadMem rTup rAddr),
    .ifNz rTup (SRamProg.seqList [
      .instr (.addMod rV rK rTup),
      .instr (.cmpEq rCmp1 rCur rV),
      .ifNz rCmp1 (SRamProg.seqList [
        .instr (.mov rCur rK),
        .instr (.bitXor rFlip rFlip rOne)
      ]) (SRamProg.seqList [
        .instr (.cmpEq rCmp2 rCur rK),
        .ifNz rCmp2 (.instr (.mov rCur rV)) .nop
      ])
    ]) .nop
  ]
  let s0 := (execSRam (SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rCur (sramWrap W c0.val)),
    .instr (.loadConst rFlip (sramZero W)),
    .instr (.loadConst rK (sramWrap W (2 * n)))
  ]) coins st).1
  have hs0 : (s0.regs rOne).val = 1 ∧ (s0.regs rCur).val = c0.val ∧ (s0.regs rFlip).val = 0 ∧
      (s0.regs rK).val = 2 * n ∧
      (∀ r : Fin R, r ≠ rCur → r ≠ rFlip → r ≠ rK → r ≠ rOne → s0.regs r = st.regs r) ∧
      s0.mem = st.mem ∧ s0.coinIdx = st.coinIdx := by
    dsimp only [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg]
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · simp [Function.update_of_ne h28.symm, Function.update_of_ne h18.symm,
        Function.update_of_ne h08.symm, Nat.mod_eq_of_lt h1lt]
    · simp [Function.update_of_ne h02, Function.update_of_ne h01, Nat.mod_eq_of_lt hc0_ltW]
    · simp [Function.update_of_ne h12]
    · simp [Nat.mod_eq_of_lt h2n_lt]
    · intro r hC hF hK hO
      simp [Function.update_of_ne hK, Function.update_of_ne hF, Function.update_of_ne hC,
        Function.update_of_ne hO]
  have hinv : ∀ (t : ℕ) (ht : t ≤ 2 * n),
      let sm := (execSRam (.repeatN t body) coins s0).1
      let curFin : Fin (2 * n) := (swapListPerm (prefList t))⁻¹ c0
      (sm.regs rK).val = 2 * n - t ∧ (sm.regs rOne).val = 1 ∧
      (sm.regs rCur).val = curFin.val ∧
      (sm.regs rFlip).val = (if decide (majoranaSwapListSign (prefList t) curFin = -1) then 1 else 0) ∧
      (∀ r : Fin R, r ≠ rCur → r ≠ rFlip → r ≠ rK → r ≠ rAddr → r ≠ rTup → r ≠ rV →
        r ≠ rCmp1 → r ≠ rCmp2 → r ≠ rOne → sm.regs r = st.regs r) ∧
      sm.mem = st.mem ∧ sm.coinIdx = st.coinIdx := by
    intro t
    induction t with
    | zero =>
        intro _
        simp only [execSRam_repeatN_zero, Nat.sub_zero, prefList, List.take_zero, List.map_nil,
          swapListPerm, inv_one, Equiv.Perm.coe_one, id_eq, majoranaSwapListSign]
        refine ⟨hs0.2.2.2.1, hs0.1, hs0.2.1, by rw [hs0.2.2.1]; norm_num,
          fun r hC hF hK _ _ _ _ _ hO => hs0.2.2.2.2.1 r hC hF hK hO,
          hs0.2.2.2.2.2.1, hs0.2.2.2.2.2.2⟩
    | succ t iht =>
        intro ht
        have prev := iht (by omega)
        set sm := (execSRam (.repeatN t body) coins s0).1
        set cur0 : Fin (2 * n) := (swapListPerm (prefList t))⁻¹ c0
        rcases prev with ⟨hK, hO, hCur, hFl, hreg, hmem, hcn⟩
        dsimp only
        rw [execSRam_repeatN_succ_right']
        let kIdx : Fin (2 * n) := ⟨2 * n - 1 - t, by omega⟩
        let vIdx : Fin (2 * n) := ⟨kIdx.val + (tup kIdx).val, by have := (tup kIdx).isLt; omega⟩
        have hpref_succ : prefList (t + 1) = prefList t ++ [swapOf kIdx] := by
          dsimp only [prefList]
          rw [← List.map_singleton, ← List.map_append]
          congr 1
          have hlen_rev : (List.finRange (2 * n)).reverse.length = 2 * n := by simp
          rw [List.take_succ_eq_append_getElem (by omega)]
          congr 1
          simp only [List.cons.injEq, and_true, List.getElem_reverse, List.length_finRange,
            List.getElem_finRange]
          ext; dsimp [kIdx]
        have hcur1_eq : (swapListPerm (prefList (t + 1)))⁻¹ c0 = Equiv.swap kIdx vIdx cur0 := by
          rw [hpref_succ, swapListPerm_append, _root_.mul_inv_rev]
          simp only [swapListPerm, mul_one, Equiv.Perm.mul_apply, cur0, swapOf]
          rfl
        have hsign1_eq : majoranaSwapListSign (prefList (t + 1)) (Equiv.swap kIdx vIdx cur0) =
            majoranaSwapListSign (prefList t) cur0 * majoranaSwapSign kIdx vIdx (Equiv.swap kIdx vIdx cur0) := by
          rw [hpref_succ, majoranaSwapListSign_append]
          have hsw1 : swapListPerm [swapOf kIdx] (Equiv.swap kIdx vIdx cur0) = cur0 := by
            simp only [swapListPerm, swapOf, mul_one]
            exact Equiv.swap_apply_self kIdx vIdx cur0
          have hms1 : majoranaSwapListSign [swapOf kIdx] (Equiv.swap kIdx vIdx cur0) =
              majoranaSwapSign kIdx vIdx (Equiv.swap kIdx vIdx cur0) := by
            simp [majoranaSwapListSign, swapListPerm, swapOf]
            rfl
          rw [hsw1, hms1]
        have hk_sub : 2 * n - t - 1 = kIdx.val := by first | trivial | (simp [kIdx]; omega)
        have hk_ltM : fyBase + kIdx.val < M_mem := by omega
        have hk_ltW : fyBase + kIdx.val < 2 ^ W := lt_trans hk_ltM hM_lt
        have hk_val_ltW : kIdx.val < 2 ^ W := lt_trans kIdx.isLt h2n_lt
        have hv_val_ltW : vIdx.val < 2 ^ W := lt_trans vIdx.isLt h2n_lt
        let s1 := (execSRam (SRamProg.seqList [
          .instr (.subMod rK rK rOne),
          .instr (.loadConst rAddr (sramWrap W fyBase)),
          .instr (.addMod rAddr rAddr rK),
          .instr (.loadMem rTup rAddr)
        ]) coins sm).1
        have hs1 : (s1.regs rK).val = kIdx.val ∧ (s1.regs rTup).val = (tup kIdx).val ∧
            (s1.regs rCur).val = cur0.val ∧ (s1.regs rFlip).val = (sm.regs rFlip).val ∧
            (s1.regs rOne).val = 1 ∧
            (∀ r : Fin R, r ≠ rK → r ≠ rAddr → r ≠ rTup → s1.regs r = sm.regs r) ∧
            s1.mem = st.mem ∧ s1.coinIdx = st.coinIdx := by
          dsimp only [s1, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
            SRamState.setReg, SRamState.readMemNat]
          have hsub_mod : ((sm.regs rK).val + 2 ^ W - (sm.regs rOne).val) % 2 ^ W = kIdx.val := by
            rw [hK, hO]
            have hge1 : 1 ≤ 2 * n - t := by omega
            have heq : 2 * n - t + 2 ^ W - 1 = kIdx.val + 2 ^ W := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hk_val_ltW]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hmem, hcn⟩
          · simp [Function.update_of_ne h24, Function.update_of_ne h23, hsub_mod]
          · simp [hM_pos, hmem, Function.update_of_ne h23, hsub_mod,
              Nat.mod_eq_of_lt hfy_ltW, Nat.mod_eq_of_lt hk_ltW, Nat.mod_eq_of_lt hk_ltM, htup kIdx]
          · simp [Function.update_of_ne h04, Function.update_of_ne h03, Function.update_of_ne h02, hCur]
          · simp [Function.update_of_ne h14, Function.update_of_ne h13, Function.update_of_ne h12]
          · simp [Function.update_of_ne h48.symm, Function.update_of_ne h38.symm,
              Function.update_of_ne h28.symm, hO]
          · intro r hrK hrA hrT
            simp [Function.update_of_ne hrT, Function.update_of_ne hrA, Function.update_of_ne hrK]
        let pBranch : SRamProg R M_mem W := SRamProg.seqList [
          .instr (.addMod rV rK rTup),
          .instr (.cmpEq rCmp1 rCur rV),
          .ifNz rCmp1 (SRamProg.seqList [
            .instr (.mov rCur rK),
            .instr (.bitXor rFlip rFlip rOne)
          ]) (SRamProg.seqList [
            .instr (.cmpEq rCmp2 rCur rK),
            .ifNz rCmp2 (.instr (.mov rCur rV)) .nop
          ])
        ]
        have hstep_eq : (execSRam body coins sm).1 =
            (execSRam (.ifNz rTup pBranch .nop) coins s1).1 := rfl
        rw [hstep_eq]
        by_cases htup0 : (tup kIdx).val = 0
        · have hv_eq_k : vIdx = kIdx := Fin.ext (by dsimp [vIdx]; omega)
          have hif : (execSRam (.ifNz rTup pBranch .nop) coins s1).1 = s1 := by
            dsimp only [execSRam]; rw [hs1.2.1, htup0]; simp
          rw [hif, hcur1_eq, hsign1_eq, hv_eq_k, Equiv.swap_self, Equiv.refl_apply]
          have hms1 : majoranaSwapSign kIdx kIdx cur0 = 1 := by simp [majoranaSwapSign]
          rw [hms1, mul_one]
          refine ⟨by rw [hs1.1]; dsimp [kIdx]; omega, hs1.2.2.2.2.1, hs1.2.2.1,
            by rw [hs1.2.2.2.1, hFl], fun r hC hF hK' hA hT hV hC1 hC2 hO' => ?_, hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2⟩
          rw [hs1.2.2.2.2.2.1 r hK' hA hT]
          exact hreg r hC hF hK' hA hT hV hC1 hC2 hO'
        · have hkv : kIdx < vIdx := by simp [Fin.lt_def, vIdx]; omega
          have hif : (execSRam (.ifNz rTup pBranch .nop) coins s1).1 = (execSRam pBranch coins s1).1 := by
            dsimp only [execSRam]; rw [hs1.2.1]; simp [htup0]
          rw [hif]
          let s2 := (execSRam (SRamProg.seqList [
            .instr (.addMod rV rK rTup),
            .instr (.cmpEq rCmp1 rCur rV)
          ]) coins s1).1
          have hs2 : (s2.regs rV).val = vIdx.val ∧
              (s2.regs rCmp1).val = (if cur0 = vIdx then 1 else 0) ∧
              (s2.regs rCur).val = cur0.val ∧ (s2.regs rFlip).val = (sm.regs rFlip).val ∧
              (s2.regs rK).val = kIdx.val ∧ (s2.regs rOne).val = 1 ∧
              (∀ r : Fin R, r ≠ rV → r ≠ rCmp1 → s2.regs r = s1.regs r) ∧
              s2.mem = st.mem ∧ s2.coinIdx = st.coinIdx := by
            have hv_sum : (s1.regs rK).val + (s1.regs rTup).val = vIdx.val := by
              rw [hs1.1, hs1.2.1]
            have hbeq : (cur0.val == vIdx.val) = decide (cur0 = vIdx) := by
              by_cases h : cur0 = vIdx
              · rw [h]; simp
              · have hne : cur0.val ≠ vIdx.val := fun hv => h (Fin.ext hv)
                simp [h, hne]
            dsimp only [s2, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2⟩
            · simp [Function.update_of_ne h56, hv_sum, Nat.mod_eq_of_lt hv_val_ltW]
            · simp only [Function.update_self, Function.update_of_ne h05, hs1.2.2.1, hv_sum,
                Nat.mod_eq_of_lt hv_val_ltW, sramWrap]
              by_cases h : cur0 = vIdx
              · simp [h, Nat.mod_eq_of_lt h1lt]
              · have hne : cur0.val ≠ vIdx.val := fun hv => h (Fin.ext hv)
                simp [h, hne]
            · simp [Function.update_of_ne h06, Function.update_of_ne h05, hs1.2.2.1]
            · simp [Function.update_of_ne h16, Function.update_of_ne h15, hs1.2.2.2.1]
            · simp [Function.update_of_ne h26, Function.update_of_ne h25, hs1.1]
            · simp [Function.update_of_ne h68.symm, Function.update_of_ne h58.symm, hs1.2.2.2.2.1]
            · intro r hrV hrC1; simp [Function.update_of_ne hrC1, Function.update_of_ne hrV]
          have hsign_step := braidTrack_step_math kIdx vIdx cur0 hkv (prefList t)
          have hpb_eq : (execSRam pBranch coins s1).1 =
              (execSRam (.ifNz rCmp1
                (SRamProg.seqList [.instr (.mov rCur rK), .instr (.bitXor rFlip rFlip rOne)])
                (SRamProg.seqList [.instr (.cmpEq rCmp2 rCur rK), .ifNz rCmp2 (.instr (.mov rCur rV)) .nop]))
                coins s2).1 := rfl
          rw [hpb_eq, hcur1_eq, hsign1_eq, ← hsign_step]
          by_cases hcv : cur0 = vIdx
          · have hif1 : (execSRam (.ifNz rCmp1
                (SRamProg.seqList [.instr (.mov rCur rK), .instr (.bitXor rFlip rFlip rOne)])
                (SRamProg.seqList [.instr (.cmpEq rCmp2 rCur rK), .ifNz rCmp2 (.instr (.mov rCur rV)) .nop])) coins s2).1 =
                (execSRam (SRamProg.seqList [.instr (.mov rCur rK), .instr (.bitXor rFlip rFlip rOne)]) coins s2).1 := by
              dsimp only [execSRam]; rw [hs2.2.1, ite_eq_left hcv]; simp
            rw [hif1]
            have hxor_sgn :
                ((if decide (majoranaSwapListSign (prefList t) cur0 = -1) then 1 else 0) ^^^ 1) % 2 ^ W =
                if decide (majoranaSwapListSign (prefList t) cur0 * (-1 : ℝ) = -1) then 1 else 0 := by
              rcases majoranaSwapListSign_cases (prefList t) cur0 with h1 | h1
              · rw [h1]; norm_num; exact hW
              · rw [h1]; norm_num
            rw [hcv] at hxor_sgn
            simp only [SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
              Function.update_self, Function.update_of_ne h12.symm, Function.update_of_ne h02.symm,
              Function.update_of_ne h18.symm, Function.update_of_ne h08.symm, Function.update_of_ne h01,
              Function.update_of_ne h01.symm, hs2.2.2.2.2.1, hs2.2.2.2.2.2.1, hs2.2.2.2.1, hFl,
              hs2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2, hcv, Equiv.swap_apply_right,
              decide_true, ↓reduceIte, sramWrap, hxor_sgn]
            refine ⟨by first | trivial | (simp [kIdx]; omega), trivial, trivial, trivial,
              fun r hC hF hK' hA hT hV hC1 hC2 hO' => ?_, trivial, trivial⟩
            rw [Function.update_of_ne hF, Function.update_of_ne hC, hs2.2.2.2.2.2.2.1 r hV hC1,
              hs1.2.2.2.2.2.1 r hK' hA hT]
            exact hreg r hC hF hK' hA hT hV hC1 hC2 hO'
          · have hif1 : (execSRam (.ifNz rCmp1
                (SRamProg.seqList [.instr (.mov rCur rK), .instr (.bitXor rFlip rFlip rOne)])
                (SRamProg.seqList [.instr (.cmpEq rCmp2 rCur rK), .ifNz rCmp2 (.instr (.mov rCur rV)) .nop])) coins s2).1 =
                (execSRam (SRamProg.seqList [.instr (.cmpEq rCmp2 rCur rK), .ifNz rCmp2 (.instr (.mov rCur rV)) .nop])
                  coins s2).1 := by
              dsimp only [execSRam]; rw [hs2.2.1, ite_eq_right hcv]; simp
            rw [hif1]
            let s3 := execSRamInstr (.cmpEq rCmp2 rCur rK) coins s2
            have hs3_c2 : (s3.regs rCmp2).val = if cur0 = kIdx then 1 else 0 := by
              simp only [s3, execSRamInstr, SRamState.setReg, Function.update_self,
                hs2.2.2.1, hs2.2.2.2.2.1, sramWrap]
              by_cases h : cur0 = kIdx
              · simp [h, Nat.mod_eq_of_lt h1lt]
              · have hne : cur0.val ≠ kIdx.val := fun hv => h (Fin.ext hv)
                simp [h, hne]
            have hs3_exec : (execSRam (SRamProg.seqList [.instr (.cmpEq rCmp2 rCur rK),
                .ifNz rCmp2 (.instr (.mov rCur rV)) .nop]) coins s2).1 =
                (execSRam (.ifNz rCmp2 (.instr (.mov rCur rV)) .nop) coins s3).1 := rfl
            rw [hs3_exec]
            simp only [hcv, decide_false, Bool.false_eq_true, ↓reduceIte, mul_one]
            by_cases hck : cur0 = kIdx
            · have hif2 : (execSRam (.ifNz rCmp2 (.instr (.mov rCur rV)) .nop) coins s3).1 =
                  execSRamInstr (.mov rCur rV) coins s3 := by
                dsimp only [execSRam]; rw [hs3_c2, ite_eq_left hck]; simp
              rw [hif2, hck, Equiv.swap_apply_left]
              simp only [s3, execSRamInstr, SRamState.setReg, Function.update_self,
                Function.update_of_ne h02.symm, Function.update_of_ne h27,
                Function.update_of_ne h08.symm, Function.update_of_ne h78.symm,
                Function.update_of_ne h57, Function.update_of_ne h01.symm, Function.update_of_ne h17,
                hs2.2.2.2.2.1, hs2.2.2.2.2.2.1, hs2.1, hs2.2.2.2.1, hFl, hck,
                hs2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2]
              refine ⟨by first | trivial | (simp [kIdx]; omega), trivial, trivial, trivial,
                fun r hC hF hK' hA hT hV hC1 hC2 hO' => ?_, trivial, trivial⟩
              rw [Function.update_of_ne hC, Function.update_of_ne hC2, hs2.2.2.2.2.2.2.1 r hV hC1,
                hs1.2.2.2.2.2.1 r hK' hA hT]
              exact hreg r hC hF hK' hA hT hV hC1 hC2 hO'
            · have hif2 : (execSRam (.ifNz rCmp2 (.instr (.mov rCur rV)) .nop) coins s3).1 = s3 := by
                dsimp only [execSRam]; rw [hs3_c2, ite_eq_right hck]; simp
              rw [hif2, Equiv.swap_apply_of_ne_of_ne hck hcv]
              simp only [s3, execSRamInstr, SRamState.setReg, Function.update_of_ne h27,
                Function.update_of_ne h78.symm, Function.update_of_ne h07, Function.update_of_ne h17,
                hs2.2.2.2.2.1, hs2.2.2.2.2.2.1, hs2.2.2.1, hs2.2.2.2.1, hFl,
                hs2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2]
              refine ⟨by first | trivial | (simp [kIdx]; omega), trivial, trivial, trivial,
                fun r hC hF hK' hA hT hV hC1 hC2 hO' => ?_, trivial, trivial⟩
              rw [Function.update_of_ne hC2, hs2.2.2.2.2.2.2.1 r hV hC1, hs1.2.2.2.2.2.1 r hK' hA hT]
              exact hreg r hC hF hK' hA hT hV hC1 hC2 hO'
  have hpref_all : prefList (2 * n) = fisherYatesSwaps (2 * n) tup := by
    dsimp only [prefList, swapOf]
    rw [List.take_of_length_le (by simp), fisherYatesSwaps_eq_reverse_finRange]
  have hfin := hinv (2 * n) le_rfl
  rw [hpref_all, swapListPerm_fisherYatesSwaps_eq_inv, inv_inv] at hfin
  exact ⟨hfin.2.2.1, hfin.2.2.2.1, hfin.2.1, hfin.2.2.2.2.1, hfin.2.2.2.2.2.1, hfin.2.2.2.2.2.2⟩

/-- Exact functional specification of `sramBraidReadoutLoop`: computes ALL `n` exact matching
    readout bits `maskParityReadout (majoranaBraidPairFlip n tup j) (fun k => decide (k = j)) x`
    directly in Word-RAM! -/
theorem sramBraidReadoutLoop_spec {R M_mem W n : ℕ} (hW : 1 ≤ W)
    {fyBase measBase outBase : ℕ}
    (hfy_fit : fyBase + 2 * n ≤ M_mem) (hx_fit : measBase + n ≤ M_mem)
    (ho_fit : outBase + n ≤ M_mem) (hM_lt : M_mem < 2 ^ W) (h2n_lt : 2 * n < 2 ^ W)
    (hdisj_fo : fyBase + 2 * n ≤ outBase ∨ outBase + n ≤ fyBase)
    (hdisj_xo : measBase + n ≤ outBase ∨ outBase + n ≤ measBase)
    {rCurA rFlipA rCurB rFlipB rK rAddr rTup rV rCmp1 rCmp2 rOne : Fin R}
    (hRegs : [rCurA, rFlipA, rCurB, rFlipB, rK, rAddr, rTup, rV, rCmp1, rCmp2, rOne].Nodup)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (tup : FisherYatesTuple (2 * n)) (x : QubitVec n)
    (htup : ∀ k : Fin (2 * n), (st.mem ⟨fyBase + k.val, by omega⟩).val = (tup k).val)
    (hmeas : ∀ j : Fin n, (st.mem ⟨measBase + j.val, by omega⟩).val = (x j).val) :
    let st' := sramFinalState
      (sramBraidReadoutLoop n fyBase measBase outBase
        rCurA rFlipA rCurB rFlipB rK rAddr rTup rV rCmp1 rCmp2 rOne) coins st
    (∀ j : Fin n, (st'.mem ⟨outBase + j.val, by omega⟩).val =
      if maskParityReadout (majoranaBraidPairFlip n tup j) (fun k => decide (k = j)) x then 1 else 0) ∧
    (∀ a : Fin M_mem, (a.val < outBase ∨ outBase + n ≤ a.val) → st'.mem a = st.mem a) ∧
    st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hRegsA : [rCurA, rFlipA, rK, rAddr, rTup, rV, rCmp1, rCmp2, rOne].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs ⊢
    tauto
  have hRegsB : [rCurB, rFlipB, rK, rAddr, rTup, rV, rCmp1, rCmp2, rOne].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs ⊢
    tauto
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
  rcases hRegs with ⟨⟨_, hCA_CB, hCA_FB, hCA_K, hCA_A, hCA_T, hCA_V, hCA_C1, hCA_C2, hCA_O⟩,
    ⟨hFA_CB, hFA_FB, hFA_K, hFA_A, hFA_T, hFA_V, hFA_C1, hFA_C2, hFA_O⟩,
    ⟨_, _, _, _, _, _, _, _⟩,
    ⟨_, _, _, _, hFB_C1, _, _⟩,
    ⟨_, _, _, _, _, _⟩,
    ⟨_, _, _, _, hA_O⟩,
    ⟨_, _, _, hT_O⟩, ⟨_, _, _⟩, ⟨_, hC1_O⟩, _, _⟩
  let stepP : Fin n → SRamProg R M_mem W := fun j =>
    SRamProg.seqList [
      sramBraidTrack (2 * n) fyBase (2 * j.val) rCurA rFlipA rK rAddr rTup rV rCmp1 rCmp2 rOne,
      sramBraidTrack (2 * n) fyBase (2 * j.val + 1) rCurB rFlipB rK rAddr rTup rV rCmp1 rCmp2 rOne,
      .instr (.cmpLt rCmp1 rCurA rCurB),
      .instr (.bitXor rFlipA rFlipA rFlipB),
      .instr (.bitXor rFlipA rFlipA rCmp1),
      .instr (.loadConst rAddr (sramWrap W (measBase + j.val))),
      .instr (.loadMem rTup rAddr),
      .instr (.bitXor rFlipA rFlipA rTup),
      .instr (.bitXor rFlipA rFlipA rOne),
      .instr (.loadConst rAddr (sramWrap W (outBase + j.val))),
      .instr (.storeMem rAddr rFlipA)
    ]
  have hinv : ∀ (m : ℕ) (hm : m ≤ n),
      let sm := (execSRam (SRamProg.seqList ((List.finRange m).map fun j => stepP ⟨j.val, by omega⟩)) coins st).1
      (∀ (j : ℕ) (hj : j < m), (sm.mem ⟨outBase + j, by omega⟩).val =
        if maskParityReadout (majoranaBraidPairFlip n tup ⟨j, by omega⟩)
          (fun k => decide (k = ⟨j, by omega⟩)) x then 1 else 0) ∧
      (∀ a : Fin M_mem, (a.val < outBase ∨ outBase + m ≤ a.val) → sm.mem a = st.mem a) ∧
      sm.coinIdx = st.coinIdx := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun _ hj => by omega, fun _ _ => rfl, rfl⟩
    | succ m ih =>
        intro hm
        have prev := ih (by omega)
        set sm := (execSRam (SRamProg.seqList ((List.finRange m).map fun j => stepP ⟨j.val, by omega⟩)) coins st).1
        rcases prev with ⟨hdone, hfr, hcn⟩
        have hfin : (List.finRange (m + 1)).map (fun j : Fin (m + 1) => stepP ⟨j.val, by omega⟩) =
            ((List.finRange m).map (fun j : Fin m => stepP ⟨j.val, by omega⟩)) ++ [stepP ⟨m, by omega⟩] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.length_map, List.length_finRange, List.length_append, List.length_singleton] at hi1 hi2
            by_cases him : i < m
            · rw [List.getElem_append_left (by simp [him])]; simp
            · have hieq : i = m := by omega
              subst hieq; rw [List.getElem_append_right (by simp)]; simp
        dsimp only
        rw [hfin, execSRam_seqList_append]
        have hM_pos : 0 < M_mem := by omega
        have htup_sm : ∀ k : Fin (2 * n), (sm.mem ⟨fyBase + k.val, by omega⟩).val = (tup k).val := fun k => by
          rw [hfr _ (by dsimp only; rcases hdisj_fo with h | h <;> omega)]; exact htup k
        have hmeas_m : (sm.mem ⟨measBase + m, by omega⟩).val = (x ⟨m, by omega⟩).val := by
          rw [hfr _ (by dsimp only; rcases hdisj_xo with h | h <;> omega)]; exact hmeas ⟨m, by omega⟩
        have htrA := sramBraidTrack_spec hW hfy_fit hM_lt h2n_lt ⟨2 * m, by omega⟩ hRegsA coins sm tup htup_sm
        set sA := sramFinalState (sramBraidTrack (2 * n) fyBase (2 * m) rCurA rFlipA rK rAddr rTup rV rCmp1 rCmp2 rOne) coins sm
        have htup_sA : ∀ k : Fin (2 * n), (sA.mem ⟨fyBase + k.val, by omega⟩).val = (tup k).val := fun k => by
          rw [htrA.2.2.2.2.1]; exact htup_sm k
        have htrB := sramBraidTrack_spec hW hfy_fit hM_lt h2n_lt ⟨2 * m + 1, by omega⟩ hRegsB coins sA tup htup_sA
        set sB := sramFinalState (sramBraidTrack (2 * n) fyBase (2 * m + 1) rCurB rFlipB rK rAddr rTup rV rCmp1 rCmp2 rOne) coins sA
        have hsB_CA : (sB.regs rCurA).val = (fisherYatesEquiv (2 * n) tup ⟨2 * m, by omega⟩).val := by
          rw [htrB.2.2.2.1 rCurA hCA_CB hCA_FB hCA_K hCA_A hCA_T hCA_V hCA_C1 hCA_C2 hCA_O]
          exact htrA.1
        have hsB_FA : (sB.regs rFlipA).val =
            if decide (majoranaSwapListSign (fisherYatesSwaps (2 * n) tup)
              (fisherYatesEquiv (2 * n) tup ⟨2 * m, by omega⟩) = -1) then 1 else 0 := by
          rw [htrB.2.2.2.1 rFlipA hFA_CB hFA_FB hFA_K hFA_A hFA_T hFA_V hFA_C1 hFA_C2 hFA_O]
          exact htrA.2.1
        have hsB_CB : (sB.regs rCurB).val = (fisherYatesEquiv (2 * n) tup ⟨2 * m + 1, by omega⟩).val := htrB.1
        have hsB_FB : (sB.regs rFlipB).val =
            if decide (majoranaSwapListSign (fisherYatesSwaps (2 * n) tup)
              (fisherYatesEquiv (2 * n) tup ⟨2 * m + 1, by omega⟩) = -1) then 1 else 0 := htrB.2.1
        have hsB_O : (sB.regs rOne).val = 1 := htrB.2.2.1
        have hsB_mem : sB.mem = sm.mem := htrB.2.2.2.2.1.trans htrA.2.2.2.2.1
        have hsB_coin : sB.coinIdx = st.coinIdx := htrB.2.2.2.2.2.trans (htrA.2.2.2.2.2.trans hcn)
        have hxm_ltM : measBase + m < M_mem := by omega
        have hxm_ltW : measBase + m < 2 ^ W := lt_trans hxm_ltM hM_lt
        have hom_ltM : outBase + m < M_mem := by omega
        have hom_ltW : outBase + m < 2 ^ W := lt_trans hom_ltM hM_lt
        set jFin : Fin n := ⟨m, by omega⟩
        set a := fisherYatesEquiv (2 * n) tup ⟨2 * m, by omega⟩
        set b := fisherYatesEquiv (2 * n) tup ⟨2 * m + 1, by omega⟩
        set sA_r := majoranaSwapListSign (fisherYatesSwaps (2 * n) tup) a
        set sB_r := majoranaSwapListSign (fisherYatesSwaps (2 * n) tup) b
        have hbit_eq :
            ((((((if decide (sA_r = -1) then 1 else 0) ^^^ (if decide (sB_r = -1) then 1 else 0)) % 2 ^ W) ^^^
              ((if a.val < b.val then 1 else 0) % 2 ^ W)) % 2 ^ W ^^^ (x jFin).val) % 2 ^ W ^^^ 1) % 2 ^ W =
            if maskParityReadout (majoranaBraidPairFlip n tup jFin) (fun k => decide (k = jFin)) x then 1 else 0 := by
          have hro_simp : maskParityReadout (majoranaBraidPairFlip n tup jFin) (fun k => decide (k = jFin)) x =
              xor (!majoranaBraidPairFlip n tup jFin) (decide (x jFin = 1)) := by
            rw [maskParityReadout_eq_decide]
            have hprod : (∏ k : Fin n, if decide (k = jFin) = true ∧ x k = 1 then (-1 : ℝ) else 1) =
                if x jFin = 1 then (-1 : ℝ) else 1 := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jFin)]
              have hrest : ∏ k ∈ Finset.univ.erase jFin,
                  (if decide (k = jFin) = true ∧ x k = 1 then (-1 : ℝ) else 1) = 1 :=
                Finset.prod_eq_one fun k hk => by simp [(Finset.mem_erase.mp hk).1]
              rw [hrest, mul_one]; simp
            rw [hprod]
            generalize x jFin = qx
            cases majoranaBraidPairFlip n tup jFin <;> fin_cases qx <;> norm_num
          rw [hro_simp]
          have hflip_def : majoranaBraidPairFlip n tup jFin =
              decide (-(if a.val < b.val then (1 : ℝ) else -1) * sA_r * sB_r = -1) := rfl
          rw [hflip_def]
          have hmod0 : 0 % 2 ^ W = 0 := Nat.zero_mod _
          have hmod1 : 1 % 2 ^ W = 1 := Nat.mod_eq_of_lt h1lt
          have hxor00 : 0 ^^^ 0 = 0 := rfl
          have hxor01 : 0 ^^^ 1 = 1 := rfl
          have hxor10 : 1 ^^^ 0 = 1 := rfl
          have hxor11 : 1 ^^^ 1 = 0 := rfl
          rcases majoranaSwapListSign_cases (fisherYatesSwaps (2 * n) tup) a with h1 | h1 <;>
            rcases majoranaSwapListSign_cases (fisherYatesSwaps (2 * n) tup) b with h2 | h2 <;>
            by_cases hab : a.val < b.val <;>
            (generalize x jFin = qx; fin_cases qx) <;>
            simp [sA_r, sB_r, h1, h2, hab, hmod0, hmod1, hxor00, hxor01, hxor10, hxor11] <;>
            norm_num <;>
            simp [hmod0, hmod1, hxor01, hxor11]
        have hstep_mem : (execSRam (stepP jFin) coins sm).1.mem =
            Function.update sm.mem ⟨outBase + m, hom_ltM⟩
              (sramWrap W (if maskParityReadout (majoranaBraidPairFlip n tup jFin)
                (fun k => decide (k = jFin)) x then 1 else 0)) := by
          have htail : (execSRam (stepP jFin) coins sm).1 =
              (execSRam (SRamProg.seqList [
                .instr (.cmpLt rCmp1 rCurA rCurB),
                .instr (.bitXor rFlipA rFlipA rFlipB),
                .instr (.bitXor rFlipA rFlipA rCmp1),
                .instr (.loadConst rAddr (sramWrap W (measBase + m))),
                .instr (.loadMem rTup rAddr),
                .instr (.bitXor rFlipA rFlipA rTup),
                .instr (.bitXor rFlipA rFlipA rOne),
                .instr (.loadConst rAddr (sramWrap W (outBase + m))),
                .instr (.storeMem rAddr rFlipA)
              ]) coins sB).1 := rfl
          rw [htail]
          simp only [SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
            SRamState.setReg, SRamState.readMemNat, SRamState.writeMemNat, SRamState.setMem,
            hM_pos, ↓reduceDIte, Function.update_self,
            Function.update_of_ne hFA_A, Function.update_of_ne hFA_O.symm, Function.update_of_ne hFA_T,
            Function.update_of_ne hFA_C1, Function.update_of_ne hFA_C1.symm,
            Function.update_of_ne hFB_C1, Function.update_of_ne hA_O.symm,
            Function.update_of_ne hT_O.symm, Function.update_of_ne hC1_O.symm,
            hsB_CA, hsB_CB, hsB_FA, hsB_FB, hsB_O, hsB_mem, hmeas_m,
            sramWrap_val_of_lt hxm_ltW, sramWrap_val_of_lt hom_ltW,
            Nat.mod_eq_of_lt hxm_ltM, Nat.mod_eq_of_lt hom_ltM]
          congr 1; apply Fin.ext
          change _ = (if maskParityReadout (majoranaBraidPairFlip n tup jFin)
              (fun k => decide (k = jFin)) x then 1 else 0) % 2 ^ W
          have hrh : (if maskParityReadout (majoranaBraidPairFlip n tup jFin)
              (fun k => decide (k = jFin)) x then 1 else 0) % 2 ^ W =
              if maskParityReadout (majoranaBraidPairFlip n tup jFin)
              (fun k => decide (k = jFin)) x then 1 else 0 := by
            split_ifs <;> simp [Nat.mod_eq_of_lt h1lt]
          rw [hrh]
          simpa only [sramWrap, Fin.val_mk] using hbit_eq
        have hstep_coin : (execSRam (stepP jFin) coins sm).1.coinIdx = st.coinIdx := by
          have htail : (execSRam (stepP jFin) coins sm).1.coinIdx = sB.coinIdx := by
            simp only [stepP, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
              SRamState.setReg, SRamState.readMemNat, SRamState.writeMemNat, SRamState.setMem,
              hM_pos, ↓reduceDIte]
            rfl
          exact htail.trans hsB_coin
        have hsing : (execSRam (SRamProg.seqList [stepP jFin]) coins sm).1 =
            (execSRam (stepP jFin) coins sm).1 := rfl
        refine ⟨fun j hj => ?_, fun a ha => ?_, hsing ▸ hstep_coin⟩
        · rw [hsing, hstep_mem]
          by_cases hjm : j = m
          · subst hjm
            simp only [Function.update_self, sramWrap]
            split_ifs <;> simp [Nat.mod_eq_of_lt h1lt]
          · have hne : (⟨outBase + j, by omega⟩ : Fin M_mem) ≠ ⟨outBase + m, hom_ltM⟩ := by
              intro h; apply hjm; have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hne]
            exact hdone j (by omega)
        · rw [hsing, hstep_mem]
          have hne : a ≠ ⟨outBase + m, hom_ltM⟩ := fun h => by subst h; dsimp at ha; omega
          rw [Function.update_of_ne hne]
          exact hfr a (by rcases ha with h | h <;> [left; right] <;> omega)
  have hres := hinv n le_rfl
  exact ⟨fun j => hres.1 j.val j.isLt, hres.2.1, hres.2.2⟩

lemma sramFisherYatesDraw_frame_and_coins {R M_mem W : ℕ} (hW : 1 ≤ W)
    {m wBase cBase outBase pBits : ℕ} (hp : pBits ≤ W)
    (hw_fit : wBase + m * m ≤ M_mem) (hc_fit : cBase + m + 1 ≤ M_mem)
    (ho_fit : outBase + m ≤ M_mem) (_h2m_lt : 2 * m < 2 ^ W) (hM_lt : M_mem < 2 ^ W)
    (h2p_lt : 2 ^ pBits < 2 ^ W)
    (hdisj_wc : wBase + m * m ≤ cBase ∨ cBase + m + 1 ≤ wBase)
    (hdisj_wo : wBase + m * m ≤ outBase ∨ outBase + m ≤ wBase)
    (hdisj_co : cBase + m + 1 ≤ outBase ∨ outBase + m ≤ cBase)
    {rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R}
    (hRegs : [rIdx, rAcc, rAddr, rVal, rOne, rTarget, rTmp, rLo, rHi, rMid, rCmp].Nodup)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hsum : ∀ k : Fin m,
      (∑ j : Fin (m - k.val), (st.mem ⟨wBase + k.val * m + j.val, by
        have := fy_offset_lt_sq k.isLt j.isLt; omega⟩).val) = 2 ^ pBits) :
    let st' := sramFinalState (sramFisherYatesDraw m wBase cBase outBase pBits
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) coins st
    (∀ k : Fin m, (st'.mem ⟨outBase + k.val, by omega⟩).val < m - k.val) ∧
    (∀ a : Fin M_mem, (a.val < cBase ∨ cBase + m < a.val) →
      (a.val < outBase ∨ outBase + m ≤ a.val) → st'.mem a = st.mem a) ∧
    st'.coinIdx = st.coinIdx + m * pBits := by
  have hAddr_Lo : rAddr ≠ rLo := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
    exact hRegs.2.2.1.2.2.2.2.1
  let stepP : Fin m → SRamProg R M_mem W := fun k =>
    SRamProg.seqList [
      sramBuildAndSampleCDF (m - k.val) (wBase + k.val * m) cBase pBits
        rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp,
      .instr (.loadConst rAddr (sramWrap W (outBase + k.val))),
      .instr (.storeMem rAddr rLo)
    ]
  have hinv : ∀ (t : ℕ) (ht : t ≤ m),
      let sk := sramFinalState (SRamProg.seqList ((List.finRange t).map fun k => stepP ⟨k.val, by omega⟩)) coins st
      (∀ (j : ℕ) (hj : j < t), (sk.mem ⟨outBase + j, by omega⟩).val < m - j) ∧
      (∀ a : Fin M_mem, (a.val < cBase ∨ cBase + m < a.val) →
        (a.val < outBase ∨ outBase + t ≤ a.val) → sk.mem a = st.mem a) ∧
      sk.coinIdx = st.coinIdx + t * pBits := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun _ hj => by omega, fun _ _ _ => rfl, by simp [sramFinalState, SRamProg.seqList]⟩
    | succ t ih =>
        intro ht
        have prev := ih (by omega)
        set sk := sramFinalState (SRamProg.seqList ((List.finRange t).map fun k => stepP ⟨k.val, by omega⟩)) coins st
        rcases prev with ⟨hlt, hfr, hcn⟩
        have hfin : (List.finRange (t + 1)).map (fun k : Fin (t + 1) => stepP ⟨k.val, by omega⟩) =
            ((List.finRange t).map (fun k : Fin t => stepP ⟨k.val, by omega⟩)) ++ [stepP ⟨t, by omega⟩] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.length_map, List.length_finRange, List.length_append, List.length_singleton] at hi1 hi2
            by_cases hit : i < t
            · rw [List.getElem_append_left (by simp [hit])]; simp
            · have hieq : i = t := by omega
              subst hieq; rw [List.getElem_append_right (by simp)]; simp
        dsimp only [sramFinalState]
        rw [hfin, execSRam_seqList_append]
        have hM_pos : 0 < M_mem := by omega
        have hte := fy_end_le_sq (show t < m by omega)
        have ht_fit : wBase + t * m + (m - t) ≤ M_mem := by omega
        have hdisj_t : wBase + t * m + (m - t) ≤ cBase ∨ cBase + (m - t) + 1 ≤ wBase + t * m := by
          rcases hdisj_wc with h | h <;> [left; right] <;> omega
        have hsum_sk : (∑ j : Fin (m - t), (sk.mem ⟨wBase + t * m + j.val, by omega⟩).val) = 2 ^ pBits := by
          rw [← hsum ⟨t, by omega⟩]
          refine Finset.sum_congr rfl fun j _ => ?_
          have htj := fy_offset_lt_sq (show t < m by omega) j.isLt
          rw [hfr ⟨wBase + t * m + j.val, by omega⟩
            (by dsimp only; rcases hdisj_wc with h | h <;> [left; right] <;> omega)
            (by dsimp only; rcases hdisj_wo with h | h <;> [left; right] <;> omega)]
        have hcdf := sramBuildAndSampleCDF_frame_nodup hW (by omega : 1 ≤ m - t) hp
          ht_fit (by omega : cBase + (m - t) + 1 ≤ M_mem) (by omega : 2 * (m - t) < 2 ^ W) hM_lt hdisj_t
          hRegs coins sk hsum_sk h2p_lt
        set s1 := sramFinalState (sramBuildAndSampleCDF (m - t) (wBase + t * m) cBase pBits
          rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) coins sk
        have hot_ltM : outBase + t < M_mem := by omega
        have hot_ltW : outBase + t < 2 ^ W := lt_trans hot_ltM hM_lt
        have hs'_mem : (execSRam (stepP ⟨t, by omega⟩) coins sk).1.mem =
            Function.update s1.mem ⟨outBase + t, hot_ltM⟩ (s1.regs rLo) := by
          simp only [stepP, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
            SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos, ↓reduceDIte,
            Function.update_self, Function.update_of_ne hAddr_Lo.symm,
            sramWrap_val_of_lt hot_ltW, Nat.mod_eq_of_lt hot_ltM]
          rfl
        have hs'_coin : (execSRam (stepP ⟨t, by omega⟩) coins sk).1.coinIdx = s1.coinIdx := by
          simp only [stepP, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
            SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos, ↓reduceDIte]
          rfl
        have hsing : (execSRam (SRamProg.seqList [stepP ⟨t, by omega⟩]) coins
              (execSRam (SRamProg.seqList ((List.finRange t).map fun k => stepP ⟨k.val, by omega⟩)) coins st).1).1 =
            (execSRam (stepP ⟨t, by omega⟩) coins sk).1 := rfl
        refine ⟨fun j hj => ?_, fun a ha1 ha2 => ?_, ?_⟩
        · rw [hsing, hs'_mem]
          by_cases hjt : j = t
          · subst hjt; simp [hcdf.1]
          · have hne : (⟨outBase + j, by omega⟩ : Fin M_mem) ≠ ⟨outBase + t, hot_ltM⟩ := by
              intro h; apply hjt; have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hne,
              hcdf.2.1 _ (by dsimp only; rcases hdisj_co with h | h <;> [right; left] <;> omega)]
            exact hlt j (by omega)
        · rw [hsing, hs'_mem]
          have hne : a ≠ ⟨outBase + t, hot_ltM⟩ := fun h => by subst h; dsimp at ha2; omega
          rw [Function.update_of_ne hne,
            hcdf.2.1 a (by rcases ha1 with h | h <;> [left; right] <;> omega)]
          exact hfr a ha1 (by rcases ha2 with h | h <;> [left; right] <;> omega)
        · rw [hsing, hs'_coin, hcdf.2.2, hcn]; ring
  have hres := hinv m le_rfl
  exact ⟨fun k => hres.1 k.val k.isLt, hres.2.1, hres.2.2⟩

end WUP.FermionicPool
