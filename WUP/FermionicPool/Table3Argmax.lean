import WUP.FermionicPool.Table3DetRAM

/-! Signed reconstruction and maximum selection on a single fixed-point input table.
Each candidate occupies five consecutive 8-word input blocks and two output cells. -/
namespace WUP.FermionicPool
open WUP.Foundations BigOperators
set_option maxHeartbeats 2000000
variable {C W : ℕ}

private def slot (t : Fin C × Fin 5 × Fin 8) : Fin (42*C) :=
  ⟨40*t.1.val + 8*t.2.1.val + t.2.2.val, by omega⟩

private lemma slot_inj : Function.Injective (slot (C := C)) := by
  rintro ⟨i,k,j⟩ ⟨i',k',j'⟩ h
  have := congrArg Fin.val h
  dsimp [slot] at this
  ext <;> dsimp <;> omega

private def block (W : ℕ) (a x : Fin C → Fin 8 → ℤ)
    (t : Fin C × Fin 5 × Fin 8) : Fin (2^W) :=
  let i := t.1
  let j := t.2.2
  match t.2.1.val with
  | 0 => (intToSRamSigned W (a i j)).1
  | 1 => (intToSRamSigned W (a i j)).2
  | 2 => sramWrap W j.val
  | 3 => (intToSRamSigned W (x i j)).1
  | _ => (intToSRamSigned W (x i j)).2

noncomputable def signedArgmaxInit (W : ℕ) (a x : Fin C → Fin 8 → ℤ) :
    SRamState 15 (42*C) W :=
  sramInitState _ _ _ (Function.extend slot (block W a x) (fun _ => sramWrap W 0))

def signedArgmaxOut (st : SRamState 15 (42*C) W) (i : Fin C) : ℤ :=
  sramSignedVal (st.mem ⟨40*C+i.val, by omega⟩) (st.mem ⟨41*C+i.val, by omega⟩)

private def ready (a x : Fin C → Fin 8 → ℤ) (st : SRamState 15 (42*C) W) :=
  ∀ (i : Fin C) (k : Fin 5) (j : Fin 8), st.mem (slot (i,k,j)) = block W a x (i,k,j)

private def grad (i : ℕ) : SRamProg 15 (42*C) W :=
  sramSignedExcGradOne (40*i) (40*i+8) (40*i+16) (40*i+24) (40*i+32)
    0 1 2 3 4 5 6 7 8 9 10 11 12 13 14

private lemma one {a x : Fin C → Fin 8 → ℤ} (i : Fin C) (hW : 42*C < 2^W)
    (ha : ∀ i j, (a i j).natAbs < 2^W) (hx : ∀ i j, (x i j).natAbs < 2^W)
    (hs : ∀ i, (∑ j, (a i j).natAbs * (x i j).natAbs) < 2^W)
    (coins : ℕ → Bool) (st : SRamState 15 (42*C) W) (hr : ready a x st) :
    let t := sramFinalState (grad i.val) coins st
    sramSignedVal (t.regs 10) (t.regs 11) = ∑ j, a i j * x i j ∧ t.mem = st.mem := by
  have hi := i.isLt
  have hw : 1 ≤ W := by by_contra! h; interval_cases W; simp at hW; omega
  have idx (j : Fin 8) :
      (st.mem ⟨40*i.val+16+j.val, by omega⟩).val = j.val := by
    change (st.mem (slot (i,2,j))).val = _
    rw [hr]
    exact sramWrap_val_of_lt (by omega)
  have cs (j : Fin 8) : st.mem ⟨40*i.val+j.val, by omega⟩ = (intToSRamSigned W (a i j)).1 :=
    hr i 0 j
  have cm (j : Fin 8) : st.mem ⟨40*i.val+8+j.val, by omega⟩ = (intToSRamSigned W (a i j)).2 :=
    hr i 1 j
  have xs (j : Fin 8) : st.mem ⟨40*i.val+24+j.val, by omega⟩ = (intToSRamSigned W (x i j)).1 :=
    hr i 3 j
  have xm (j : Fin 8) : st.mem ⟨40*i.val+32+j.val, by omega⟩ = (intToSRamSigned W (x i j)).2 :=
    hr i 4 j
  have bit (z : ℤ) : (intToSRamSigned W z).1.val ≤ 1 := by
    change (sramWrap W (if z < 0 then 1 else 0)).val ≤ 1
    rw [sramWrap_val_of_lt (show (if z < 0 then 1 else 0) < 2^W by split <;> omega)]
    split <;> omega
  have spec := sramSignedExcGradOne_spec hw (numWords := 8)
    (cSBase := 40*i.val) (cMBase := 40*i.val+8) (wIdxBase := 40*i.val+16)
    (wSBase := 40*i.val+24) (wMBase := 40*i.val+32)
    (by omega) (by omega) (by omega) (by omega) (by omega) hW
    (show ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List (Fin 15)).Nodup by decide)
    coins st (fun j => by rw [idx]; exact j.isLt)
    (fun j => by rw [cs]; exact bit _) (fun j => by rw [xs]; exact bit _)
    (by
      apply lt_of_eq_of_lt _ (hs i)
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [idx, cm, xm, intToSRamSigned, sramWrap_val_of_lt (ha i j),
        sramWrap_val_of_lt (hx i j)])
  refine ⟨spec.1.trans ?_, spec.2.2.1⟩
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [idx, cs, cm, xs, xm]
  exact congrArg₂ (· * ·) (sramSignedVal_intToSRamSigned hw (ha i j))
    (sramSignedVal_intToSRamSigned hw (hx i j))

private def save (i : ℕ) : SRamProg 15 (42*C) W :=
  SRamProg.seqList [
    .instr (.loadConst 0 (sramWrap W (40*C+i))), .instr (.storeMem 0 10),
    .instr (.loadConst 0 (sramWrap W (41*C+i))), .instr (.storeMem 0 11)]

private lemma save_spec (i : Fin C) (hW : 42*C < 2^W)
    (coins : ℕ → Bool) (st : SRamState 15 (42*C) W) :
    (sramFinalState (save i.val) coins st).mem =
      Function.update (Function.update st.mem ⟨40*C+i.val, by omega⟩ (st.regs 10))
        ⟨41*C+i.val, by omega⟩ (st.regs 11) := by
  have hi := i.isLt
  simp only [save, SRamProg.seqList, sramFinalState, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, SRamState.writeMemNat,
    SRamState.setMem, Function.update_self, Function.update_of_ne (by decide : (10 : Fin 15) ≠ 0),
    Function.update_of_ne (by decide : (11 : Fin 15) ≠ 0),
    sramWrap_val_of_lt (show 40*C+i.val < 2^W by omega),
    sramWrap_val_of_lt (show 41*C+i.val < 2^W by omega),
    dite_eq_left (show 0 < 42*C by omega), Nat.mod_eq_of_lt (show 40*C+i.val < 42*C by omega),
    Nat.mod_eq_of_lt (show 41*C+i.val < 42*C by omega)]

private def sweep : ℕ → SRamProg 15 (42*C) W
  | 0 => .nop
  | k+1 => .seq (sweep k) (.seq (grad k) (save k))

private lemma seqFinal {R M W : ℕ} (p q : SRamProg R M W) (coins : ℕ → Bool)
    (st : SRamState R M W) :
    sramFinalState (.seq p q) coins st = sramFinalState q coins (sramFinalState p coins st) := rfl

private lemma sweep_spec (a x : Fin C → Fin 8 → ℤ) (hW : 42*C < 2^W)
    (ha : ∀ i j, (a i j).natAbs < 2^W) (hx : ∀ i j, (x i j).natAbs < 2^W)
    (hs : ∀ i, (∑ j, (a i j).natAbs * (x i j).natAbs) < 2^W)
    (coins : ℕ → Bool) (k : ℕ) (hk : k ≤ C) :
    let st := sramFinalState (sweep k) coins (signedArgmaxInit W a x)
    ready a x st ∧ ∀ i : Fin C, i.val < k → signedArgmaxOut st i = ∑ j, a i j * x i j := by
  induction k with
  | zero =>
    refine ⟨?_, fun i hi => by omega⟩
    intro i b j
    exact slot_inj.extend_apply (block W a x) (fun _ => sramWrap W 0) (i,b,j)
  | succ k ih =>
    let i : Fin C := ⟨k, hk⟩
    let s := sramFinalState (sweep k) coins (signedArgmaxInit W a x)
    let t := sramFinalState (grad k) coins s
    have hr : ready a x s := (ih (by omega)).1
    have ho := one i hW ha hx hs coins s hr
    have ht : t.mem = s.mem := ho.2
    have hsav := save_spec i hW coins t
    simp only [sweep, seqFinal]
    change ready a x (sramFinalState (save i.val) coins t) ∧ _
    constructor
    · intro u b j
      rw [hsav, ht, Function.update_of_ne, Function.update_of_ne]
      · exact hr u b j
      all_goals simp only [slot, Fin.mk.injEq, ne_eq]; omega
    · intro u hu
      change signedArgmaxOut (sramFinalState (save i.val) coins t) u = _
      by_cases he : u = i
      · subst u
        unfold signedArgmaxOut
        rw [hsav, Function.update_self, Function.update_of_ne, Function.update_self]
        · exact ho.1
        · simp only [ne_eq, Fin.mk.injEq]; omega
      · have hui : u.val ≠ i.val := fun h => he (Fin.ext h)
        have hu' : u.val < k := by dsimp [i] at hui; omega
        unfold signedArgmaxOut
        rw [hsav, ht, Function.update_of_ne, Function.update_of_ne, Function.update_of_ne,
          Function.update_of_ne]
        · exact (ih (by omega)).2 u hu'
        all_goals simp only [ne_eq, Fin.mk.injEq]; omega

def signedArgmaxCost (C W : ℕ) :=
  C*(128*(sramWordWidth W)^2 + 672*sramWordWidth W + 42*sramMemOpCost (42*C) W) +
    ((25*C+16)*sramWordWidth W + (C+1)*sramMemOpCost (42*C) W)

private lemma sweep_cost (k : ℕ) :
    sramMaxCoins (sweep (C := C) (W := W) k) = 0 ∧
    sramWorstBitOps (sweep (C := C) (W := W) k) ≤
      k*(128*(sramWordWidth W)^2 + 672*sramWordWidth W + 42*sramMemOpCost (42*C) W) := by
  induction k with
  | zero => simp [sweep, sramMaxCoins, sramWorstBitOps]
  | succ k ih =>
    constructor
    · simp [sweep, sramMaxCoins, ih.1, grad, sramSignedExcGradOne_maxCoins, save,
        SRamProg.seqList, sramInstrCoins]
    · have hg : sramWorstBitOps (grad (C := C) (W := W) k) ≤
          128*(sramWordWidth W)^2 + 664*sramWordWidth W + 40*sramMemOpCost (42*C) W :=
        sramSignedExcGradOne_worstBitOps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have hsave : sramWorstBitOps (save (C := C) (W := W) k) =
          8*sramWordWidth W + 2*sramMemOpCost (42*C) W := by
        simp only [save, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
        omega
      rw [sweep, sramWorstBitOps, sramWorstBitOps, hsave, Nat.succ_mul k]
      have hh := ih.2
      omega

def signedArgmaxProg (C W : ℕ) : SRamProg 15 (42*C) W :=
  .seq (sweep C) (sramArgmaxCandidate C (41*C) 0 1 2 3 4 5 6)

lemma signedArgmaxProg_cost (C W : ℕ) :
    sramMaxCoins (signedArgmaxProg C W) = 0 ∧
    sramWorstBitOps (signedArgmaxProg C W) ≤ signedArgmaxCost C W := by
  have h := sweep_cost (C := C) (W := W) C
  constructor
  · simp [signedArgmaxProg, sramMaxCoins, h.1, sramArgmaxCandidate_maxCoins]
  · exact Nat.add_le_add h.2 (sramArgmaxCandidate_worstBitOps C (41*C) 0 1 2 3 4 5 6)

private lemma absSigned (s m : Fin (2^W)) : (sramSignedVal s m).natAbs = m.val := by
  unfold sramSignedVal
  split <;> simp

lemma signedArgmaxProg_spec (hC : 1 ≤ C) (hW : 42*C < 2^W)
    (a x : Fin C → Fin 8 → ℤ)
    (ha : ∀ i j, (a i j).natAbs < 2^W) (hx : ∀ i j, (x i j).natAbs < 2^W)
    (hs : ∀ i, (∑ j, (a i j).natAbs * (x i j).natAbs) < 2^W) (coins : ℕ → Bool) :
    let st := sramFinalState (signedArgmaxProg C W) coins (signedArgmaxInit W a x)
    (∀ i, signedArgmaxOut st i = ∑ j, a i j * x i j) ∧
      ∃ h : (st.regs 0).val < C, ∀ i,
        (signedArgmaxOut st i).natAbs ≤ (signedArgmaxOut st ⟨_, h⟩).natAbs := by
  have hw : 1 ≤ W := by by_contra! h; interval_cases W; simp at hW; omega
  let s := sramFinalState (sweep C) coins (signedArgmaxInit W a x)
  obtain ⟨hb, _, hm, he, _⟩ := sramArgmaxCandidate_spec hw hC (magBase := 41*C)
    (by omega) hW (show ([0,1,2,3,4,5,6] : List (Fin 15)).Nodup by decide) coins s
  simp only [signedArgmaxProg, seqFinal]
  constructor
  · intro i
    unfold signedArgmaxOut
    rw [he]
    exact (sweep_spec a x hW ha hx hs coins C le_rfl).2 i i.isLt
  · refine ⟨hb, fun i => ?_⟩
    simp only [signedArgmaxOut, absSigned]
    rw [he]
    exact hm i

variable {n : ℕ} {isOcc : Fin n → Bool}

private noncomputable def coeff8 (e : Fin C → ExcitationCandidate n isOcc)
    (i : Fin C) (j : Fin 8) : ℤ :=
  if h : j.val < (e i).numWords then excWordCoeffInt (e i) ⟨j.val,h⟩ else 0

private noncomputable def word8 (e : Fin C → ExcitationCandidate n isOcc)
    (w : Finset (Fin (2*n)) → ℤ) (i : Fin C) (j : Fin 8) : ℤ :=
  if h : j.val < (e i).numWords then w ((e i).wordSupp ⟨j.val,h⟩) else 0

noncomputable def signedArgmaxFPInit (W : ℕ) (e : Fin C → ExcitationCandidate n isOcc)
    (w : Finset (Fin (2*n)) → ℤ) : SRamState 15 (42*C) W :=
  signedArgmaxInit W (coeff8 e) (word8 e w)

private lemma paddedSum (e : Fin C → ExcitationCandidate n isOcc)
    (w : Finset (Fin (2*n)) → ℤ) (i : Fin C) :
    ∑ j, coeff8 e i j * word8 e w i j =
      ∑ j : Fin (e i).numWords, excWordCoeffInt (e i) j * w ((e i).wordSupp j) := by
  let f : Fin (e i).numWords → Fin 8 := Fin.castLE (e i).numWords_le_eight
  have hf : Function.Injective f := fun a b h => Fin.ext (congrArg (fun j : Fin 8 => j.val) h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image hf.injOn]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [coeff8, word8, f]
  · intro j _ hj
    have hn : ¬ j.val < (e i).numWords := fun h =>
      hj (Finset.mem_image.mpr ⟨⟨j.val,h⟩, Finset.mem_univ _, rfl⟩)
    simp [coeff8, hn]

theorem realizedSignedGradAndArgmax_fp_uniform (hC : 1 ≤ C) (hW : 42*C < 2^W)
    (e : Fin C → ExcitationCandidate n isOcc) :
    ∃ p : SRamProg 15 (42*C) W, sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ signedArgmaxCost C W ∧
    ∀ (w : Finset (Fin (2*n)) → ℤ),
    (∀ T, (T.card = 2 ∨ T.card = 4) → 32 * (w T).natAbs < 2^W) →
    ∀ coins, let st := sramFinalState p coins (signedArgmaxFPInit W e w)
             (∀ i, signedArgmaxOut st i =
                ∑ j : Fin (e i).numWords, excWordCoeffInt (e i) j * w ((e i).wordSupp j)) ∧
             ∃ h : (st.regs 0).val < C, ∀ i,
               (signedArgmaxOut st i).natAbs ≤ (signedArgmaxOut st ⟨_,h⟩).natAbs := by
  refine ⟨signedArgmaxProg C W, (signedArgmaxProg_cost C W).1, (signedArgmaxProg_cost C W).2, ?_⟩
  intro w hw coins
  have hc (i : Fin C) (j : Fin 8) : (coeff8 e i j).natAbs ≤ 4 := by
    unfold coeff8
    split
    · exact excWordCoeffInt_natAbs_le_four _ _
    · decide
  have hx (i : Fin C) (j : Fin 8) : 32 * (word8 e w i j).natAbs < 2^W := by
    unfold word8
    split
    · exact hw _ ((e i).wordSupp_card_two_or_four _)
    · simp
  have hs (i : Fin C) : (∑ j, (coeff8 e i j).natAbs * (word8 e w i j).natAbs) < 2^W := by
    have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 8))
      (f := fun j => 8 * ((coeff8 e i j).natAbs * (word8 e w i j).natAbs))
      (g := fun _ => 2^W) (fun j _ => by
        have := Nat.mul_le_mul_right (word8 e w i j).natAbs (hc i j)
        have := hx i j
        omega)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    omega
  have h := signedArgmaxProg_spec hC hW (coeff8 e) (word8 e w)
    (fun i j => by have := hc i j; omega) (fun i j => by have := hx i j; omega) hs coins
  exact ⟨fun i => (h.1 i).trans (paddedSum e w i), h.2⟩

theorem realizedSignedGradAndArgmax_fp (hC : 1 ≤ C) (hW : 42*C < 2^W)
    (e : Fin C → ExcitationCandidate n isOcc) (w : Finset (Fin (2*n)) → ℤ)
    (hw : ∀ T, (T.card = 2 ∨ T.card = 4) → 32 * (w T).natAbs < 2^W) :
    ∃ p : SRamProg 15 (42*C) W, sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ signedArgmaxCost C W ∧
    ∀ coins, let st := sramFinalState p coins (signedArgmaxFPInit W e w)
             (∀ i, signedArgmaxOut st i =
                ∑ j : Fin (e i).numWords, excWordCoeffInt (e i) j * w ((e i).wordSupp j)) ∧
             ∃ h : (st.regs 0).val < C, ∀ i,
               (signedArgmaxOut st i).natAbs ≤ (signedArgmaxOut st ⟨_,h⟩).natAbs := by
  obtain ⟨p, hp, hc, h⟩ := realizedSignedGradAndArgmax_fp_uniform hC hW e
  exact ⟨p, hp, hc, h w hw⟩

/-- One deterministic realized protocol produces the complete list and a maximizing index,
uniformly in the signed fixed-point word table. No measurements or new copies are needed. -/
theorem realizedSignedGradAndArgmax_exists (B : ℕ) (hC : 1 ≤ C) (hW : 42*C < 2^W)
    (e : Fin C → ExcitationCandidate n isOcc) :
    ∃ P : RealizedProtocol n B 15 (42*C) W,
      isPureCliffordStatic P ∧ (∀ st, AllExecutedCircuitsPureClifford P st) ∧
      P.worstCopies = 0 ∧ P.worstPeakQubits = 0 ∧ P.worstGates = 0 ∧
      P.worstBitOps ≤ signedArgmaxCost C W ∧
      ∀ (w : Finset (Fin (2*n)) → ℤ),
      (∀ T, (T.card = 2 ∨ T.card = 4) → 32 * (w T).natAbs < 2^W) →
      ∃ st cost, P.toCosted (signedArgmaxFPInit W e w) = .halt st cost 0 ∧
        (∀ i, signedArgmaxOut st i =
           ∑ j : Fin (e i).numWords, excWordCoeffInt (e i) j * w ((e i).wordSupp j)) ∧
        ∃ h : (st.regs 0).val < C, ∀ i,
          (signedArgmaxOut st i).natAbs ≤ (signedArgmaxOut st ⟨_,h⟩).natAbs := by
  obtain ⟨p, hp, hc, h⟩ := realizedSignedGradAndArgmax_fp_uniform hC hW e
  obtain ⟨hs, hd, hcp, hq, hg, hb, hout⟩ := realizedDetRAM_spec n B p hp
  exact ⟨realizedDetRAM n B p, hs, hd, hcp, hq, hg, hb.le.trans hc,
    fun w hw => ⟨_, _, hout _, h w hw (fun _ => false)⟩⟩

end WUP.FermionicPool

namespace WUP.FermionicPool
open WUP.Foundations
variable {n C : ℕ} {isOcc : Fin n → Bool}

@[simp] theorem signedArgmaxFPInit_regs (W : ℕ) (e : Fin C → ExcitationCandidate n isOcc)
    (w : Finset (Fin (2*n)) → ℤ) (i : Fin 15) :
    (signedArgmaxFPInit W e w).regs i = sramZero W := rfl

@[simp] theorem signedArgmaxFPInit_coinIdx (W : ℕ) (e : Fin C → ExcitationCandidate n isOcc)
    (w : Finset (Fin (2*n)) → ℤ) :
    (signedArgmaxFPInit W e w).coinIdx = 0 := rfl

/-- Every input cell is a constant or a direct sign or magnitude projection from a
quadratic or quartic word. The wiring is independent of the input estimates. -/
theorem signedArgmaxFPInit_mem (W : ℕ) (e : Fin C → ExcitationCandidate n isOcc)
    (a : Fin (42*C)) :
    (∃ z, ∀ w, (signedArgmaxFPInit W e w).mem a = z) ∨
      ∃ T : Finset (Fin (2*n)), (T.card = 2 ∨ T.card = 4) ∧
        ((∀ w, (signedArgmaxFPInit W e w).mem a = (intToSRamSigned W (w T)).1) ∨
         (∀ w, (signedArgmaxFPInit W e w).mem a = (intToSRamSigned W (w T)).2)) := by
  by_cases h : ∃ t, slot (C := C) t = a
  · obtain ⟨⟨i,k,j⟩, rfl⟩ := h
    have hm (w : Finset (Fin (2*n)) → ℤ) :
        (signedArgmaxFPInit W e w).mem (slot (i,k,j)) =
          block W (coeff8 e) (word8 e w) (i,k,j) :=
      slot_inj.extend_apply (block W (coeff8 e) (word8 e w)) (fun _ => sramWrap W 0) (i,k,j)
    simp only [hm]
    by_cases hj : j.val < (e i).numWords
    · let l : Fin (e i).numWords := ⟨j.val,hj⟩
      have hw (w : Finset (Fin (2*n)) → ℤ) :
          word8 e w i j = w ((e i).wordSupp l) := by simp [word8, hj, l]
      fin_cases k
      · exact .inl ⟨(intToSRamSigned W (coeff8 e i j)).1, fun _ => rfl⟩
      · exact .inl ⟨(intToSRamSigned W (coeff8 e i j)).2, fun _ => rfl⟩
      · exact .inl ⟨sramWrap W j.val, fun _ => rfl⟩
      · exact .inr ⟨_, (e i).wordSupp_card_two_or_four l,
          .inl (fun w => congrArg (fun z => (intToSRamSigned W z).1) (hw w))⟩
      · exact .inr ⟨_, (e i).wordSupp_card_two_or_four l,
          .inr (fun w => congrArg (fun z => (intToSRamSigned W z).2) (hw w))⟩
    · left
      refine ⟨block W (coeff8 e) (word8 e 0) (i,k,j), fun w => ?_⟩
      fin_cases k <;> simp [block, word8, hj]
  · left
    refine ⟨sramWrap W 0, fun w => ?_⟩
    simp only [signedArgmaxFPInit, signedArgmaxInit, sramInitState, Function.extend, h, ↓reduceDIte]

end WUP.FermionicPool
