import WUP.GeneralTomography.StructuralRetainedSeed

/-! Compact arithmetic crossing controller. The controller reads each grid
coordinate at most once and carries the exact numerator in register 1.
The denominator depends only on the loop index. Register 0 latches the first
crossing. No table indexed by a random seed is used. -/
open WUP.Foundations WUP.WeakMeasurement
namespace WUP.GeneralTomography
open KeepScan
namespace KeepSeed
variable {T p W B : ℕ}

def readTripleT (s : St T W) : ℕ × ℕ × ℕ := ((s.regs 0).val, (s.regs 1).val, (s.regs 2).val)

def updateNum (k : ℕ) : Prog T W :=
  .seq (lit 3 k) <| .seq (.instr (.loadMem 3 3)) <|
  .seq (.instr (.addMod 3 3 3)) <| .seq (lit 4 1) <|
  .seq (.instr (.addMod 3 3 4)) <|
  .seq (.instr (.mulLo 1 1 3)) <| .seq (.instr (.mulLo 1 1 3)) <|
  .seq (lit 4 4096) (.instr (.mulLo 1 1 4))

def latch (k d B : ℕ) : Prog T W :=
  .seq (lit 2 d) <| .seq (lit 4 (B*d)) <| .seq (.instr (.cmpLt 5 1 4)) <|
  .ifNz 5 .nop (lit 0 (k+1))

def prefixProg (T p B W : ℕ) : ℕ → Prog T W
  | 0 => .seq (lit 0 0) (lit 1 1)
  | k+1 => .seq (prefixProg T p B W k) <|
      .ifNz 0 .nop (.seq (updateNum k) (latch k (keepBetaDen T p (k+1)) B))

def crossing (T p B W : ℕ) : Prog T W :=
  .seq (prefixProg T p B W T) (.ifNz 0 .nop (.seq (lit 1 0) (lit 2 0)))

@[simp] lemma state_seq (a b : Prog T W) (cs : ℕ → Bool) (s : St T W) :
    sramFinalState (.seq a b) cs s = sramFinalState b cs (sramFinalState a cs s) := rfl

@[simp] lemma state_instr (a : SRamInstr 16 T W) (cs : ℕ → Bool) (s : St T W) :
    sramFinalState (.instr a) cs s = execSRamInstr a cs s := rfl

@[simp] lemma state_nop (cs : ℕ → Bool) (s : St T W) : sramFinalState .nop cs s = s := rfl

@[simp] lemma state_if (a b : Prog T W) (i : Fin 16) (cs : ℕ → Bool) (s : St T W) :
    sramFinalState (.ifNz i a b) cs s =
    if (s.regs i).val = 0 then sramFinalState b cs s else sramFinalState a cs s := by
  simp only [sramFinalState, execSRam]; split <;> simp_all

lemma beta_succ (a : Fin T → Fin (2^p)) (j : Fin T) :
    keepBetaNum T p a (j.val+1) j.isLt =
      keepBetaNum T p a j.val j.isLt.le * ((a j).val + (a j).val + 1) *
        ((a j).val + (a j).val + 1) * 4096 := by
  unfold keepBetaNum
  rw [Fin.prod_univ_castSucc, pow_succ]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.eta]
  ring

variable (cs : ℕ → Bool) (s : St T W)
lemma update_spec (k : ℕ) (hk : k < 2^W) (hw : 4096 < 2^W)
    (a n : ℕ) (ha : (s.readMemNat k).val = a) (hn : (s.regs 1).val = n) (hn0 : 0 < n)
    (h : n * (a+a+1) * (a+a+1) * 4096 < 2^W) :
    let t := sramFinalState (updateNum k) cs s
    t.regs 0 = s.regs 0 ∧ (t.regs 1).val = n * (a+a+1) * (a+a+1) * 4096 ∧
    ∀ i, t.readMemNat i = s.readMemNat i := by
  have h2 : n * (a+a+1) * (a+a+1) < 2^W := by omega
  have h1 : n * (a+a+1) < 2^W :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) h2
  have h0 : a+a+1 < 2^W := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hn0) h1
  have hh : a+a < 2^W := by omega
  have ho : 1 < 2^W := by omega
  simp [updateNum, lit, execSRamInstr, ha, hn, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h]

lemma latch_spec (k d B : ℕ) (hk : k+1 < 2^W) (hd : d < 2^W) (hB : B*d < 2^W)
    (h0 : (s.regs 0).val = 0) :
    let t := sramFinalState (latch k d B) cs s
    (t.regs 0).val = (if (s.regs 1).val < B*d then 0 else k+1) ∧
    t.regs 1 = s.regs 1 ∧ (t.regs 2).val = d ∧ ∀ i, t.readMemNat i = s.readMemNat i := by
  have ho : 1 < 2^W := by omega
  by_cases hl : (s.regs 1).val < B*d <;>
    simp [latch, lit, execSRamInstr, h0, hl, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hd,
      Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt ho]

def pre (c : Fin (2^(T*p))) (B : ℕ) (k : ℕ) : Prop :=
  ∀ j : Fin T, j.val < k → keepBetaRaw T (gridVec T p c) j.succ < (B : ℝ)

lemma beta_lt (c : Fin (2^(T*p))) (B : ℕ) (j : Fin T) :
    keepBetaNum T p (gridTupleEquiv T p c) (j.val+1) j.isLt < B * keepBetaDen T p (j.val+1) ↔
    keepBetaRaw T (gridVec T p c) j.succ < (B : ℝ) := by
  have hp : (0 : ℝ) < keepBetaDen T p (j.val+1) := by exact_mod_cast keepBetaDen_pos T p (j.val+1)
  have he : j.succ = (⟨j.val+1, Nat.lt_succ_of_le j.isLt⟩ : Fin (T+1)) := rfl
  rw [he, keepBetaRaw_gridVec_eq_div T p c (j.val+1) j.isLt, div_lt_iff₀ hp]
  norm_cast

structure Ready (c : Fin (2^(T*p))) (k : ℕ) (hk : k ≤ T) (t : St T W) : Prop where
  idx : (t.regs 0).val = 0
  num : (t.regs 1).val = keepBetaNum T p (gridTupleEquiv T p c) k hk
  mem : ∀ i : Fin T, (t.readMemNat i.val).val = (gridTupleEquiv T p c i).val

variable (c : Fin (2^(T*p))) (hW : 12*T + 2*T*(p+1)+17 ≤ W) (hB : B ≤ 32768)
    (hs : ∀ i : Fin T, (s.readMemNat i.val).val = (gridTupleEquiv T p c i).val)
include hW hB in
lemma advance (j : Fin T) (hr : Ready c j.val j.isLt.le s) :
    let t := sramFinalState (.ifNz 0 .nop (.seq (updateNum j.val)
      (latch j.val (keepBetaDen T p (j.val+1)) B))) cs s
    (t.regs 0).val =
      (if keepBetaRaw T (gridVec T p c) j.succ < (B : ℝ) then 0 else j.val+1) ∧
    (t.regs 1).val = keepBetaNum T p (gridTupleEquiv T p c) (j.val+1) j.isLt ∧
    (t.regs 2).val = keepBetaDen T p (j.val+1) ∧
    ∀ i : Fin T, (t.readMemNat i.val).val = (gridTupleEquiv T p c i).val := by
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 12*T + 2*T*(p+1)+1 ≤ W by omega)
  have hw : 4096 < 2^W := lt_of_lt_of_le (by decide : 4096 < 2^17)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hT : T < 2^W := lt_of_le_of_lt (by omega : T ≤ W) Nat.lt_two_pow_self
  have hnum := (keepBetaNum_lt_pow T p (gridTupleEquiv T p c) (j.val+1) j.isLt).trans_le hm
  have hd := keepBetaDen_lt_pow T p (j.val+1) j.isLt
  have hBd : B * keepBetaDen T p (j.val+1) < 2^W := by
    calc
      _ ≤ 32768 * keepBetaDen T p (j.val+1) := Nat.mul_le_mul_right _ hB
      _ < 2^15 * 2^(12*T + 2*T*(p+1)+1) := Nat.mul_lt_mul_of_pos_left hd (by decide : 0 < 32768)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [beta_succ] at hnum
  obtain ⟨u0,u1,um⟩ := update_spec cs s j.val (by omega) hw _ _ (hr.mem j) hr.num
    (keepBetaNum_pos _ _ _ _ _) hnum
  rw [← beta_succ] at u1
  obtain ⟨v0,v1,v2,vm⟩ := latch_spec cs (sramFinalState (updateNum j.val) cs s)
    j.val _ B (by omega) (hd.trans_le hm) hBd (by rw [u0, hr.idx])
  dsimp only
  rw [state_if, ite_eq_left hr.idx, state_seq]
  refine ⟨?_, by rw [v1, u1], v2, fun i => by rw [vm, um, hr.mem]⟩
  rw [v0, u1]
  simp only [beta_lt]

include hW hB hs in
lemma before (k : ℕ) (hk : k ≤ T) (hl : pre c B k) :
    Ready c k hk (sramFinalState (prefixProg T p B W k) cs s) := by
  induction k with
  | zero =>
    have ho : 1 < 2^W := lt_of_lt_of_le (by decide : 1 < 2^1)
      (Nat.pow_le_pow_right (by decide) (by omega))
    constructor <;> simp [prefixProg, lit, execSRamInstr, keepBetaNum, Nat.mod_eq_of_lt ho, hs]
  | succ k ih =>
    let j : Fin T := ⟨k,hk⟩
    have hr := ih (by omega) (fun i hi => hl i (by omega))
    obtain ⟨h0,h1,_,hm⟩ := advance cs _ c hW hB j hr
    rw [ite_eq_left (hl j (by exact Nat.lt_succ_self k))] at h0
    rw [prefixProg, state_seq]
    exact ⟨h0,h1,hm⟩

include hW hB hs in
lemma afterHit (j : Fin T) (hit : keepCrossing T (B : ℝ) (gridVec T p c) = some j)
    (k : ℕ) (hk : j.val+1 ≤ k) :
    readTripleT (sramFinalState (prefixProg T p B W k) cs s) =
    (j.val+1, keepBetaNum T p (gridTupleEquiv T p c) (j.val+1) j.isLt, keepBetaDen T p (j.val+1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨ha,hb⟩ := keepCrossing_eq_some_iff.mp hit
    have hr := before cs s c hW hB hs j.val j.isLt.le ha
    obtain ⟨h0,h1,h2,_⟩ := advance cs _ c hW hB j hr
    rw [ite_eq_right (not_lt.mpr hb)] at h0
    rw [prefixProg, state_seq, readTripleT, h0, h1, h2]
  | succ k _ ih =>
    have hi := congrArg Prod.fst ih
    simp only [readTripleT] at hi
    rw [prefixProg, state_seq, state_if, hi, ite_eq_right (Nat.succ_ne_zero _), state_nop]
    exact ih

include hW hB hs in
theorem crossing_spec :
    readTripleT (sramFinalState (crossing T p B W) cs s) =
    match keepCrossing T (B : ℝ) (gridVec T p c) with
    | none => (0,0,0)
    | some j => (j.val+1, keepBetaNum T p (gridTupleEquiv T p c) (j.val+1) j.isLt,
        keepBetaDen T p (j.val+1)) := by
  rw [crossing, state_seq, state_if]
  cases hc : keepCrossing T (B : ℝ) (gridVec T p c) with
  | none =>
    have hr := before cs s c hW hB hs T le_rfl (fun i _ => keepCrossing_eq_none_iff.mp hc i)
    rw [ite_eq_left hr.idx]
    simp [lit, execSRamInstr, readTripleT, hr.idx]
  | some j =>
    have ht := afterHit cs s c hW hB hs j hc T j.isLt
    have hi := congrArg Prod.fst ht
    simp only [readTripleT] at hi
    rw [hi, ite_eq_right (Nat.succ_ne_zero _), state_nop]
    exact ht

lemma crossing_cost (T p B W : ℕ) :
    sramWorstBitOps (crossing T p B W) ≤
      (T+1) * (32 * (sramAluCost W + sramMulCost W + sramMemOpCost T W)) ∧
    sramMaxCoins (crossing T p B W) = 0 ∧ syntaxNodes (crossing T p B W) = 9 + 30*T := by
  let A := 32 * (sramAluCost W + sramMulCost W + sramMemOpCost T W)
  have hw : sramAluCost W = 4 * sramWordWidth W := rfl
  have hp (k : ℕ) :
      sramWorstBitOps (prefixProg T p B W k) ≤ k*A + 2*sramAluCost W ∧
      sramMaxCoins (prefixProg T p B W k) = 0 ∧ syntaxNodes (prefixProg T p B W k) = 3 + 30*k := by
    induction k with
    | zero =>
      simp [prefixProg, lit, sramWorstBitOps, sramInstrCost, sramMaxCoins, sramInstrCoins, syntaxNodes]
      omega
    | succ k ih =>
      rw [prefixProg, Nat.succ_mul]
      have ha : A = 32 * (sramAluCost W + sramMulCost W + sramMemOpCost T W) := rfl
      simp only [sramWorstBitOps, sramInstrCost, sramMaxCoins, sramInstrCoins, syntaxNodes,
        updateNum, latch, lit]
      omega
  have ht := hp T
  change _ ≤ (T+1)*A ∧ _
  rw [Nat.succ_mul]
  have ha : A = 32 * (sramAluCost W + sramMulCost W + sramMemOpCost T W) := rfl
  simp only [crossing, lit, sramWorstBitOps, sramInstrCost, sramMaxCoins, sramInstrCoins, syntaxNodes]
  omega

end KeepSeed
open KeepSeed

def sramKeepSeedCompact (T p B W : ℕ) : SRamProg 16 T W :=
  .seq (gridDraw T p W) (crossing T p B W)

theorem sramKeepSeedCompact_spec {T p W : ℕ} (B : ℕ) (s : SRamState 16 T W) (c : Fin (2^(T*p)))
    (hW : 12*T + 2*T*(p+1)+17 ≤ W) (hp : p ≤ W) (hB : B ≤ 32768) :
    readTripleT (sramFinalState (sramKeepSeedCompact T p B W)
      (sramCoinStream s.coinIdx (T*p) ((gridWordEquiv T p).symm c)) s) =
    match keepCrossing T (B : ℝ) (gridVec T p c) with
    | none => (0,0,0)
    | some j => (j.val+1, keepBetaNum T p (gridTupleEquiv T p c) (j.val+1) j.isLt,
        keepBetaDen T p (j.val+1)) := by
  rw [sramKeepSeedCompact, state_seq]
  have hT : T < 2^W := lt_of_le_of_lt (by omega : T ≤ W) Nat.lt_two_pow_self
  exact crossing_spec _ _ c hW hB (gridDraw_spec s c hp hT)

theorem sramKeepSeedCompact_cost (T p B W : ℕ) :
    sramWorstBitOps (sramKeepSeedCompact T p B W) ≤
      T * (sramAluCost W + p * (1 + 2 * sramAluCost W) + sramAluCost W + sramMemOpCost T W) +
      (T+1) * (32 * (sramAluCost W + sramMulCost W + sramMemOpCost T W)) ∧
    sramMaxCoins (sramKeepSeedCompact T p B W) = T*p := by
  obtain ⟨hg,hc⟩ := gridDraw_cost T p W
  obtain ⟨ha,hb,_⟩ := crossing_cost T p B W
  rw [sramKeepSeedCompact, sramWorstBitOps, sramMaxCoins, hg, hc, hb, Nat.add_zero]
  exact ⟨Nat.add_le_add_left ha _, rfl⟩

theorem sramKeepSeedCompact_nodes (T p B W : ℕ) :
    syntaxNodes (sramKeepSeedCompact T p B W) = 11 + 43*T := by
  rw [sramKeepSeedCompact, syntaxNodes, gridDraw_nodes, (crossing_cost T p B W).2.2]
  omega

end WUP.GeneralTomography
