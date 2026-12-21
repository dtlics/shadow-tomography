import WUP.Foundations.StructuralCostModel
import WUP.PauliTomography.StructuralMain1Round

/-! # Bounded-word controller for the deterministic weighted voting loop

Compute the integer weights directly from the counter array. A common exponent
based on the round bound cancels in the allocation.
-/

namespace WUP.PauliTomography.UniformRetry
open WUP.Foundations

variable {M N W : ℕ}

def width (M N ν T : ℕ) : ℕ := N + T + 2*ν + 2*M + 2*ν*T + 4

def weight (ν T v : ℕ) := 2 ^ (2 * ν * (T-v))

lemma weight_le (ν T v : ℕ) : weight ν T v ≤ 2^(2*ν*T) :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

lemma peak_lt {ν T : ℕ} (hw : width M N ν T ≤ W) :
    2*M * 2^(2*ν*T) < 2^W := by
  calc
    _ < 2^(2*M) * 2^(2*ν*T) :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = 2^(2*M+2*ν*T) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold width at hw; omega)

abbrev Prog (N W : ℕ) := SRamProg 8 N W
abbrev State (N W : ℕ) := SRamState 8 N W

def weightProg (ν T addr : ℕ) : Prog N W :=
  .seq (.instr (.loadConst 1 (sramWrap W addr))) <|
  .seq (.instr (.loadMem 2 1)) <|
  .seq (.instr (.loadConst 3 (sramWrap W T))) <|
  .seq (.instr (.subMod 3 3 2)) <|
  .seq (.instr (.loadConst 4 (sramWrap W (2*ν)))) <|
  .seq (.instr (.mulLo 4 4 3)) <|
  .seq (.instr (.loadConst 5 (sramWrap W 1))) <|
  .instr (.shlReg 6 5 4)

def sumProg (ν T : ℕ) : (m : ℕ) → (Fin m → ℕ) → Prog N W
  | 0, _ => .instr (.loadConst 7 (sramZero W))
  | m+1, a =>
    .seq (sumProg ν T m (fun i => a i.succ)) <|
    .seq (weightProg ν T (a 0)) (.instr (.addMod 7 7 6))

def ceilProg (M : ℕ) : Prog N W :=
  .seq (.instr (.loadConst 0 (sramWrap W M))) <|
  .seq (.instr (.mulLo 0 0 6)) <|
  .seq (.instr (.addMod 0 0 7)) <|
  .seq (.instr (.loadConst 5 (sramWrap W 1))) <|
  .seq (.instr (.subMod 0 0 5)) <|
  .instr (.divMod 0 1 0 7)

def positions (ν T : ℕ) (a : Fin M → ℕ) (i : Fin M) : Prog N W :=
  .seq (sumProg ν T M a) (.seq (weightProg ν T (a i)) (ceilProg M))

variable (coins : ℕ → Bool) (s : State N W)

private lemma read_eq {u : State N W} (h : u.mem = s.mem) :
    u.readMemNat = s.readMemNat := by
  funext a; simp [SRamState.readMemNat,h]

private lemma no_wrap_sub {x y : ℕ} (hx : x < 2^W) (hy : y ≤ x) :
    (x + 2^W - y) % 2^W = x-y := by
  rw [show x+2^W-y = x-y+2^W by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem weightProg_spec {ν T : ℕ} (hw : width M N ν T ≤ W)
    {a v : ℕ} (ha : a < N) (hv : v ≤ T) (hr : (s.readMemNat a).val = v) :
    let u := sramFinalState (weightProg ν T a) coins s
    u.mem = s.mem ∧ u.regs 7 = s.regs 7 ∧ (u.regs 6).val = weight ν T v := by
  have hW : W < 2^W := Nat.lt_two_pow_self
  unfold width at hw
  have hs : 2*ν*(T-v) < W :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le T v)) (by omega)
  have hp : 2^(2*ν*(T-v)) < 2^W := Nat.pow_lt_pow_right (by decide) hs
  have hd := no_wrap_sub (W := W) (show T < 2^W by omega) hv
  have hread : (if h : 0 < N then s.mem ⟨a % N, Nat.mod_lt a h⟩ else sramZero W).val = v := hr
  simp [weightProg, sramFinalState, execSRam, execSRamInstr, SRamState.setReg,
    SRamState.readMemNat, Nat.mod_eq_of_lt (show a < 2^W by omega),
    Nat.mod_eq_of_lt (show T < 2^W by omega), Nat.mod_eq_of_lt (show 2*ν < 2^W by omega),
    Nat.mod_eq_of_lt (show 1 < 2^W by omega), hread, hd,
    Nat.mod_eq_of_lt (hs.trans hW), min_eq_right hs.le, Nat.mod_eq_of_lt hp, weight]

theorem sumProg_spec {ν T : ℕ} (hw : width M N ν T ≤ W)
    {m : ℕ} (a : Fin m → ℕ) (v : Fin m → ℕ)
    (ha : ∀ i, a i < N) (hv : ∀ i, v i ≤ T) (hr : ∀ i, (s.readMemNat (a i)).val = v i)
    (hfit : (∑ i, weight ν T (v i)) < 2^W) :
    let u := sramFinalState (sumProg ν T m a) coins s
    u.mem = s.mem ∧ (u.regs 7).val = ∑ i, weight ν T (v i) := by
  induction m with
  | zero => simp [sumProg, sramFinalState, execSRamInstr, SRamState.setReg]
  | succ m ih =>
    rw [Fin.sum_univ_succ] at hfit
    have ht := ih (fun j => a j.succ) (fun j => v j.succ) (fun j => ha _) (fun j => hv _)
      (fun j => hr _) (by omega)
    let t := sramFinalState (sumProg ν T m (fun j => a j.succ)) coins s
    have hw0 := weightProg_spec coins t hw (ha 0) (hv 0) (by rw [read_eq s ht.1]; exact hr 0)
    let u := sramFinalState (weightProg ν T (a 0)) coins t
    refine ⟨hw0.1.trans ht.1, ?_⟩
    change ((u.regs 7).val + (u.regs 6).val) % 2^W = _
    rw [show u.regs 7 = t.regs 7 from hw0.2.1, show (u.regs 6).val = _ from hw0.2.2,
      show (t.regs 7).val = _ from ht.2, Nat.add_comm, Nat.mod_eq_of_lt hfit, Fin.sum_univ_succ]

theorem ceilProg_spec {x y : ℕ} (hm : M < 2^W) (hx : (s.regs 6).val = x)
    (hy : (s.regs 7).val = y) (hy0 : 0 < y) (hfit : M*x+y < 2^W) :
    let u := sramFinalState (ceilProg M) coins s
    u.mem = s.mem ∧ (u.regs 0).val = (M*x+y-1)/y := by
  have h1 : 1 < 2^W := by omega
  have hd := no_wrap_sub hfit (show 1 ≤ M*x+y by omega)
  have hq : (M*x+y-1)/y < 2^W := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  simp [ceilProg,sramFinalState,execSRam,execSRamInstr,SRamState.setReg, hx, hy,
    Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show M*x < 2^W by omega),
    Nat.mod_eq_of_lt hfit, hd, hy0.ne', Nat.mod_eq_of_lt hq]

theorem positions_spec {ν T : ℕ} (hw : width M N ν T ≤ W)
    (a v : Fin M → ℕ) (i : Fin M)
    (ha : ∀ i, a i < N) (hv : ∀ i, v i ≤ T) (hr : ∀ i, (s.readMemNat (a i)).val = v i) :
    let u := sramFinalState (positions ν T a i) coins s
    u.mem = s.mem ∧ (u.regs 0).val =
      pauliPosCountInt M ν (Finset.univ.sup v) v i := by
  let y := ∑ j, weight ν T (v j)
  have hy : y ≤ M * 2^(2*ν*T) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => weight_le ν T (v j))
  have hx := Nat.mul_le_mul_left M (weight_le ν T (v i))
  have hf : M * weight ν T (v i) + y < 2^W := by
    apply lt_of_le_of_lt _ (peak_lt hw)
    rw [Nat.mul_assoc 2, two_mul]
    exact Nat.add_le_add hx hy
  have hypos : 0 < y :=
    lt_of_lt_of_le (show 0 < weight ν T (v i) by unfold weight; positivity)
      (Finset.single_le_sum (f := fun j => weight ν T (v j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have ht := sumProg_spec coins s hw a v ha hv hr (show y < 2^W by omega)
  let t := sramFinalState (sumProg ν T M a) coins s
  have hu := weightProg_spec coins t hw (ha i) (hv i) (by rw [read_eq s ht.1]; exact hr i)
  let u := sramFinalState (weightProg ν T (a i)) coins t
  have hm : M < 2^W := by unfold width at hw; have h : W < 2^W := Nat.lt_two_pow_self; omega
  have h := ceilProg_spec coins u hm hu.2.2 (show (u.regs 7).val = y by rw [show u.regs 7 = t.regs 7 from hu.2.1]; exact ht.2) hypos hf
  refine ⟨h.1.trans (hu.1.trans ht.1),h.2.trans ?_⟩
  have hM : 1 ≤ M := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  rw [pauliPosCountInt_eq_pauliPositionCount hM v (fun j => Finset.le_sup (f := v) (Finset.mem_univ j)),
      ← pauliPosCountInt_eq_pauliPositionCount (ν := ν) hM v hv i]
  change _ = if y = 0 then 0 else (M * weight ν T (v i)+y-1)/y
  rw [ite_eq_right hypos.ne']

def weightCost (N W : ℕ) := 5*sramAluCost W + sramMemOpCost N W + sramMulCost W + sramShiftRegCost W

def positionCost (M N W : ℕ) :=
  sramAluCost W + M * (weightCost N W + sramAluCost W) +
    (weightCost N W + (4*sramAluCost W + 2*sramMulCost W))

lemma weight_cost (ν T a : ℕ) :
    sramWorstBitOps (weightProg (N:=N) (W:=W) ν T a) = weightCost N W := by
  simp only [weightProg, weightCost, sramWorstBitOps, sramInstrCost]; ring

theorem positions_cost (ν T : ℕ) (a : Fin M → ℕ) (i : Fin M) :
    sramWorstBitOps (positions (N:=N) (W:=W) ν T a i) = positionCost M N W ∧
    sramMaxCoins (positions (N:=N) (W:=W) ν T a i) = 0 := by
  have hsum : ∀ (m : ℕ) (b : Fin m → ℕ),
      sramWorstBitOps (sumProg (N:=N) (W:=W) ν T m b) =
        sramAluCost W + m * (weightCost N W + sramAluCost W) ∧
      sramMaxCoins (sumProg (N:=N) (W:=W) ν T m b) = 0 := by
    intro m; induction m with
    | zero => intro b; simp [sumProg, sramWorstBitOps,sramInstrCost,sramMaxCoins,sramInstrCoins]
    | succ m ih =>
      intro b
      obtain ⟨h,g⟩ := ih (fun j => b j.succ)
      constructor
      · simp only [sumProg,sramWorstBitOps,sramInstrCost,weight_cost,h]; ring
      · simp [sumProg,sramMaxCoins,sramInstrCoins,g,weightProg]
  obtain ⟨h,g⟩ := hsum M a
  constructor
  · simp only [positions, positionCost,ceilProg,sramWorstBitOps,sramInstrCost,weight_cost,h]; ring
  · simp [positions,weightProg,ceilProg,sramMaxCoins,sramInstrCoins,g]

end WUP.PauliTomography.UniformRetry
