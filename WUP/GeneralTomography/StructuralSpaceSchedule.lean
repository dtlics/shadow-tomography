import WUP.GeneralTomography.CompiledSpaceCore

/-!
# Integer generation of the public hashed schedule

The only inputs are integer sizes, a public threshold index and a step index.
No real oracle or exact comparisons with transcendental numbers are needed.
-/

namespace WUP.GeneralTomography.PublicSchedule
open WUP.Foundations WUP.InfoGain

set_option maxHeartbeats 1800000

def g (X : ℕ) := Nat.clog 2 (X^2)
def r (q X : ℕ) := 18 * 2^20 * q * g X
def s (q X : ℕ) := 512 * r q X
def batch (q X : ℕ) := 2^100 * s q X
def b (q X k : ℕ) := if k = 0 then s q X * batch q X else batch q X

def expo (q X k : ℕ) :=
  if k < g X * s q X + 1 then
    if k = 0 then g X else g X - 1 - (k-1) / s q X
  else 0

/-- The step strength is the reciprocal square root of this integer. -/
def denom (q X k : ℕ) := 4 ^ expo q X k * (32768 * r q X)

def bins (n K q X k : ℕ) := 2 ^ Nat.clog 2 (n*K + Nat.clog 4 (denom q X k))
def ceilRatio (x y : ℕ) := (x+y-1) / y
def ceilRoot (x : ℕ) := if x = 0 then 0 else Nat.sqrt (x-1) + 1
def slots (n K M q X t k : ℕ) :=
  4 ^ Nat.clog 4 (ceilRatio (M * 2^53) ((t+1) * denom q X k * bins n K q X k))
def cells (n K M q X t k : ℕ) :=
  max 1 (ceilRoot (slots n K M q X t k * denom q X k * (t+1)))

private lemma nat_ext {a b : ℕ} (h : ∀ z : ℕ, a ≤ z ↔ b ≤ z) : a = b :=
  le_antisymm ((h b).mpr le_rfl) ((h a).mp le_rfl)

lemma ceilRatio_spec (x y : ℕ) (hy : 0 < y) :
    ⌈(x : ℝ) / y⌉₊ = ceilRatio x y := by
  apply nat_ext
  intro z
  rw [Nat.ceil_le, div_le_iff₀ (by positivity : 0 < (y : ℝ))]
  have h : (x : ℝ) ≤ (z:ℝ) * y ↔ x ≤ z*y := by norm_cast
  rw [h, ceilRatio]
  conv_rhs => rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hy, Nat.succ_mul]
  omega

lemma ceilRoot_spec (x : ℕ) : ⌈Real.sqrt (x:ℝ)⌉₊ = ceilRoot x := by
  by_cases hx : x = 0
  · simp [hx,ceilRoot]
  apply nat_ext
  intro z
  rw [Nat.ceil_le, Real.sqrt_le_iff, and_iff_right (Nat.cast_nonneg _)]
  have h : (x : ℝ) ≤ (z:ℝ)^2 ↔ x ≤ z*z := by rw [sq]; norm_cast
  rw [h, ceilRoot, ite_eq_right hx]
  have hl : z ≤ Nat.sqrt (x-1) ↔ z*z ≤ x-1 := Nat.le_sqrt
  omega

lemma params (n K M q X : ℕ) (W : ℝ) :
    let hp := mkHashedParams n K M q X W
    hp.g = g X ∧ hp.r = r q X ∧ hp.s = s q X ∧ hp.B = batch q X := by
  intro hp
  have hs : hp.s = s q X := by
    change rotStep (r q X) (1/2) = 512 * r q X
    have hr : (r q X:ℝ) / (1/2) = ((2 * r q X : ℕ):ℝ) := by push_cast; ring
    rw [rotStep,hr,Nat.ceil_natCast]
    ring
  refine ⟨rfl,rfl,hs,?_⟩
  change ⌈hashedLambda * (hp.s : ℝ)⌉₊ = batch q X
  rw [hashedLambda,hs,show (2:ℝ)^100 * (s q X : ℝ) = (batch q X : ℝ) by unfold batch; push_cast; norm_num,
    Nat.ceil_natCast]

lemma denom_pos {q X : ℕ} (hq : 2 ≤ q) (hX : 2 ≤ X) (k : ℕ) : 0 < denom q X k := by
  have hg : 0 < g X := Nat.clog_pos one_lt_two (by nlinarith)
  unfold denom r
  positivity

lemma strength_sq (n K M q X k : ℕ) (W : ℝ) :
    (hashedStepU_nat n K M q X W k)^2 = 1 / (denom q X k : ℝ) := by
  have h := params n K M q X W
  have he : hashedStepU_nat n K M q X W k =
      (2:ℝ)^(-(expo q X k:ℤ)) * hashedUStar n K M q X W := by
    unfold hashedStepU_nat expo
    simp only [hashedStepU, h.1, h.2.2.1]
    split_ifs <;> simp_all only [Nat.cast_zero, neg_zero, zpow_zero, one_mul]
  rw [he, mul_pow, hashedUStar, div_pow, Real.sq_sqrt (by positivity), h.2.1,
    zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm (expo q X k) 2, pow_mul]
  unfold denom
  push_cast
  norm_num
  ring

lemma ceil_log_strength {u : ℝ} (hu : 0 < u) {d : ℕ} (_hd : 0 < d)
    (hsq : u^2 = 1 / (d:ℝ)) : ⌈Real.logb 2 (1/u)⌉₊ = Nat.clog 4 d := by
  apply nat_ext
  intro z
  rw [Nat.ceil_le, Real.logb_le_iff_le_rpow one_lt_two (by positivity),
    Real.rpow_natCast, Nat.clog_le_iff_le_pow (by norm_num : 1 < 4)]
  have h : 1/u ≤ (2:ℝ)^z ↔ (1/u)^2 ≤ ((2:ℝ)^z)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).symm
  rw [h, div_pow, hsq, one_pow, one_div, one_div, inv_inv, ← pow_mul, mul_comm z 2, pow_mul]
  norm_num; norm_cast

lemma bins_eq {n K M q X : ℕ} (hq : 2 ≤ q) (hX : 2 ≤ X) (W : ℝ) (k : ℕ) :
    hashedStepBins n K M q X W k = bins n K q X k := by
  have hs := strength_sq n K M q X k W
  have hd := denom_pos hq hX k
  have hr : 0 < (mkHashedParams n K M q X W).r := by
    have hg : 0 < g X := Nat.clog_pos one_lt_two (by nlinarith)
    change 0 < r q X
    unfold r; positivity
  have hu : 0 < hashedStepU_nat n K M q X W k := by
    unfold hashedStepU_nat hashedStepU hashedUStar
    dsimp only
    split_ifs <;> positivity
  rw [hashedStepBins, ceil_log_strength hu hd hs]
  rfl

lemma slots_eq {n K M q X : ℕ} (hq : 2 ≤ q) (hX : 2 ≤ X) (t k : ℕ) :
    hashedStepSlots n K M q X ((M:ℝ)/((t+1:ℕ):ℝ)) k = slots n K M q X t k := by
  have hd := denom_pos hq hX k
  have hb : 0 < bins n K q X k := by unfold bins; positivity
  rw [hashedStepSlots,hashedStepPow4, strength_sq _ _ _ _ _ _ _, bins_eq hq hX _ k,hashedZeta]
  unfold slots
  rw [← ceilRatio_spec _ _ (by positivity)]
  congr 3
  push_cast
  norm_num
  field_simp

theorem schedule_eq {n K M q X : ℕ} (hM : 1 ≤ M) (hq : 2 ≤ q)
    (hX : 2^12*M^3 ≤ X) (jt : Fin X)
    (R D : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R i ^ 2 ≤ D i) :
    let W := (M:ℝ) / ((jt.val+1:ℕ):ℝ)
    let hp := mkHashedParams n K M q X W
    let S := hashedFeedbackSpec (W:=W) hM hq hX R D hD
    hp.g = g X ∧ hp.r = r q X ∧ hp.s = s q X ∧ hp.B = batch q X ∧
    ∀ k : ℕ, S.B_nat k = b q X k ∧
      hashedStepBins n K M q X W k = bins n K q X k ∧
      (hashedStepU_nat n K M q X W k)^2 = 1 / (denom q X k : ℝ) ∧
      ∀ i, S.N_cnt k i = slots n K M q X jt.val k ∧
        S.M_cell k i = cells n K M q X jt.val k := by
  intro W hp S
  have hp' := params n K M q X W
  have hX' : 2 ≤ X := by have h := Nat.one_le_pow 3 M hM; omega
  refine ⟨hp'.1,hp'.2.1,hp'.2.2.1,hp'.2.2.2,?_⟩
  intro k
  have hu := strength_sq n K M q X k W
  have hL : hashedStepSlots n K M q X W k = slots n K M q X jt.val k := slots_eq hq hX' _ k
  refine ⟨?_, bins_eq hq hX' W k, hu, ?_⟩
  · change (if k = 0 then hp.s * hp.B else hp.B) = _
    simp only [hp,hp'.2.2.1,hp'.2.2.2,b]
  intro i
  refine ⟨hL,?_⟩
  change max 1 ⌈Real.sqrt ((M:ℝ) * (hashedStepSlots n K M q X W k:ℝ) /
    ((hashedStepU_nat n K M q X W k)^2 * W))⌉₊ = _
  rw [hu,hL,cells,← ceilRoot_spec]
  have hd := denom_pos hq hX' k
  congr 3
  dsimp only [W]
  push_cast
  field_simp


/-- Explicit polynomial bounds, expressed using earlier values of the schedule. -/
theorem schedule_bounds {M q X : ℕ} (hM : 1 ≤ M) (hq : 2 ≤ q)
    (hX : 2 ≤ X) (n K : ℕ) (t : Fin X) (k : ℕ) :
    g X ≤ 2*X ∧ r q X ≤ 18 * 2^20 * q * (2*X) ∧
    b q X k ≤ 2^100 * (s q X)^2 ∧
    4 ^ expo q X k ≤ 4 * X^4 ∧
    denom q X k ≤ 4 * X^4 * (32768 * r q X) ∧
    bins n K q X k ≤ 2 * (n*K + denom q X k) ∧
    (t.val+1) * denom q X k * bins n K q X k ≤ X * denom q X k * bins n K q X k ∧
    slots n K M q X t.val k ≤ 4 * (M * 2^53) ∧
    cells n K M q X t.val k ≤ slots n K M q X t.val k * denom q X k * X := by
  have hg : g X ≤ 2*X := clog_two_sq_le_two_mul X
  have hg0 : 0 < g X := Nat.clog_pos one_lt_two (by nlinarith)
  have hr : 0 < r q X := by unfold r; positivity
  have hs : 0 < s q X := by unfold s; positivity
  have hd := denom_pos hq hX k
  have ht : t.val+1 ≤ X := t.isLt
  have he : expo q X k ≤ g X := by
    unfold expo
    split_ifs
    · exact le_rfl
    · exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    · exact Nat.zero_le _
  have hpow : 4 ^ expo q X k ≤ 4 * X^4 := by
    refine (Nat.pow_le_pow_right (by decide : 1 ≤ 4) he).trans ?_
    calc
      4 ^ g X = (2 ^ g X)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (2 * X^2)^2 := Nat.pow_le_pow_left (pow_clog_two_le_two_mul (Nat.one_le_pow 2 X (by omega))) _
      _ = 4 * X^4 := by ring
  refine ⟨hg, Nat.mul_le_mul_left _ hg, ?_, hpow, Nat.mul_le_mul_right _ hpow, ?_, ?_, ?_, ?_⟩
  · unfold b batch
    split
    · exact le_of_eq (by ring)
    · exact Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hs (by decide : 1 ≤ 2))
  · have hcl : Nat.clog 4 (denom q X k) ≤ denom q X k :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _))
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (Nat.clog_mono_right 2 (Nat.add_le_add_left hcl (n*K)))).trans
      (pow_clog_two_le_two_mul (by omega))
  · gcongr
  · let x := M * 2^53
    let y := (t.val+1) * denom q X k * bins n K q X k
    have hy : 0 < y := by unfold y bins; positivity
    have hx : 0 < x := by unfold x; positivity
    have hc : ceilRatio x y ≤ x := by
      rw [← ceilRatio_spec _ _ hy, Nat.ceil_le, div_le_iff₀ (by positivity : 0 < (y:ℝ))]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ y from hy))
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 4) (Nat.clog_mono_right 4 hc)).trans
      (pow_clog_four_le_four_mul hx)
  · let z := slots n K M q X t.val k * denom q X k * (t.val+1)
    have hz : 0 < z := by unfold z slots; positivity
    have hroot : ceilRoot z ≤ z := by
      unfold ceilRoot
      split <;> have := Nat.sqrt_le_self (z-1) <;> omega
    exact (max_le hz hroot).trans (Nat.mul_le_mul_left _ ht)

end WUP.GeneralTomography.PublicSchedule

