import WUP.WeakMeasurement.LinearFieldTransferAverage
noncomputable section
namespace WUP.WeakMeasurement

open scoped RealInnerProductSpace
open BigOperators Matrix Set WUP.Foundations WUP.GeneralTomography
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

variable {d : Type} [Fintype d] [DecidableEq d]


/-- Round the clipped counter estimate down before the affine rescaling.
The no-crossing output is already on the grid. -/
def linearDyadic (q : ℕ) (y : ℝ) : ℝ :=
  (Nat.floor ((2:ℝ)^q * y) : ℝ) / (2:ℝ)^q

private lemma linear_round_error {q : ℕ} {a s y : ℝ} (ha : 0 ≤ a)
    (hs : s ≤ 1) (hy : 0 ≤ y) :
    (a * linearDyadic q y - s)^2 ≤ (a * y - s)^2 + 2*a / (2:ℝ)^q := by
  let z := linearDyadic q y
  have hz : 0 ≤ z := by unfold z linearDyadic; positivity
  have hzy : z ≤ y := by
    unfold z linearDyadic
    rw [div_le_iff₀ (by positivity), mul_comm y]
    exact Nat.floor_le (by positivity)
  have he : y - z ≤ 1 / (2:ℝ)^q := by
    unfold z linearDyadic
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity), mul_comm y]
    linarith only [Nat.lt_floor_add_one ((2:ℝ)^q * y)]
  have ht : 0 ≤ (a*y + a*z + 2*(1-s)) * (a*(y-z)) :=
    mul_nonneg (by have := sub_nonneg.mpr hs; positivity) (mul_nonneg ha (sub_nonneg.mpr hzy))
  change (a * z - s)^2 ≤ _
  rw [show 2*a / (2:ℝ)^q = 2*(a*(1/(2:ℝ)^q)) by ring]
  linarith only [ht, mul_le_mul_of_nonneg_left he ha]

lemma linear_round_loss {M : ℕ} (hM : 1 ≤ M) (R : Fin M → HermitianMat d ℂ)
    (hR : ∀ i, ‖(R i).mat‖ ≤ 1 / 2) (τ : MState d)
    {X : ℝ} (hXM : (M : ℝ) ≤ X) (hX2 : 2 ≤ X)
    (y : Fin (M+1) → ℝ) (hy : ∀ i, 0 ≤ y i) :
    rescaledLoss R τ (fun i => linearDyadic (keepSteps X) (y i)) ≤
      rescaledLoss R τ y + 1 / (16 * X) := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hx : 0 < X := by linarith
  have hs : Real.sqrt (M:ℝ) ≤ (M:ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) M)]
  unfold rescaledLoss
  let C := 2 * (2 * Real.sqrt (M:ℝ)) / (2:ℝ)^keepSteps X
  have hcost : (∑ _i : Fin M, C) ≤ 1 / (16 * X) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hm2 := mul_le_mul hXM (hs.trans hXM) (Real.sqrt_nonneg _) hx.le
    linarith only [(keepSteps_bounds hX2).2.2, mul_le_mul_of_nonneg_right hm2 hx.le,
      pow_nonneg hx.le 3]
  refine le_trans ?_ (add_le_add_right hcost _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (hermitian_bounds_of_l2_opNorm (R i)).2
  have hr := τ.exp_val_le_exp_val h
  change τ.exp_val (R i) ≤ ⟪τ.M, ‖(R i).mat‖ • (1 : HermitianMat d ℂ)⟫ at hr
  rw [real_inner_smul_right, show ⟪τ.M, (1 : HermitianMat d ℂ)⟫ = 1 by simp] at hr
  rw [sub_sub, sub_sub]
  exact linear_round_error (by positivity) (by linarith [hR i]) (hy _)

def roundedLinearRisk (B : ℕ) {M T N : ℕ} (R : Fin M → HermitianMat d ℂ)
    (P : Fin (M+1) → HermitianMat d ℂ) (τ : MState d) (b : ℝ) (q : ℕ)
    (u : Fin T → ℝ) : ℝ :=
  let ρ_init : MState (KeepSpace B (M+1) T N d) :=
    (productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T (M+1) N)
  let ρ_final : MState (KeepSpace B (M+1) T N d) :=
    mstateConj (linearRun B P b u) (linearRun_unitary B P b u) ρ_init
  match keepCrossing T b u with
  | some j =>
      let β := keepBetaRaw T u j.succ
      ∑ m : Fin (M+1) → Fin (N+1),
        ((keepCountPOVM (B := B) (d_reg := d) j).measure ρ_final m : ℝ) *
          rescaledLoss R τ (fun i => linearDyadic q (keepEstVal β m 0 i))
  | none => rescaledLoss R τ (fun _ => 0)

lemma roundedLinearRisk_le (B : ℕ) {M T N : ℕ} (hM : 1 ≤ M) (R : Fin M → HermitianMat d ℂ)
    (hR : ∀ i, ‖(R i).mat‖ ≤ 1 / 2) (τ : MState d)
    {X : ℝ} (hXM : (M : ℝ) ≤ X) (hX2 : 2 ≤ X)
    (P : Fin (M+1) → HermitianMat d ℂ) (b : ℝ) (u : Fin T → ℝ) :
    roundedLinearRisk B (N := N) R P τ b (keepSteps X) u ≤
      rescaledCondRisk B (N := N) R P τ b u + 1 / (16 * X) := by
  have hx : 0 < X := by linarith
  unfold roundedLinearRisk rescaledCondRisk
  cases hk : keepCrossing T b u with
  | none => exact le_add_of_nonneg_right (by positivity)
  | some j =>
    dsimp only
    have hmean {Y : Type} [Fintype Y] (p : ProbDistribution Y) (f g : Y → ℝ)
        (hf : ∀ i, f i ≤ g i + 1 / (16 * X)) :
        ∑ i, (p i : ℝ) * f i ≤ ∑ i, (p i : ℝ) * g i + 1 / (16 * X) := by
      have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        mul_le_mul_of_nonneg_left (hf i) (prob_nonneg p i)
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.normalized, one_mul] at hh
      exact hh
    refine hmean _ _ _ fun m => linear_round_loss hM R hR τ hXM hX2 _ fun i => ?_
    simp only [keepEstVal, sub_zero]
    exact le_max_left _ _

end WUP.WeakMeasurement
