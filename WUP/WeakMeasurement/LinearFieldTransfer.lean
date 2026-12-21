import WUP.WeakMeasurement.LinearFieldTransferPoint
import WUP.WeakMeasurement.LinearFieldTransferBudget
import WUP.WeakMeasurement.LinearFieldRescale
noncomputable section
namespace WUP.WeakMeasurement

open BigOperators Matrix Set WUP.Foundations WUP.GeneralTomography
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

variable {d : Type} [Fintype d] [DecidableEq d]


def linearPolyTests {M : ℕ} (R : Fin M → HermitianMat d ℂ) (k : ℕ) :
    Fin (M+1) → HermitianMat d ℂ :=
  Fin.snoc (linearBase R) (sqrtPolyHerm k (linearD R))

/-- Uniform in the choice of seeds. The reference cost has 3/4 of the additive
budget, the polynomial substitution costs 1/16, and we reserve 3/16. -/
theorem linearFieldTransfer [Nonempty d] {B M : ℕ}
    (hM : 1 ≤ M) (R : Fin M → HermitianMat d ℂ)
    (hR : ∀ i, ‖(R i).mat‖ ≤ 1 / 2) (τ : MState d)
    {X : ℝ} (hXM : (M : ℝ) ≤ X) (hX2 : 2 ≤ X)
    (hB : 1 + 65536 * (keepSteps (4 * (M : ℝ) * X) : ℝ) ≤ (B : ℝ)) :
    let X' := 4 * (M : ℝ) * X
    let T := keepSteps X'
    let b := 2 * Real.sqrt 4096 * ((M:ℝ)+1) * X'
    let N := keepCounterCutoff T b
    let k := keepOptionalFieldOrder X'
    let P := linearPolyTests R k
    (k : ℝ) ≤ 36 + 8 * Real.logb 2 X ∧
    (∀ u : Fin T → ℝ, (∀ j, u j ∈ Ioc (0:ℝ) 1) →
      rescaledCondRisk B (N := N) R P τ b u ≤
        4 * (M:ℝ) * keepCondRisk B (N := N) (linearTests R) τ b 0 u + 1 / (16 * X)) ∧
    4 * (M:ℝ) * retainedBatchRisk B (T := T) (N := N) (linearTests R) τ b 0 ≤
      (40 / 3 : ℝ) * (T:ℝ) * regVarSum R τ + 3 / (4 * X) := by
  intro X' T b N k P
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0:ℝ) < M := by linarith
  have hx : 0 < X := by linarith
  have hx' : 2 ≤ X' := by unfold X'; nlinarith
  have hx0 : 0 < X' := by linarith
  have hxl : 2 * ((M+1:ℕ):ℝ) ≤ X' := by unfold X'; push_cast; nlinarith
  have hb : 1 ≤ b := by
    unfold b
    rw [show Real.sqrt 4096 = 64 by
      rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    nlinarith
  have hT : 1 ≤ T := le_trans (by decide : 1 ≤ 13) (keepSteps_bounds hx').1
  have hB1 : 1 ≤ B := by
    change 1 + 65536 * (T:ℝ) ≤ (B:ℝ) at hB
    exact_mod_cast (show (1:ℝ) ≤ B by linarith [Nat.cast_nonneg (α := ℝ) T])
  obtain ⟨hS, hsq, hvar⟩ := linearTests_spec hM R hR τ
  obtain ⟨hk, herr⟩ := item23_optional_field_precision_check hM hXM hX2
  refine ⟨hk, ?_, ?_⟩
  · intro u hu
    obtain ⟨hd0, hd4⟩ := linearD_bounds hM R hR τ
    have hnorm : ‖linearRun B (N := N) (linearTests R) b u - linearRun B P b u‖ ≤
        1 / (16 * ((M:ℝ)+1) * X') :=
      (linearRun_norm hB1 (linearBase R) (linearD R) hd0 hd4 k hb u hu).trans herr
    have hp := linearCondRisk_le hB1 hT hb (by positivity) _ _ hS hsq τ u hu hnorm
    refine (rescaledCondRisk_le B hM R P τ b u).trans
      ((mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4 * (M:ℝ))).trans ?_)
    rw [mul_add]
    apply add_le_add le_rfl
    apply le_of_eq
    unfold X'
    field_simp
  · have he := linear_exact_risk (by omega : 1 ≤ M+1) _ hS τ hx' hxl hB
    rw [Nat.cast_add, Nat.cast_one] at he
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4 * (M:ℝ))).trans ?_
    rw [mul_add]
    apply add_le_add
    · change 4 * (M:ℝ) * (10 * (T:ℝ) * regVarSum (linearTests R) τ) ≤ _
      linarith only [mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg (α := ℝ) T)]
    · unfold X'
      field_simp
      norm_num

end WUP.WeakMeasurement
