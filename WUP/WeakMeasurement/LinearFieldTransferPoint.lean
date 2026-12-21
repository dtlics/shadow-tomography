import WUP.WeakMeasurement.LinearFieldTransferNorm
import WUP.WeakMeasurement.LinearFieldScalar
noncomputable section
namespace WUP.WeakMeasurement

open BigOperators Matrix Set WUP.Foundations WUP.GeneralTomography
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

variable {d : Type} [Fintype d] [DecidableEq d]


/-- Compare the actual modified Born law with the original protocol before taking
any average. The scalar phase disappears and the no-crossing branches agree. -/
lemma linearCondRisk_le {B M T N : ℕ} (hB : 1 ≤ B) (hT : 1 ≤ T)
    {b ε : ℝ} (hb : 1 ≤ b) (hε : 0 ≤ ε)
    (S P : Fin (M+1) → HermitianMat d ℂ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1) (hsq : ∑ i, S i ^ 2 = 1)
    (τ : MState d) (u : Fin T → ℝ) (hu : ∀ j, u j ∈ Ioc (0:ℝ) 1)
    (herr : ‖linearRun B (N := N) S b u - linearRun B P b u‖ ≤ ε) :
    linearCondRisk B (N := N) S P τ b u ≤
      keepCondRisk B (N := N) S τ b 0 u + ((M:ℝ)+1) * ε := by
  obtain ⟨θ, hθ⟩ := keepPrefixUnitary_optionalLinearField_phase (N := N) hB hT hb S hsq u hu
  unfold linearCondRisk keepCondRisk
  cases hc : keepCrossing T b u with
  | none => exact le_add_of_nonneg_right (by positivity)
  | some j =>
    dsimp only
    refine le_trans (linear_expect_le _ _ (C := (M:ℝ)+1) _ ?_) (add_le_add_right ?_ _)
    swap
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (povm_tvDist_le_opNorm_up_to_phase _ _ _ θ _).trans ?_
      rw [hθ]
      exact herr
    · intro m
      refine ⟨Finset.sum_nonneg fun i _ => sq_nonneg _, ?_⟩
      refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_) (by simp)
      intro i _
      obtain ⟨hl, hr⟩ := linear_exp_val τ (hS i)
      have ht : ∀ x : ℝ, (clip01 x - τ.exp_val (S i)) ^ 2 ≤ 1 := by
        intro x
        have ha : 0 ≤ clip01 x := le_max_left _ _
        have hb' : clip01 x ≤ 1 := max_le zero_le_one (min_le_left _ _)
        nlinarith [mul_nonneg (sub_nonneg.mpr (show clip01 x - τ.exp_val (S i) ≤ 1 by linarith))
          (show 0 ≤ 1 + (clip01 x - τ.exp_val (S i)) by linarith)]
      simp only [keepEstVal, sub_zero]
      exact ht _

end WUP.WeakMeasurement
