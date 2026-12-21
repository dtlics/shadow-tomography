import WUP.WeakMeasurement.LinearFieldTransferCore
import WUP.GeneralTomography.GatesCore

noncomputable section
namespace WUP.WeakMeasurement

open scoped RealInnerProductSpace
open BigOperators Matrix Set WUP.Foundations WUP.GeneralTomography
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

variable {d : Type} [Fintype d] [DecidableEq d]

private lemma linear_op_le {U V : Matrix d d ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ψ : EuclideanSpace ℂ d, ‖ψ‖ ≤ 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U ψ - Matrix.toEuclideanCLM (𝕜 := ℂ) V ψ‖ ≤ C) :
    ‖V - U‖ ≤ C := by
  rw [norm_sub_rev, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have ht := h ((↑(‖v‖⁻¹) : ℂ) • v) (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hp.ne'])
  rw [map_sub, _root_.sub_apply]
  rw [map_smul, map_smul, ← smul_sub, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)] at ht
  exact (inv_mul_le_iff₀ hp).mp ht |>.trans_eq (mul_comm _ _)

lemma linearRun_norm {B M T N : ℕ} (hB : 1 ≤ B)
    (A : Fin M → HermitianMat d ℂ) (D : HermitianMat d ℂ)
    (hD0 : 0 ≤ D) (hD4 : D ≤ (1 / 4 : ℝ) • (1 : HermitianMat d ℂ))
    (k : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (u : Fin T → ℝ) (hu : ∀ j, u j ∈ Ioc (0 : ℝ) 1) :
    ‖linearRun B (N := N) (Fin.snoc A (hermitianFunc D (fun x => Real.sqrt (1-x)))) b u -
      linearRun B (N := N) (Fin.snoc A (sqrtPolyHerm k D)) b u‖ ≤
    4 * (T : ℝ) * b * Real.sqrt (4096 * (N : ℝ)) * (1 / 4 : ℝ) ^ (k+1) := by
  have hb0 : 0 ≤ b := by linarith
  refine linear_op_le (by positivity) fun ψ hψ =>
    optional_linear_field_pulse_duhamel_budget hB A D hD0 hD4 k hb0 (r := 4096) (by norm_num)
      (fun j => min (keepBetaRaw T u j.castSucc) b) (keepEffTime T b u) ?_ ?_ ?_ ψ hψ
  · intro j
    rw [abs_of_nonneg (le_min (keepBetaRaw_pos (fun a => (hu a).1) _).le hb0)]
    exact min_le_right _ _
  · intro j
    unfold keepEffTime
    split <;> positivity
  · intro j
    unfold keepEffTime
    split
    · nlinarith [(hu j).1, (hu j).2]
    · norm_num

lemma linear_exp_val {A : HermitianMat d ℂ} (τ : MState d) (hA : 0 ≤ A ∧ A ≤ 1) :
    0 ≤ τ.exp_val A ∧ τ.exp_val A ≤ 1 := by
  refine ⟨MState.exp_val_nonneg τ hA.1, ?_⟩
  have h := MState.exp_val_nonneg τ (sub_nonneg.mpr hA.2)
  change 0 ≤ ⟪τ.M, (1 : HermitianMat d ℂ) - A⟫ at h
  rw [inner_sub_right, show ⟪τ.M, (1 : HermitianMat d ℂ)⟫ = 1 by simp] at h
  exact sub_nonneg.mp h

lemma linear_expect_le {Y : Type} [Fintype Y] (p q : ProbDistribution Y) {C : ℝ}
    (f : Y → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ C) :
    ∑ i, (p i : ℝ) * f i ≤ ∑ i, (q i : ℝ) * f i + C * tvDist q p := by
  classical
  rw [tvDist_comm, tvDist_eq_pos_part, Finset.mul_sum, Finset.sum_filter,
    ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_mul, mul_comm]
  split
  · rename_i hi
    exact mul_le_mul_of_nonneg_right (hf i).2 (sub_nonneg.mpr hi)
  · rename_i hi
    exact mul_nonpos_of_nonneg_of_nonpos (hf i).1 (sub_nonpos.mpr (le_of_not_ge hi))

end WUP.WeakMeasurement
