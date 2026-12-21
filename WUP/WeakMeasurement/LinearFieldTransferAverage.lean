import WUP.WeakMeasurement.LinearFieldTransfer
import WUP.WeakMeasurement.LinearFieldMeas
import WUP.GeneralTomography.Peeling
noncomputable section
namespace WUP.WeakMeasurement

open BigOperators Matrix Set WUP.Foundations WUP.GeneralTomography
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

variable {d : Type} [Fintype d] [DecidableEq d]


/-- Expected risk of the finite T, N, k linear experiment with uniform real seeds. -/
theorem optional_linear_field_risk [Nonempty d] {B M : ℕ}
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
    avgBox T (rescaledCondRisk B (N := N) R P τ b) ≤
      (40 / 3 : ℝ) * (T:ℝ) * regVarSum R τ + 13 / (16 * X) := by
  intro X' T b N k P
  obtain ⟨hk, hp, he⟩ := linearFieldTransfer hM R hR τ hXM hX2 hB
  have hi := boxInt_const_mul (4 * (M:ℝ))
    (boxInt_keepCondRisk (T := T) (N := N) (B := B) (linearTests R) τ b)
  have hc := boxInt_const T (1 / (16 * X))
  have h := avgBox_mono_Ioc (boxInt_rescaledCondRisk B (N := N) R P τ b) (boxInt_add hi hc) hp
  rw [avgBox_add hi hc, avgBox_const_mul, avgBox_const] at h
  refine ⟨hk, h.trans ?_⟩
  rw [show 13 / (16 * X) = 3 / (4 * X) + 1 / (16 * X) by ring, ← add_assoc]
  exact add_le_add_left he _

lemma linear_avg_norm {h : ℕ} (hh : 1 ≤ h) (A : HermitianMat d ℂ) (hA : ‖A.mat‖ ≤ 1/2) :
    ‖(avgRegisterOp h A).mat‖ ≤ 1/2 := by
  obtain ⟨hl, hu⟩ := avgRegisterOp_bounds_of_norm hh A hA
  refine hermitian_l2_opNorm_le_of_bounds _ (by norm_num) ?_ ?_
  · rw [neg_smul]
    exact neg_le_iff_add_nonneg.mpr hl
  · apply (add_le_add_iff_right ((1/2 : ℝ) • (1 : HermitianMat (Fin h → d) ℂ))).mp
    rw [← add_smul, show (1/2:ℝ) + 1/2 = 1 by norm_num, one_smul]
    exact hu

lemma linear_batch_bound {M h T : ℕ} (hh : 1 ≤ h) (R : Fin M → HermitianMat d ℂ)
    (ω : MState d) {η : ℝ} (hη : 0 < η) (hbig : 40 / 3 * (T:ℝ) / η ≤ (h:ℝ)) :
    40 / 3 * (T:ℝ) * regVarSum (fun i => avgRegisterOp h (R i)) (productMState ω h)
      ≤ η * regVarSum R ω := by
  rw [var_avgRegisterOp hh, ← mul_div_assoc]
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  apply (div_le_iff₀ hh').mpr
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hbig) (regVarSum_nonneg R ω)]

/-- The optional worst-case bound on h-copy means with the 4/3 variance cost. -/
theorem optional_linear_field_worst_case [Nonempty d] {B M h : ℕ}
    (hM : 1 ≤ M) (hh : 1 ≤ h) (A : Fin M → HermitianMat d ℂ)
    (hA : ∀ i, ‖(A i).mat‖ ≤ 1 / 2) (ω : MState d)
    {X η : ℝ} (hXM : (M : ℝ) ≤ X) (hX2 : 2 ≤ X) (hη : 0 < η)
    (hB : 1 + 65536 * (keepSteps (4 * (M : ℝ) * X) : ℝ) ≤ (B : ℝ))
    (hbig : 40 / 3 * (keepSteps (4 * (M : ℝ) * X) : ℝ) / η ≤ (h:ℝ)) :
    let R := fun i => avgRegisterOp h (A i)
    let X' := 4 * (M : ℝ) * X
    let T := keepSteps X'
    let b := 2 * Real.sqrt 4096 * ((M:ℝ)+1) * X'
    let N := keepCounterCutoff T b
    let k := keepOptionalFieldOrder X'
    let P := linearPolyTests R k
    (k : ℝ) ≤ 36 + 8 * Real.logb 2 X ∧
    avgBox T (rescaledCondRisk B (N := N) R P (productMState ω h) b) ≤
      η * regVarSum A ω + 13 / (16 * X) := by
  intro R X' T b N k P
  obtain ⟨hk, hr⟩ := optional_linear_field_risk hM R (fun i => linear_avg_norm hh _ (hA i))
    (productMState ω h) hXM hX2 hB
  exact ⟨hk, hr.trans (add_le_add_left (linear_batch_bound hh A ω hη hbig) _)⟩

end WUP.WeakMeasurement
