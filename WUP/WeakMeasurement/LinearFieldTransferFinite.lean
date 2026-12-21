import WUP.WeakMeasurement.LinearFieldTransferRounding
import WUP.WeakMeasurement.LinearFieldSeed

/-! The optional linear field on a finite grid with dyadically rounded readout.
Both errors are charged before the loss is expressed in the original units. -/

noncomputable section
namespace WUP.WeakMeasurement

open BigOperators Matrix Set WUP.Foundations WUP.GeneralTomography
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

variable {d : Type} [Fintype d] [DecidableEq d]


private lemma gridMeanAffine {T p : ℕ} (f g : Fin (2^(T*p)) → ℝ) (a c : ℝ)
    (h : ∀ i, f i ≤ a * g i + c) :
    (1/(2:ℝ)^(T*p)) * ∑ i, f i ≤
      a * ((1/(2:ℝ)^(T*p)) * ∑ i, g i) + c := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)
    (by positivity : 0 ≤ 1/(2:ℝ)^(T*p))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  push_cast
  exact le_of_eq (by field_simp)

/-- Finite dyadic seed and readout version. The four charges are 3/4 for the
ideal reference, 1/8 for the seeds, 1/16 for the pulse and 1/16 for readout. -/
theorem optional_linear_field_grid_risk [Nonempty d] {B M : ℕ}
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
    let p := keepGridBits (M+1) T N b X'
    (k : ℝ) ≤ 36 + 8 * Real.logb 2 X ∧
    (1/(2:ℝ)^(T*p)) * ∑ c : Fin (2^(T*p)),
      roundedLinearRisk B (N := N) R P τ b (keepSteps X) (gridVec T p c) ≤
      (40/3:ℝ) * (T:ℝ) * regVarSum R τ + 1/X := by
  intro X' T b N k P p
  obtain ⟨hk, hp, he⟩ := linearFieldTransfer hM R hR τ hXM hX2 hB
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0:ℝ) < M := by linarith
  have hx : 0 < X := by linarith
  have hx' : 2 ≤ X' := by unfold X'; nlinarith
  have hb : 2 ≤ b := by
    unfold b
    rw [show Real.sqrt 4096 = 64 by
      rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    nlinarith
  have hT : 1 ≤ T := le_trans (by decide : 1 ≤ 13) (keepSteps_bounds hx').1
  have hB2 : 2 ≤ B := by
    change 1 + 65536 * (T:ℝ) ≤ (B:ℝ) at hB
    have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
    exact_mod_cast (show (2:ℝ) ≤ B by linarith)
  have hN : 1 ≤ N := by unfold N keepCounterCutoff; omega
  have hg := keepGridRisk_le (by omega : 1 ≤ M+1) hT hB2 hN hb hx'
    (linearTests R) (linearTests_spec hM R hR τ).1 τ (le_rfl : keepGridBits (M+1) T N b X' ≤ p)
  refine ⟨hk, ?_⟩
  let g := fun c => keepCondRisk B (N := N) (linearTests R) τ b 0 (gridVec T p c)
  refine le_trans (gridMeanAffine (T := T) (p := p) _ g (4*(M:ℝ)) (1/(8*X)) ?_) ?_
  · intro i
    have hr := roundedLinearRisk_le B (N := N) hM R hR τ hXM hX2 P b (gridVec T p i)
    have ht := hp (gridVec T p i) (fun j => gridMid_mem_Ioc p _)
    refine hr.trans ((add_le_add_left ht _).trans ?_)
    rw [add_assoc, show 1/(16*X) + 1/(16*X) = 1/(8*X) by ring]

  · refine (add_le_add_left (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 4*(M:ℝ))) _).trans ?_
    rw [mul_add, add_assoc, show 4*(M:ℝ) * (1/(8*X')) + 1/(8*X) = 1/(4*X) by
      unfold X'; field_simp; ring]
    refine (add_le_add_left he _).trans ?_
    rw [add_assoc, show 3/(4*X) + 1/(4*X) = 1/X by ring]

/-- Worst-case retained measurement with only linear fields, finite independent
random bits and clipped dyadic counts. The final affine decoding changes units. -/
theorem optional_linear_field_finite [Nonempty d] {B M h : ℕ}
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
    let p := keepGridBits (M+1) T N b X'
    (k : ℝ) ≤ 36 + 8 * Real.logb 2 X ∧
    (1/(2:ℝ)^(T*p)) * ∑ c : Fin (2^(T*p)),
      roundedLinearRisk B (N := N) R P (productMState ω h) b (keepSteps X) (gridVec T p c) ≤
        η * regVarSum A ω + 1/X := by
  intro R X' T b N k P p
  obtain ⟨hk, hr⟩ := optional_linear_field_grid_risk hM R (fun i => linear_avg_norm hh _ (hA i))
    (productMState ω h) hXM hX2 hB
  exact ⟨hk, hr.trans (add_le_add_left (linear_batch_bound hh A ω hη hbig) _)⟩

/-- The random loss used by the finite theorem targets exactly the original
single-copy means, including the branch where all clipped estimates are zero. -/
theorem linear_rescaledLoss_original {M h : ℕ} (hh : 1 ≤ h)
    (A : Fin M → HermitianMat d ℂ) (ω : MState d) (y : Fin (M+1) → ℝ) :
    rescaledLoss (fun i => avgRegisterOp h (A i)) (productMState ω h) y =
    ∑ i : Fin M, (2 * Real.sqrt (M : ℝ) * y i.castSucc - 1/2 - ω.exp_val (A i))^2 := by
  have hh_ne : (h:ℝ) ≠ 0 := (show (0:ℝ) < h by exact_mod_cast hh).ne'
  unfold rescaledLoss
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmean : (productMState ω h).exp_val (avgRegisterOp h (A i)) = ω.exp_val (A i) := by
    unfold avgRegisterOp
    change Complex.re ((productMState ω h).m * (((h : ℝ)⁻¹) • ∑ k : Fin h, regHerm k (A i)).mat).trace = _
    rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.mul_smul, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ k : Fin h, ((productMState ω h).m * (regHerm k (A i)).mat).trace.re = ω.exp_val (A i) :=
      fun k => productMState_exp_val_regHerm ω k (A i)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hh_ne]
  rw [hmean]

end WUP.WeakMeasurement
