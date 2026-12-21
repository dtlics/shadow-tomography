import WUP.ADAPTGradients.StructuralL1Core

/-! Finite scale and inverse-variance amplification budget on the good calibration event. -/
namespace WUP.ADAPTGradients.L1
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
private lemma unitary_opNorm_le_one {d : Type} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) : ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hL : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ ^ 2 = vecNormSq (U *ᵥ v.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have hR : ‖v‖ ^ 2 = vecNormSq v.ofLp := by rw [EuclideanSpace.norm_sq_eq]; rfl
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [hL, hR, vecNormSq_unitary_mulVec hU]
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ ≤ ‖v‖ := by
    nlinarith only [hsq, norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) U v), norm_nonneg v]
  exact hle


def residual {n : ℕ} (H : HermitianMat (QubitVec n) ℂ) (ψ : Ket (QubitVec n)) :=
  vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)

lemma pauli_bound {n : ℕ} (P : PauliString n) : ‖(pauliHerm P).mat‖ ≤ 1 :=
  unitary_opNorm_le_one (pauliMat_unitary P)

lemma signal_error {n M B w a_H m_grid r y : ℕ}
    (inp : GradApproxOracleInput M B w) (hV : inp.Valid)
    (H H₀ : HermitianMat (QubitVec n) ℂ) (ψ : Ket (QubitVec n))
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (hΔ_pos : 0 < residual H ψ)
    (hsin_kt : 1 / 2 ≤ Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
      (Real.arcsin (residual H ψ / inp.lam) / Real.pi)))
    {f : ℝ} (hf : inp.tau / 4 ≤ f) (hy : 1 ≤ y)
    (hscale : |f - inp.lam * calibRatio (2 * r + 1)
      (Real.arcsin (residual H ψ / inp.lam) / Real.pi)| ≤ inp.tau / 16)
    (raw : Fin M → ℝ) :
    let p_grid := finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid)
    let V_grid := contGridSuffix H₀ inp.T m_grid
    let hV_grid := contGridSuffix_unitary H₀ inp.T m_grid
    let ρ_tomo := ampSuffixState U_H hBE_H.1 p_grid V_grid hV_grid r ψ
    (∀ j, |raw j - ρ_tomo.exp_val (liftFlagHerm (negYFlagOp (Q j)))| ≤ 1 / (8 * (y : ℝ))) →
    ∀ j, |inp.T * (inp.lam * calibRatio (2 * r + 1)
      (Real.arcsin (residual H ψ / inp.lam) / Real.pi)) * max (-1 : ℝ) (min 1 (raw j)) -
      inp.T * probExpect p_grid (fun i => gradDir H (MState.pure ψ)
        (unitaryConjHerm (V_grid i) (Q j)))| ≤ inp.T * f / (4 * (y : ℝ)) := by
  intro p_grid V_grid hV_grid ρ_tomo hraw j
  let Δ := residual H ψ
  change 0 < Δ at hΔ_pos
  let t := Real.arcsin (Δ / inp.lam) / Real.pi
  let k := 2 * r + 1
  let liftedO := fun j => liftFlagHerm (negYFlagOp (Q j))
  have hAA := grover_residual_aa_identity H hV.lam_pos U_H hBE_H ψ
  have hliftedO_norm : ∀ j : Fin M, ‖(liftedO j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le (Q j))).trans (hQ j)
  have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
      (inp.lam * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
        (negYFlagOp D) = gradDir H (MState.pure ψ) D := fun D => by
    rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
    have hsin_t : Real.sin (Real.pi * t) = Δ / inp.lam := hAA.2.1.2.2.2.2.2
    have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt]
    unfold calibRatio; rw [hsin_t]
    change inp.lam * (Δ / inp.lam / Real.sin (Real.pi * (k : ℝ) * t)) *
      (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
    field_simp [hV.lam_pos.ne', hΔ_pos.ne', hsin_k_ne]
  have hcommon := grad_common_suffix_identity H (MState.pure ψ)
    (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
    (inp.lam * calibRatio k t) inp.T hSigma p_grid V_grid hV_grid
  have hmean : ∀ j : Fin M,
      inp.T * probExpect (finUniformDist (2 ^ m_grid) (Nat.two_pow_pos m_grid))
        (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (Q j))) =
      inp.T * (inp.lam * calibRatio k t) * (ρ_tomo.exp_val (liftedO j)) := fun j => by
    rw [hcommon (Q j), ← liftFlagState_exp_val _ (negYFlagOp (Q j))]; rfl
  have hmu_le1 : ∀ j : Fin M, |ρ_tomo.exp_val (liftedO j)| ≤ 1 :=
    fun j => (exp_val_abs_le_opNorm ρ_tomo (liftedO j)).trans (hliftedO_norm j)
  let F := inp.lam * calibRatio k t
  have hF : |F| ≤ 2 * f := by
    have hh : |f - F| ≤ inp.tau / 16 := hscale
    obtain ⟨ha,hb⟩ := abs_le.mp hh
    exact abs_le.mpr ⟨by linarith only [ha,hb,hf,hV.tau_pos], by linarith only [ha,hb,hf,hV.tau_pos]⟩
  have ht := hV.T_pos
  have hf0 : 0 ≤ f := by linarith only [hf,hV.tau_pos]
  have hy0 : 0 < (y : ℝ) := Nat.cast_pos.mpr hy
  dsimp only [p_grid] at *
  rw [hmean j, ← mul_sub, abs_mul, abs_mul, abs_of_pos ht]
  have herr := (abs_clip_sub_le (hmu_le1 j)).trans (hraw j)
  calc
    _ ≤ inp.T * (2 * f) * (1 / (8 * (y : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hF ht.le) herr (abs_nonneg _) (by positivity)
    _ = _ := by ring

end
end WUP.ADAPTGradients.L1
