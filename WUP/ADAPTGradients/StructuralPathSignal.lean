import WUP.ADAPTGradients.StructuralL1Signal

/-! Finite scale and inverse-variance amplification budget on the good calibration event. -/
namespace WUP.ADAPTGradients.L1
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

lemma path_signal_error {n M B w a_H R r y : ℕ}
    (inp : GradApproxOracleInput M B w) (hV : inp.Valid)
    (H : HermitianMat (QubitVec n) ℂ) (ψ : Ket (QubitVec n))
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (p_grid : ProbDistribution (Fin R))
    (V_grid : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_grid : ∀ i, V_grid i ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hΔ_pos : 0 < residual H ψ)
    (hsin_kt : 1 / 2 ≤ Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
      (Real.arcsin (residual H ψ / inp.lam) / Real.pi)))
    {f : ℝ} (hf : inp.tau / 4 ≤ f) (hy : 1 ≤ y)
    (hscale : |f - inp.lam * calibRatio (2 * r + 1)
      (Real.arcsin (residual H ψ / inp.lam) / Real.pi)| ≤ inp.tau / 16)
    (raw : Fin M → ℝ) :
    let ρ_tomo := ampSuffixState U_H hBE_H.1 p_grid V_grid hV_grid r ψ
    (∀ j, |raw j - ρ_tomo.exp_val (liftFlagHerm (negYFlagOp (Q j)))| ≤ 1 / (8 * (y : ℝ))) →
    ∀ j, |inp.T * (inp.lam * calibRatio (2 * r + 1)
      (Real.arcsin (residual H ψ / inp.lam) / Real.pi)) * max (-1 : ℝ) (min 1 (raw j)) -
      inp.T * probExpect p_grid (fun i => gradDir H (MState.pure ψ)
        (unitaryConjHerm (V_grid i) (Q j)))| ≤ inp.T * f / (4 * (y : ℝ)) := by
  intro ρ_tomo hraw j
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
    have hD : Δ ≠ 0 := hΔ_pos.ne'
    field_simp [hV.lam_pos.ne', hD, hsin_k_ne]
  have hcommon := grad_common_suffix_identity H (MState.pure ψ)
    (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
    (inp.lam * calibRatio k t) inp.T hSigma p_grid V_grid hV_grid
  have hmean : ∀ j : Fin M,
      inp.T * probExpect p_grid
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
  rw [hmean j, ← mul_sub, abs_mul, abs_mul, abs_of_pos ht]
  have herr := (abs_clip_sub_le (hmu_le1 j)).trans (hraw j)
  calc
    _ ≤ inp.T * (2 * f) * (1 / (8 * (y : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hF ht.le) herr (abs_nonneg _) (by positivity)
    _ = _ := by ring


def pathTiedTarget {R n M B : ℕ} (H : HermitianMat (QubitVec n) ℂ)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (coeff : Fin B → Fin M → ℝ) (T : ℝ)
    (p : ProbDistribution (Fin R)) (V : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (ρ : MState (QubitVec n)) (b : Fin B) :=
  ∑ j : Fin M, coeff b j * (T * probExpect p (fun i => gradDir H ρ (unitaryConjHerm (V i) (Q j))))

theorem path_stage2_tied_err_le {R n M B_tied w_in : ℕ} (hM : 1 ≤ M)
    (inp : GradApproxOracleInput M B_tied w_in) (hV : inp.Valid)
    (H : HermitianMat (QubitVec n) ℂ) (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (ψ : Ket (QubitVec n)) (p_grid : ProbDistribution (Fin R))
    (V_grid : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    {f_clamped : ℝ} (hf0 : 0 ≤ f_clamped) (hf_le : f_clamped ≤ 2 * inp.upperLam)
    {r y : ℕ} (hy_ge : f_clamped / inp.tau ≤ (y : ℝ)) (hy_pos : 0 < y)
    {out_val : ℝ} {raw_est : Fin M → ℝ} (b : Fin B_tied)
    (hscale : |f_clamped - inp.lam * calibRatio (2 * r + 1)
      (Real.arcsin (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) / inp.lam) / Real.pi)| ≤
      inp.tau / 16)
    (hgrid_target : ∀ j : Fin M,
      |inp.T * (inp.lam * calibRatio (2 * r + 1)
          (Real.arcsin (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) / inp.lam) / Real.pi)) *
        (max (-1 : ℝ) (min 1 (raw_est j))) -
       inp.T * probExpect p_grid
         (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (Q j)))| ≤
      inp.T * f_clamped / (4 * (y : ℝ)))
    (hpost : |out_val - ∑ j : Fin M, inp.betaHat b j * (inp.T * f_clamped * max (-1 : ℝ) (min 1 (raw_est j)))| ≤
      inp.eps / 8) :
    |out_val - pathTiedTarget H Q inp.betaMat inp.T p_grid V_grid (MState.pure ψ) b| ≤ 11 * inp.eps / 32 := by
  set t := Real.arcsin (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) / inp.lam) / Real.pi
  set f_true := inp.lam * calibRatio (2 * r + 1) t
  set clipped : Fin M → ℝ := fun j => max (-1 : ℝ) (min 1 (raw_est j))
  have hclip_abs : ∀ j, |clipped j| ≤ 1 := fun j =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  -- Term 2: `|∑ β̂ T f_clamped clipped - ∑ β T f_clamped clipped| ≤ ε / 16`
  have hbeta_term :
      |∑ j : Fin M, inp.betaHat b j * (inp.T * f_clamped * clipped j) -
        ∑ j : Fin M, inp.betaMat b j * (inp.T * f_clamped * clipped j)| ≤ inp.eps / 16 := by
    rw [← Finset.sum_sub_distrib]
    have hΛ_pos : 0 < inp.upperLam := lt_of_lt_of_le hV.lam_pos (approx_upperLam_bounds inp hV).1
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ j : Fin M,
        |inp.betaHat b j * (inp.T * f_clamped * clipped j) -
          inp.betaMat b j * (inp.T * f_clamped * clipped j)| ≤ inp.eps / (16 * (M : ℝ)) := fun j => by
      rw [← sub_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hV.T_pos, abs_of_nonneg hf0]
      have hbh := (approx_betaHat_err_le hM inp hV b j).1
      have hT_pos := hV.T_pos
      have hε_pos := hV.eps_pos
      calc |inp.betaHat b j - inp.betaMat b j| * (inp.T * f_clamped * |clipped j|)
          ≤ (inp.eps / (32 * (M : ℝ) * inp.T * inp.upperLam)) * (inp.T * (2 * inp.upperLam) * 1) := by
            refine mul_le_mul hbh ?_ (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hf_le hT_pos.le) (hclip_abs j) (abs_nonneg _)
              (by positivity)
        _ = inp.eps / (16 * (M : ℝ)) := by
            have := hV.T_pos.ne'; have := hΛ_pos.ne'; have := hMpos.ne'; field_simp; ring
    calc |∑ j : Fin M, (inp.betaHat b j * (inp.T * f_clamped * clipped j) -
            inp.betaMat b j * (inp.T * f_clamped * clipped j))|
        ≤ ∑ j : Fin M, |inp.betaHat b j * (inp.T * f_clamped * clipped j) -
            inp.betaMat b j * (inp.T * f_clamped * clipped j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin M, inp.eps / (16 * (M : ℝ)) := Finset.sum_le_sum fun j _ => hterm j
      _ = (M : ℝ) * (inp.eps / (16 * (M : ℝ))) := by simp
      _ = inp.eps / 16 := by field_simp [hMpos.ne']
  -- Term 3: `|∑ β T f_clamped clipped - pathTiedTarget| ≤ (5/32) ε`
  have hgrid_term :
      |∑ j : Fin M, inp.betaMat b j * (inp.T * f_clamped * clipped j) -
        pathTiedTarget H Q inp.betaMat inp.T p_grid V_grid (MState.pure ψ) b| ≤ 5 * inp.eps / 32 := by
    unfold pathTiedTarget
    rw [← Finset.sum_sub_distrib]
    have hβTτ : inp.beta * inp.T * inp.tau = inp.eps / 2 := by
      unfold GradApproxOracleInput.tau
      have := hV.beta_pos.ne'; have := hV.T_pos.ne'; field_simp
    have hfy_le : f_clamped / (4 * (y : ℝ)) ≤ inp.tau / 4 := by
      have hyR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy_pos
      have hτ := hV.tau_pos
      have h1 : f_clamped ≤ (y : ℝ) * inp.tau := (div_le_iff₀ hτ).mp hy_ge
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hterm : ∀ j : Fin M,
        |inp.betaMat b j * (inp.T * f_clamped * clipped j) -
          inp.betaMat b j * (inp.T * probExpect p_grid
            (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (Q j))))| ≤
        |inp.betaMat b j| * (5 * inp.T * inp.tau / 16) := fun j => by
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have htri : |inp.T * f_clamped * clipped j -
            inp.T * probExpect p_grid
              (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (Q j)))| ≤
          |inp.T * f_clamped * clipped j - inp.T * f_true * clipped j| +
          |inp.T * f_true * clipped j -
            inp.T * probExpect p_grid
              (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (Q j)))| :=
        abs_sub_le _ _ _
      have hs1 : |inp.T * f_clamped * clipped j - inp.T * f_true * clipped j| ≤ inp.T * inp.tau / 16 := by
        rw [show inp.T * f_clamped * clipped j - inp.T * f_true * clipped j =
              inp.T * (f_clamped - f_true) * clipped j by ring,
            abs_mul, abs_mul, abs_of_pos hV.T_pos]
        calc inp.T * |f_clamped - f_true| * |clipped j|
            ≤ inp.T * (inp.tau / 16) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hscale hV.T_pos.le) (hclip_abs j) (abs_nonneg _)
                (mul_nonneg hV.T_pos.le (by have := hV.tau_pos; positivity))
          _ = inp.T * inp.tau / 16 := by ring
      have hs2 : |inp.T * f_true * clipped j -
            inp.T * probExpect p_grid
              (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (Q j)))| ≤
          inp.T * inp.tau / 4 := by
        refine (hgrid_target j).trans ?_
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hfy_le hV.T_pos.le
      linarith
    calc |∑ j : Fin M, (inp.betaMat b j * (inp.T * f_clamped * clipped j) -
            inp.betaMat b j * (inp.T * probExpect p_grid
              (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (Q j)))) )|
        ≤ ∑ j : Fin M, |inp.betaMat b j * (inp.T * f_clamped * clipped j) -
            inp.betaMat b j * (inp.T * probExpect p_grid
              (fun i => gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (Q j))))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, |inp.betaMat b j| * (5 * inp.T * inp.tau / 16) := Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin M, |inp.betaMat b j|) * (5 * inp.T * inp.tau / 16) := (Finset.sum_mul _ _ _).symm
      _ ≤ inp.beta * (5 * inp.T * inp.tau / 16) :=
          mul_le_mul_of_nonneg_right (hV.beta_row b) (by have := hV.T_pos; have := hV.tau_pos; positivity)
      _ = 5 * (inp.beta * inp.T * inp.tau) / 16 := by ring
      _ = 5 * inp.eps / 32 := by rw [hβTτ]; ring
  change |out_val - ∑ j : Fin M, inp.betaHat b j * (inp.T * f_clamped * clipped j)| ≤ _ at hpost
  exact (abs_sub_le _ _ _).trans (add_le_add hpost ((abs_sub_le _ _ _).trans
    (add_le_add hbeta_term hgrid_term)) |>.trans (by linarith))

/-- Joint error budget for an arbitrary finite suffix distribution. The unused
    21/32 of the error covers the sampled path and discretization biases. -/
theorem path_stage2_signal_and_post {n M B w a_H R r y : ℕ} (hM : 1 ≤ M)
    (inp : GradApproxOracleInput M B w) (hV : inp.Valid)
    (H : HermitianMat (QubitVec n) ℂ) (ψ : Ket (QubitVec n))
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (p : ProbDistribution (Fin R))
    (V : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : ∀ i, V i ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hΔ : 0 < residual H ψ)
    (hsin : 1 / 2 ≤ Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) *
      (Real.arcsin (residual H ψ / inp.lam) / Real.pi)))
    {f : ℝ} (hf : inp.tau / 4 ≤ f) (hup : f ≤ 2 * inp.upperLam)
    (hfy : f / inp.tau ≤ (y : ℝ)) (hy : 1 ≤ y)
    (hscale : |f - inp.lam * calibRatio (2 * r + 1)
      (Real.arcsin (residual H ψ / inp.lam) / Real.pi)| ≤ inp.tau / 16)
    (raw : Fin M → ℝ) (out : Fin B → ℝ)
    (hraw : ∀ j, |raw j - (ampSuffixState U_H hBE_H.1 p V hU r ψ).exp_val
      (liftFlagHerm (negYFlagOp (Q j)))| ≤ 1 / (8 * (y : ℝ)))
    (hpost : ∀ b, |out b - ∑ j : Fin M, inp.betaHat b j *
      (inp.T * f * max (-1 : ℝ) (min 1 (raw j)))| ≤ inp.eps / 8) :
    ∀ b, |out b - pathTiedTarget H Q inp.betaMat inp.T p V (MState.pure ψ) b| ≤
      11 * inp.eps / 32 := by
  intro b
  have hsig := path_signal_error inp hV H ψ U_H hBE_H Q hQ p V hU hΔ hsin hf hy hscale raw hraw
  exact path_stage2_tied_err_le hM inp hV H Q ψ p V (r := r) (raw_est := raw)
    (by linarith [hV.tau_pos]) hup hfy hy b hscale hsig (hpost b)

end
end WUP.ADAPTGradients.L1