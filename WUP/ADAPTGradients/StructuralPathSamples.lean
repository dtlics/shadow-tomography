import WUP.ADAPTGradients.PaperClaimsClosure
import WUP.ADAPTGradients.StructuralPathSignal

/-! The sampled observable list before calibration. This separates the common
    path concentration event from the choice of tomography implementation. -/
open BigOperators Complex Matrix WUP.Foundations WUP.PauliTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator
namespace WUP.ADAPTGradients
noncomputable section

set_option maxHeartbeats 1600000

abbrev PathSamples (M K : ℕ) :=
  ∀ j : Fin M, Fin K → ((Fin (M - 1 - j.val) → Fin 4) × Bool)

section Samples
variable {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (b_coin : ℕ) {K : ℕ} (draws : PathSamples M K)

def pathSamplePaulis (idx : Fin (M * K)) : PauliString n :=
  let jq := (finProdFinEquiv : (Fin M × Fin K) ≃ Fin (M * K)).symm idx
  finitePathPauli4 ap hr_lo hr_hi b_coin jq.1 (draws jq.1 jq.2)

def pathSampleCoeffs (j : Fin M) (idx : Fin (M * K)) : ℝ :=
  let jq := (finProdFinEquiv : (Fin M × Fin K) ≃ Fin (M * K)).symm idx
  if jq.1 = j then ((K : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin jq.1 (draws jq.1 jq.2)) else 0
end Samples

/-- The optimal flag is used solely as an analytical witness in the concentration proof.
No preparation oracle for it is required. -/
lemma pathResidualFlag {n R : ℕ} (ρ₀ : MState (Qubit × QubitVec n)) (H : HermitianMat (QubitVec n) ℂ) (ψ : Ket (QubitVec n))
    (T : ℝ) (p_suf : ProbDistribution (Fin R))
    (V_suf : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ∃ σ : MState (QubitVec (n+1)), ∀ D : HermitianMat (QubitVec n) ℂ,
      T * L1.residual H ψ * σ.exp_val (liftFlagHerm (negYFlagOp D)) =
        T * probExpect p_suf (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) D)) := by
  have hflag : ∃ ρ : MState (Qubit × QubitVec n), ∀ D : HermitianMat (QubitVec n) ℂ,
      L1.residual H ψ * ρ.exp_val (negYFlagOp D) = gradDir H (MState.pure ψ) D := by
    have hg := grad_residual_norm_identity H ψ
    rcases (show 0 ≤ L1.residual H ψ from vecNorm_nonneg _).eq_or_lt with he | hp
    · refine ⟨ρ₀, ?_⟩
      intro D
      have hu : |gradDir H (MState.pure ψ) D| ≤ ‖D.mat‖ * L1.residual H ψ := hg.2.2.1.1 D
      rw [← he, mul_zero] at hu
      rw [← he, zero_mul, abs_nonpos_iff.mp hu]
    · refine ⟨MState.pure (optimalResidualFlagKet H ψ hp), fun D => ?_⟩
      rw [hg.2.2.2 hp D]
      exact mul_div_cancel₀ _ hp.ne'
  obtain ⟨sigma_r, hr⟩ := hflag
  let hI_Vd : ∀ s : Fin R, ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (V_suf s)ᴴ) ∈
      Matrix.unitaryGroup (Qubit × QubitVec n) ℂ := fun s => by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker (1 : Matrix Qubit Qubit ℂ) (V_suf s)ᴴ,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    have hV'V : (V_suf s)ᴴ * V_suf s = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff').mp (hV_suf s)
      rwa [Matrix.star_eq_conjTranspose] at h
    rw [hV'V, Matrix.one_kronecker_one]
  refine ⟨liftFlagState (mixMState p_suf (fun s =>
    unitaryConjState ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (V_suf s)ᴴ) (hI_Vd s) sigma_r)), ?_⟩
  intro D
  rw [liftFlagState_exp_val]
  symm
  exact grad_common_suffix_identity H (MState.pure ψ) sigma_r (L1.residual H ψ) T hr p_suf V_suf hV_suf D

theorem structuralPathSamples
    {n M R a_H : ℕ} (hM : 2 ≤ M) (hR : 0 < R)
    (H H₀ : HermitianMat (QubitVec n) ℂ) {lamH T : ℝ} (hlam : 0 < lamH) (hT : 0 < T)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ (T / (R : ℝ)) r ℓ ≤ r i)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {ε δ δ_a : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (ap : FinitePathApprox Q θ (T / (R : ℝ)) r δ_a) (b_coin b_step : ℕ)
    (hprec_path : (M : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) + 6 / ((2 ^ b_coin : ℕ) : ℝ) ≤
      ε / (8 * (lamH * T)))
    (Y : ℝ) (hY : 0 < Y)
    (hprec_step : ((R : ℝ) / ((2 ^ b_step : ℕ) : ℝ)) * (lamH * T) ≤ ε / 4) :
    let h := T / (R : ℝ)
    let S₀ := unitaryEvol H₀ h * pauliRotProd Q θ h 0 M
    let hU₀ : S₀ ^ R * U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
        (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q θ h 0 M)) R) hU_ref
    let V_s : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun s =>
      S₀ ^ (R - 1 - s.val) * unitaryEvol H₀ h
    let _hV_s : ∀ s : Fin R, V_s s ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun _s =>
      Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
        (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q θ h 0 M)) _) (unitaryEvol_unitary H₀ h)
    let W_of : Fin M → Matrix (QubitVec n) (QubitVec n) ℂ := fun j =>
      pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
    let deriv : Ket (QubitVec n) → Fin M → ℝ := fun ψ_ref j =>
      let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU₀ ψ_ref
      T * probExpect (finUniformDist R hR) (fun s =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))
    let L := Y
    let d₀ : ℕ := (pauliCommMatrix Q).rank / 2
    let K_p : ℕ := max 1 (Nat.ceil (2304 * L ^ 2 * (Nat.clog 2 (Nat.ceil (4 * (M : ℝ) / δ)) : ℝ)))
    let PathDraw : Fin M → Type := fun j => Fin K_p → ((Fin (M - 1 - j.val) → Fin 4) × Bool)
    let multiDist : ProbDistribution (∀ j : Fin M, PathDraw j) :=
      probProdPi fun j => probProdPi fun _ : Fin K_p =>
        finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j
    -- (1) Exact `HasDerivAt` for every reference state `ψ_ref` and `j : Fin M`
    (∀ (ψ_ref : Ket (QubitVec n)) (j : Fin M),
      let S : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t =>
        unitaryEvol H₀ h * pauliRotProd Q (Function.update θ j t) h 0 M
      let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t => S t ^ R * U_ref
      let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun t =>
        Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
          (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q (Function.update θ j t) h 0 M)) R) hU_ref
      HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) (MState.pure ψ_ref)).exp_val H)
        (deriv ψ_ref j) (θ j)) ∧
    (∀ draws : PathSamples M K_p,
      (∀ j, ∑ i, |pathSampleCoeffs ap hr_lo hr_hi b_coin draws j i| ≤ 6) ∧
      (pauliCommMatrix (pathSamplePaulis ap hr_lo hr_hi b_coin draws)).rank / 2 ≤ d₀) ∧
    ∀ ψ_ref : Ket (QubitVec n),
      let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU₀ ψ_ref
      L1.residual H ψ * T / ε ≤ Y →
      1 - δ / 2 ≤ probEvent multiDist (fun draws =>
        ∀ j, |L1.pathTiedTarget H
          (fun i => pauliHerm (pathSamplePaulis ap hr_lo hr_hi b_coin draws i))
          (pathSampleCoeffs ap hr_lo hr_hi b_coin draws) T (dyadicUnifStepDist R hR b_step)
          V_s (MState.pure ψ) j - deriv ψ_ref j| ≤ ε / 2) := by
  intro h S₀ hU₀ V_s hV_s W_of deriv L d₀ K_p PathDraw multiDist
  -- Part 1: Exact `HasDerivAt` directly from `product_formula_deriv`
  have hPart1 : ∀ (ψ_ref : Ket (QubitVec n)) (j : Fin M),
      let S : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t =>
        unitaryEvol H₀ h * pauliRotProd Q (Function.update θ j t) h 0 M
      let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t => S t ^ R * U_ref
      let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun t =>
        Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
          (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q (Function.update θ j t) h 0 M)) R) hU_ref
      HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) (MState.pure ψ_ref)).exp_val H)
        (deriv ψ_ref j) (θ j) := by
    intro ψ_ref j S U hU
    have hpd := product_formula_deriv H H₀ Q θ T hR U_ref hU_ref (MState.pure ψ_ref) j
    dsimp only at hpd
    refine hpd.congr_deriv ?_
    have hupd : Function.update θ j (θ j) = θ := Function.update_eq_self j θ
    have hpure : unitaryConjState (S₀ ^ R * U_ref) hU₀ (MState.pure ψ_ref) =
        MState.pure (unitaryMulKet (S₀ ^ R * U_ref) hU₀ ψ_ref) :=
      unitaryConjState_pure (S₀ ^ R * U_ref) hU₀ ψ_ref
    have hUeq : (unitaryEvol H₀ (T / (R : ℝ)) * pauliRotProd Q (Function.update θ j (θ j)) (T / (R : ℝ)) 0 M) ^ R * U_ref =
        S₀ ^ R * U_ref := by rw [hupd]
    have hgen : ∀ (A B : Matrix (QubitVec n) (QubitVec n) ℂ) (hA : A ∈ Matrix.unitaryGroup _ ℂ)
        (hB : B ∈ Matrix.unitaryGroup _ ℂ), A = B →
        unitaryConjState A hA (MState.pure ψ_ref) = unitaryConjState B hB (MState.pure ψ_ref) := by
      rintro A _ hA hB rfl; rfl
    have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
    have hunif_eq : ∀ s : Fin R, (ProbDistribution.uniform (α := Fin R) s : ℝ) = (finUniformDist R hR s : ℝ) := fun s => by
      rw [finUniformDist_apply hR s]; simp [ProbDistribution.uniform]
    dsimp only [deriv]
    unfold probExpect
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hunif_eq s, hgen _ _ _ hU₀ hUeq, hpure, hupd]
  refine ⟨hPart1, ?_⟩
  have hKp1 : 1 ≤ K_p := le_max_left 1 _
  have hM1 : 1 ≤ M := by omega
  have hMK : 2 ≤ M * K_p := by nlinarith
  let eIdx : (Fin M × Fin K_p) ≃ Fin (M * K_p) := finProdFinEquiv
  have hLpos : 0 < L := by dsimp only [L]; positivity
  have hδ2_pos : 0 < δ / 2 := by positivity
  have hδ2_lt : δ / 2 < 1 / 2 := by linarith
  let p_step : ProbDistribution (Fin R) := dyadicUnifStepDist R hR b_step
  constructor
  · intro draws
    let P_samp : Fin (M * K_p) → PauliString n := fun idx =>
      let jq := eIdx.symm idx
      finitePathPauli4 ap hr_lo hr_hi b_coin jq.1 (draws jq.1 jq.2)
    let β_draw : Fin M → Fin (M * K_p) → ℝ := fun j idx =>
      let jq := eIdx.symm idx
      if jq.1 = j then ((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin jq.1 (draws jq.1 jq.2)) else 0
    have hβ_row : ∀ j : Fin M, ∑ idx : Fin (M * K_p), |β_draw j idx| ≤ 6 := by
      intro j
      rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
      have hterm : ∀ j' : Fin M, ∀ q : Fin K_p,
          |β_draw j (eIdx (j', q))| =
            if j' = j then |((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin j' (draws j' q))| else 0 := by
        intro j' q; dsimp only [β_draw]; rw [Equiv.symm_apply_apply]; split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        have hKp_inv_pos : (0 : ℝ) < (K_p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < K_p))
        calc ∑ q : Fin K_p, |((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q))|
            ≤ ∑ _q : Fin K_p, ((K_p : ℝ)⁻¹) * 3 := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [abs_mul, abs_mul, abs_of_pos hKp_inv_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
              have hs := finitePathSign4_abs_le_one ap hr_lo hr_hi hr_prod b_coin j (draws j q)
              nlinarith
          _ = 3 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
          _ ≤ 6 := by norm_num
      · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [hj']
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hrank_le : (pauliCommMatrix P_samp).rank / 2 ≤ d₀ := by
      have hspan : ∀ idx : Fin (M * K_p), ∃ S : Finset (Fin M),
          pauliToSympVec (P_samp idx) = ∑ i ∈ S, pauliToSympVec (Q i) := fun idx =>
        finitePathPauli4_in_symp_span ap hr_lo hr_hi hr_prod b_coin (eIdx.symm idx).1 (draws _ _)
      choose S_of hS_of using hspan
      let A_mat : Matrix (Fin (M * K_p)) (Fin M) (ZMod 2) :=
        Matrix.of fun idx i => if i ∈ S_of idx then 1 else 0
      have hcomb : ∀ idx : Fin (M * K_p),
          pauliToSympVec (P_samp idx) = ∑ i : Fin M, A_mat idx i • pauliToSympVec (Q i) := fun idx => by
        rw [hS_of idx]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (S_of idx))]
        · refine Finset.sum_congr rfl fun i hi => by simp [A_mat, hi]
        · intro i _ hi; simp [A_mat, hi]
      have hrl := (pauli_product_comm_rank_le Q P_samp A_mat hcomb).2.1
      exact Nat.div_le_div_right hrl
    exact ⟨hβ_row, hrank_le⟩
  intro ψ_ref ψ hYΔ
  let E := (MState.pure ψ).exp_val H
  let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
  obtain ⟨σ,hlink⟩ := pathResidualFlag
    (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ 0))) H ψ T p_step V_s hV_s
  rw [show L1.residual H ψ = Δ from rfl] at hlink
  have hΔ_le : Δ ≤ lamH := (grover_residual_aa_identity H hlam U_H hBE_H ψ).2.1.2.2.1
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  have hΔY : Δ * T ≤ Y * ε := (div_le_iff₀ hε).mp hYΔ
  have hhoeff := finitePath_hoeffding_simultaneous hM1 hKp1 ap hr_lo hr_hi hr_prod b_coin σ
    (ε_mc := 1 / (8 * Y)) (by positivity)
  have hmc_fail : 2 * (M : ℝ) * Real.exp (-2 * (K_p : ℝ) * (1 / (8 * Y)) ^ 2 / 36) ≤ δ / 2 := by
    have h4Md : 1 < 4 * (M : ℝ) / δ := by
      rw [one_lt_div hδ0]
      have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      linarith
    have hlog_pos : 0 < Real.log (4 * (M : ℝ) / δ) := Real.log_pos h4Md
    have hKp_ge : 2304 * L ^ 2 * Real.log (4 * (M : ℝ) / δ) ≤ (K_p : ℝ) := by
      have h1 : (Nat.ceil (2304 * L ^ 2 * (Nat.clog 2 (Nat.ceil (4 * (M : ℝ) / δ)) : ℝ)) : ℝ) ≤ (K_p : ℝ) :=
        Nat.cast_le.mpr (le_max_right 1 _)
      have hl : Real.log (4 * (M : ℝ) / δ) ≤ (Nat.clog 2 (Nat.ceil (4 * (M : ℝ) / δ)) : ℝ) := by
        let u := 4 * (M : ℝ) / δ
        let k := Nat.clog 2 (Nat.ceil u)
        have hu : u ≤ (2:ℝ)^k := (Nat.le_ceil _).trans (by
          exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil u))
        have h := Real.log_le_log (zero_lt_one.trans h4Md) hu
        rw [Real.log_pow] at h
        exact h.trans (mul_le_of_le_one_right (by positivity)
          (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
      exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans ((Nat.le_ceil _).trans h1)
    have hexp_le : -2 * (K_p : ℝ) * (1 / (8 * Y)) ^ 2 / 36 ≤ -Real.log (4 * (M : ℝ) / δ) := by
      have hcoef : 2 * (2304 * L ^ 2 * Real.log (4 * (M : ℝ) / δ)) * (1 / (8 * Y)) ^ 2 / 36 =
          2 * Real.log (4 * (M : ℝ) / δ) := by
        dsimp only [L]; field_simp [hY.ne']; ring
      have hmul : 2 * (2304 * L ^ 2 * Real.log (4 * (M : ℝ) / δ)) * (1 / (8 * Y)) ^ 2 / 36 ≤
          2 * (K_p : ℝ) * (1 / (8 * Y)) ^ 2 / 36 := by
        gcongr
      linarith
    calc 2 * (M : ℝ) * Real.exp (-2 * (K_p : ℝ) * (1 / (8 * Y)) ^ 2 / 36)
        ≤ 2 * (M : ℝ) * Real.exp (-Real.log (4 * (M : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = 2 * (M : ℝ) * (4 * (M : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 2 := by
          have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hMne, hδ0.ne']; ring
  -- Step-draw TV error bound for each `j : Fin M`: `≤ ε / 4`
  have hstep_bias : ∀ j : Fin M,
      |T * probExpect p_step (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j))))) -
        deriv ψ_ref j| ≤ ε / 4 := fun j => by
    dsimp only [deriv]
    rw [← mul_sub, abs_mul, abs_of_pos hT]
    have hf_bd : ∀ s : Fin R,
        |gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j))))| ≤ lamH := fun s => by
      have hD_norm : ‖(unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j)))).mat‖ ≤ 1 := by
        have hW_u : W_of j ∈ Matrix.unitaryGroup (QubitVec n) ℂ := pauliRotProd_unitary _ _ _ _ _
        have hU_prod : V_s s * (W_of j * pauliMat (Q j) * (W_of j)ᴴ) * (V_s s)ᴴ ∈
            Matrix.unitaryGroup (QubitVec n) ℂ := by
          have hWd : (W_of j)ᴴ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
            simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hW_u
          have hVd : (V_s s)ᴴ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
            simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp (hV_s s)
          exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hV_s s)
            (Submonoid.mul_mem _ (Submonoid.mul_mem _ hW_u (pauliMat_unitary (Q j))) hWd)) hVd
        exact l2_opNorm_unitary_le_one_core hU_prod
      exact (gradDir_abs_le_Delta_of_norm_le_one H ψ _ hD_norm).trans hΔ_le
    have hpe := probExpect_dyadicUnifStepDist_sub_unif_le R hR b_step
      (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))
      hf_bd
    calc T * |probExpect p_step _ - probExpect (finUniformDist R hR) _|
        ≤ T * (((R : ℝ) / ((2 ^ b_step : ℕ) : ℝ)) * lamH) := mul_le_mul_of_nonneg_left hpe hT.le
      _ = ((R : ℝ) / ((2 ^ b_step : ℕ) : ℝ)) * (lamH * T) := by ring
      _ ≤ ε / 4 := hprec_step
  -- Combine path MC (`≤ ε / 8`) + path bias (`≤ ε / 8`) + step TV (`≤ ε / 4`) -> `GoodPath` error `≤ ε / 2`!
  let GoodPath : (∀ j : Fin M, PathDraw j) → Prop := fun draws =>
    ∀ j : Fin M,
      |((K_p : ℝ)⁻¹) * (∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            (T * probExpect p_step (fun s =>
              gradDir H (MState.pure ψ)
                (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q))))))) -
        deriv ψ_ref j| ≤ ε / 2
  have hGoodPath_prob : 1 - δ / 2 ≤ probEvent multiDist GoodPath := by
    refine (show 1 - δ / 2 ≤ 1 - 2 * (M : ℝ) * Real.exp (-2 * (K_p : ℝ) * (1 / (8 * Y)) ^ 2 / 36) by linarith).trans
      (hhoeff.trans (probEvent_mono _ fun draws hdraws j => ?_))
    have hmul_eq : ((K_p : ℝ)⁻¹) * (∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            (T * probExpect p_step (fun s =>
              gradDir H (MState.pure ψ)
                (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q))))))) -
        T * probExpect p_step (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j))))) =
        (T * Δ) * (((K_p : ℝ)⁻¹) * (∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q)))))) -
          σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))) := by
      rw [← hlink (unitaryConjHerm (W_of j) (pauliHerm (Q j)))]
      simp_rw [← hlink (pauliHerm _)]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => by ring
    have hpath_le : |((K_p : ℝ)⁻¹) * (∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            (T * probExpect p_step (fun s =>
              gradDir H (MState.pure ψ)
                (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q))))))) -
        T * probExpect p_step (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))| ≤ ε / 4 := by
      rw [hmul_eq, abs_mul, abs_of_nonneg (mul_nonneg hT.le hΔ0)]
      have hj := (hdraws j).trans (add_le_add (le_refl (1 / (8*Y))) hprec_path)
      refine (mul_le_mul_of_nonneg_left hj (mul_nonneg hT.le hΔ0)).trans ?_
      rw [mul_add]
      have ha : T * Δ * (1 / (8 * Y)) ≤ ε / 8 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < 8*Y)]
        linarith
      have hb : T * Δ * (ε / (8 * (lamH * T))) ≤ ε / 8 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < 8*(lamH*T))]
        linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_le hT.le) hε.le]
      linarith
    have htri := abs_sub_le
      (((K_p : ℝ)⁻¹) * ∑ q : Fin K_p,
        3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
          (T * probExpect p_step (fun s =>
            gradDir H (MState.pure ψ)
              (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q)))))))
      (T * probExpect p_step (fun s =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j))))))
      (deriv ψ_ref j)
    linarith [hstep_bias j]
  refine hGoodPath_prob.trans (probEvent_mono _ fun draws hg j => ?_)
  let P_samp : Fin (M * K_p) → PauliString n := fun idx =>
    let jq := eIdx.symm idx
    finitePathPauli4 ap hr_lo hr_hi b_coin jq.1 (draws jq.1 jq.2)
  let β_draw : Fin M → Fin (M * K_p) → ℝ := fun j idx =>
    let jq := eIdx.symm idx
    if jq.1 = j then ((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin jq.1 (draws jq.1 jq.2)) else 0
  have hsum_j : ∑ idx : Fin (M * K_p), β_draw j idx * (T * probExpect p_step (fun s =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (pauliHerm (P_samp idx))))) =
      ((K_p : ℝ)⁻¹) * ∑ q : Fin K_p,
        3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
          (T * probExpect p_step (fun s =>
            gradDir H (MState.pure ψ)
              (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q)))))) := by
    rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
    have hterm : ∀ j' : Fin M, ∀ q : Fin K_p,
        β_draw j (eIdx (j', q)) * (T * probExpect p_step (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (pauliHerm (P_samp (eIdx (j', q))))))) =
          if j' = j then ((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin j' (draws j' q)) *
            (T * probExpect p_step (fun s =>
              gradDir H (MState.pure ψ)
                (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j' (draws j' q))))))
          else 0 := by
      intro j' q; dsimp only [β_draw, P_samp]; rw [Equiv.symm_apply_apply]; split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [hj']
    · intro h; exact (h (Finset.mem_univ j)).elim
  change |(∑ idx : Fin (M * K_p), β_draw j idx * (T * probExpect p_step (fun s =>
    gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (pauliHerm (P_samp idx)))))) - deriv ψ_ref j| ≤ ε / 2
  rw [hsum_j]
  exact hg j

end
end WUP.ADAPTGradients