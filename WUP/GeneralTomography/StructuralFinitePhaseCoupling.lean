import WUP.GeneralTomography.StructuralFiniteIndexed

/-! Spectral coupling for any principal-phase readout with a pointwise rounding bound.
The ideal conditional measurement law is derived in the product eigenbasis,
then transferred to the compiled sampler by total variation. -/

noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open BigOperators Matrix Finset WUP.Foundations WUP.BlockEncoding
open scoped ComplexOrder Kronecker RealInnerProductSpace
set_option synthInstance.maxSize 512
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

-- The next two diagonalization facts are private in WUP.BlockEncoding.
-- We retain their proofs here to access the conditional Fejér law before rounding.
/-- Diagonalized POVM matrix of `idealPhaseUnitary O m c D` in the product eigenbasis `U_K`. -/
private lemma idealPhaseUnitary_povm_diag {K m c D : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (O : HermitianMat d ℂ) (hm : 0 < m) (hc : 0 < c) (hD : c * m ≤ D) [NeZero D] (y : Fin D) :
    have hD_pos : 0 < D := lt_of_lt_of_le (Nat.mul_pos hc hm) hD
    samplerPOVMMat (idealPhaseUnitary (K := K) O m c D hD_pos) y =
      copyEigenUnitary K O *
        Matrix.diagonal (fun e : Fin K → d =>
          ((fejerPhaseDist m c D hm hc hD (copyAvgEig K O e) y : ℝ) : ℂ)) *
        (copyEigenUnitary K O)ᴴ := by
  intro hD_pos
  set Z : ℝ := ∑ j ∈ Finset.range D, (fejerConvCoeff m c j) ^ 2
  have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) (fejerConvCoeff_sq_sum_ge hm hc hD)
  have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hlt : c * (m - 1) < D := by
    have : m - 1 < m := by omega
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left this hc) hD
  let U_K := copyEigenUnitary K O
  have hU_K'U : U_Kᴴ * U_K = 1 := (Matrix.mem_unitaryGroup_iff').mp (copyEigenUnitary_unitary K O)
  let V_id := idealPhaseUnitary (K := K) O m c D hD_pos
  let eD : Fin D ≃ Fin ((D - 1) + 1) := finCongr (Nat.sub_add_cancel hD_pos).symm
  let v : Fin ((D - 1) + 1) → ℝ := fun k => fejerConvCoeff m c (eD.symm k).val / Real.sqrt Z
  have hv_norm : ∑ k : Fin ((D - 1) + 1), (v k) ^ 2 = 1 := by
    rw [Equiv.sum_comp eD.symm (fun j : Fin D => (fejerConvCoeff m c j.val / Real.sqrt Z) ^ 2)]
    simp_rw [div_pow, Real.sq_sqrt hZ_pos.le]
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => (fejerConvCoeff m c j) ^ 2) D]
    exact div_self hZ_pos.ne'
  set α : (Fin K → d) → ℂ := fun e =>
    (((Real.sqrt ((D : ℝ) * Z))⁻¹ : ℝ) : ℂ) *
      (fejerF m (Complex.exp (Complex.I *
        ((copyAvgEig K O e - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))) ^ c
  have hK_sum : ∀ x₁ x₂ : Fin K → d,
      samplerKraus V_id () y x₁ x₂ =
        ∑ j : Fin D, (qftMat D)ᴴ y j *
          unitaryEvol (copyAvgHerm K O) (-(j.val : ℝ)) x₁ x₂ *
          ((fejerConvCoeff m c j.val / Real.sqrt Z : ℝ) : ℂ) := by
    intro x₁ x₂
    change V_id (((), y), x₁) (((), 0), x₂) = _
    unfold V_id idealPhaseUnitary
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ()]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single x₁]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single ()]
        · rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single x₂]
            · simp only [↓reduceIte]
              have hcol := householderPrep_col0 v hv_norm (eD j)
              have he0 : (finCongr (Nat.sub_add_cancel hD_pos).symm) 0 = 0 := Fin.ext rfl
              change (qftMat D)ᴴ y j *
                (unitaryEvol (copyAvgHerm K O) (-(j.val : ℝ)) x₁ x₂ *
                  householderPrep v (eD j) (eD 0)) = _
              rw [show eD 0 = 0 from he0, hcol]
              simp [v, mul_assoc]
            · intro z _ hz; simp [hz]
            · simp
          · intro j' _ hj'; refine Finset.sum_eq_zero fun z _ => ?_; simp [Ne.symm hj']
          · simp
        · intro u _ hu; cases u; exact (hu rfl).elim
        · simp
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · intro u _ hu; cases u; exact (hu rfl).elim
    · simp
  have hKraus : samplerKraus V_id () y = U_K * Matrix.diagonal α * U_Kᴴ := by
    ext x₁ x₂
    rw [hK_sum x₁ x₂]
    simp_rw [unitaryEvol_copyAvg_spectral K O]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, qftMat, Matrix.of_apply, α]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← fejerConvCoeff_genFun hm c D hlt, ← Fin.sum_univ_eq_sum_range _ D, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑j.val * ↑y.val / ↑D) =
        -2 * ↑Real.pi * Complex.I * ↑j.val * ↑y.val / ↑D := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hconj, Real.sqrt_mul hD_posR.le]
    have hexp_eq :
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j.val * ↑y.val / ↑D) *
          Complex.exp (-Complex.I * ↑(-(j.val : ℝ)) * ↑(copyAvgEig K O e)) =
        Complex.exp (Complex.I * ↑(copyAvgEig K O e - 2 * Real.pi * ↑y.val / ↑D)) ^ j.val := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hsc : (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) * ((fejerConvCoeff m c j.val / Real.sqrt Z : ℝ) : ℂ) =
        ((((Real.sqrt (D : ℝ) * Real.sqrt Z)⁻¹ : ℝ) : ℂ)) * (fejerConvCoeff m c j.val : ℂ) := by
      push_cast; ring
    dsimp only [U_K]
    calc _ = (copyEigenUnitary K O x₁ e * (starRingEnd ℂ) (copyEigenUnitary K O x₂ e)) *
          ((((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) * ((fejerConvCoeff m c j.val / Real.sqrt Z : ℝ) : ℂ)) *
          (Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j.val * ↑y.val / ↑D) *
            Complex.exp (-Complex.I * ↑(-(j.val : ℝ)) * ↑(copyAvgEig K O e))) := by ring
      _ = (copyEigenUnitary K O x₁ e * (starRingEnd ℂ) (copyEigenUnitary K O x₂ e)) *
          (((((Real.sqrt (D : ℝ) * Real.sqrt Z)⁻¹ : ℝ) : ℂ)) * (fejerConvCoeff m c j.val : ℂ)) *
          Complex.exp (Complex.I * ↑(copyAvgEig K O e - 2 * Real.pi * ↑y.val / ↑D)) ^ j.val := by
          rw [hsc, hexp_eq]
      _ = _ := by ring
  set M_diag : Matrix (Fin K → d) (Fin K → d) ℂ := Matrix.diagonal α
  change ∑ w : Unit, (samplerKraus V_id w y)ᴴ * samplerKraus V_id w y = _
  rw [Finset.univ_unique, Finset.sum_singleton, hKraus]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc U_K * (M_diagᴴ * U_Kᴴ) * (U_K * M_diag * U_Kᴴ)
      = U_K * (M_diagᴴ * (U_Kᴴ * U_K) * M_diag) * U_Kᴴ := by simp only [Matrix.mul_assoc]
    _ = U_K * (M_diagᴴ * M_diag) * U_Kᴴ := by rw [hU_K'U, Matrix.mul_one]
    _ = _ := by
        congr 2
        dsimp only [M_diag]
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        congr 1; funext e
        simp only [α, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hDZ_pos : 0 < (D : ℝ) * Z := mul_pos hD_posR hZ_pos
        have hsq1 : (((Real.sqrt ((D : ℝ) * Z))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt ((D : ℝ) * Z))⁻¹ : ℝ) : ℂ) = (((D : ℝ) * Z : ℝ) : ℂ)⁻¹ := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hDZ_pos.le, Complex.ofReal_inv]
        set w := fejerF m (Complex.exp (Complex.I * ((copyAvgEig K O e - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))
        have hsq2 : (starRingEnd ℂ) (w ^ c) * w ^ c = ((‖w‖ ^ (2 * c) : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul,
            mul_comm c 2]
        have hrhs : ((fejerPhaseDist m c D hm hc hD (copyAvgEig K O e) y : ℝ) : ℂ) =
            ((‖w‖ ^ (2 * c) : ℝ) : ℂ) * (((D : ℝ) * Z : ℝ) : ℂ)⁻¹ := by
          change (((‖w‖ ^ (2 * c) / ((D : ℝ) * Z) : ℝ) : ℂ)) = _
          rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
        rw [hrhs]
        calc _ = ((starRingEnd ℂ) (w ^ c) * w ^ c) *
              ((((Real.sqrt ((D : ℝ) * Z))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((D : ℝ) * Z))⁻¹ : ℝ) : ℂ)) := by ring
          _ = ((‖w‖ ^ (2 * c) : ℝ) : ℂ) * (((D : ℝ) * Z : ℝ) : ℂ)⁻¹ := by rw [hsq1, hsq2]

/-- Diagonal of `(ρ ⊗ᴹ^ K)` in the product eigenbasis `copyEigenUnitary K O` equals the i.i.d. spectral law. -/
private lemma copyEigenUnitary_diag_npow {K : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (O : HermitianMat d ℂ) (ρ : MState d) (e : Fin K → d) :
    RCLike.re (((copyEigenUnitary K O)ᴴ * (ρ ⊗ᴹ^ K).m * copyEigenUnitary K O) e e) =
      (probProdPi (fun _ : Fin K => spectralLaw O ρ) e : ℝ) := by
  let U : Matrix d d ℂ := (O.H.eigenvectorUnitary : Matrix d d ℂ)
  have hρ_prod : ∀ x y : Fin K → d, (ρ ⊗ᴹ^ K).m x y = ∏ t : Fin K, ρ.m (x t) (y t) :=
    fun _ _ => rfl
  have hentry : ((copyEigenUnitary K O)ᴴ * (ρ ⊗ᴹ^ K).m * copyEigenUnitary K O) e e =
      ∏ t : Fin K, (Uᴴ * ρ.m * U) (e t) (e t) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, copyEigenUnitary,
      Matrix.of_apply, star_prod, hρ_prod]
    have hstep1 :
        ∑ x : Fin K → d, (∑ y : Fin K → d, (∏ t, star (U (y t) (e t))) * (∏ t, ρ.m (y t) (x t))) *
          (∏ t, U (x t) (e t)) =
        ∑ x : Fin K → d, ∑ y : Fin K → d,
          ∏ t : Fin K, star (U (y t) (e t)) * ρ.m (y t) (x t) * U (x t) (e t) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hstep1]
    have hprod_sum :
        ∏ t : Fin K, ∑ a : d, (∑ b : d, star (U b (e t)) * ρ.m b a) * U a (e t) =
        ∑ x : Fin K → d, ∑ y : Fin K → d,
          ∏ t : Fin K, star (U (y t) (e t)) * ρ.m (y t) (x t) * U (x t) (e t) := by
      have h1 : ∀ t : Fin K,
          ∑ a : d, (∑ b : d, star (U b (e t)) * ρ.m b a) * U a (e t) =
          ∑ p : d × d, star (U p.2 (e t)) * ρ.m p.2 p.1 * U p.1 (e t) := by
        intro t; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
      simp_rw [h1]
      rw [Fintype.prod_sum (fun (t : Fin K) (p : d × d) =>
        star (U p.2 (e t)) * ρ.m p.2 p.1 * U p.1 (e t))]
      let ePair : (Fin K → d) × (Fin K → d) ≃ (Fin K → d × d) :=
        { toFun := fun p t => (p.1 t, p.2 t)
          invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      symm
      trans ∑ p : (Fin K → d) × (Fin K → d),
          ∏ t : Fin K, star (U (p.2 t) (e t)) * ρ.m (p.2 t) (p.1 t) * U (p.1 t) (e t)
      · exact (Fintype.sum_prod_type (f := fun p : (Fin K → d) × (Fin K → d) =>
          ∏ t : Fin K, star (U (p.2 t) (e t)) * ρ.m (p.2 t) (p.1 t) * U (p.1 t) (e t))).symm
      · exact Equiv.sum_comp ePair (fun f => ∏ t : Fin K,
          star (U (f t).2 (e t)) * ρ.m (f t).2 (f t).1 * U (f t).1 (e t))
    exact hprod_sum.symm
  have hreal_site : ∀ t : Fin K,
      (Uᴴ * ρ.m * U) (e t) (e t) = (RCLike.re ((Uᴴ * ρ.m * U) (e t) (e t)) : ℂ) := by
    intro t
    have hH : (Uᴴ * ρ.m * U).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, show ρ.mᴴ = ρ.m from ρ.M.H, Matrix.mul_assoc]
    have hdiag_real : star ((Uᴴ * ρ.m * U) (e t) (e t)) = (Uᴴ * ρ.m * U) (e t) (e t) :=
      congrFun₂ hH (e t) (e t)
    exact (Complex.conj_eq_iff_re.mp hdiag_real).symm
  rw [hentry]
  have hprod_real : ∏ t : Fin K, (Uᴴ * ρ.m * U) (e t) (e t) =
      ((∏ t : Fin K, RCLike.re ((Uᴴ * ρ.m * U) (e t) (e t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun t _ => hreal_site t
  rw [hprod_real, RCLike.re_eq_complex_re, Complex.ofReal_re]
  rfl


/-- Error in the principal phase can be added to the circular concentration
radius because the eigenvalue lies in the unit interval around zero. -/
private lemma finite_phase_readout_close {K : ℝ} (hK : 1 ≤ K) {lam θ z : ℝ}
    (hlam : |lam| ≤ 1) (hz : |z - wrapAngle θ| ≤ 1 / (4 * Real.sqrt K))
    (hgood : |wrapAngle (lam - θ)| < 1 / (4 * Real.sqrt K)) :
    |z - lam| ≤ 1 / (2 * Real.sqrt K) := by
  have hs : 1 ≤ Real.sqrt K := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hK
  have hsmall : |wrapAngle (lam - θ)| < 1 / 4 :=
    hgood.trans_le (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  calc |z - lam| ≤ |z - wrapAngle θ| + |wrapAngle θ - lam| := abs_sub_le _ _ _
    _ ≤ 1 / (4 * Real.sqrt K) + 1 / (4 * Real.sqrt K) :=
      add_le_add hz ((wrapAngle_sub_eq_of_small hlam hsmall).le.trans hgood.le)
    _ = 1 / (2 * Real.sqrt K) := by ring

/-- Coupling of the ideal Fejér kernel and of any nearby compiled law for
the supplied phase function. -/
private theorem finite_projective_phase_ideal_z {K xExp m D s : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hK : 1 ≤ K) (hxExp : 1 ≤ xExp)
    (hm : 64 * Real.sqrt (K : ℝ) ≤ (m : ℝ))
    (hD : (1 + xExp) * m ≤ D)
    (hs : 4 * Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ s)
    (z : Fin D → ℝ)
    (hz : ∀ y, |z y - wrapAngle (2 * Real.pi * (y.val : ℝ) / (D : ℝ))| ≤
      1 / (4 * Real.sqrt (K : ℝ)))
    (O : HermitianMat d ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ‖O.mat‖ ≤ 1)
    (ρ : MState d) :
    let X : ℕ := 2 ^ xExp
    let c : ℕ := 1 + xExp
    have hm_pos : 0 < m := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have h1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hK1
      have h0 : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast h0
    have hc_pos : 0 < c := by omega
    have hD_pos : 0 < D := lt_of_lt_of_le (Nat.mul_pos hc_pos hm_pos) hD
    have : NeZero D := ⟨hD_pos.ne'⟩
    let V_id := idealPhaseUnitary (K := K) O m c D hD_pos
    have hV_id : V_id ∈ Matrix.unitaryGroup ((Unit × Fin D) × (Fin K → d)) ℂ :=
      idealPhaseUnitary_unitary O hm_pos hc_pos hD
    let μ_spec : ProbDistribution (Fin K → d) := probProdPi (fun _ : Fin K => spectralLaw O ρ)
    let p_ideal : ProbDistribution (Fin D) := (samplerPOVM V_id hV_id).measure (ρ ⊗ᴹ^ K)
    (∃ π : ProbDistribution (Fin D × (Fin K → d)),
      probMap Prod.fst π = p_ideal ∧
      probMap Prod.snd π = μ_spec ∧
      probEvent π (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |z p.1 - copyAvgEig K O p.2|) ≤
        1 / (2 * (X : ℝ))) ∧
    (∀ (p_comp : ProbDistribution (Fin D)),
      tvDist p_comp p_ideal ≤ 1 / (2 * (X : ℝ)) →
      ∃ ν : ProbDistribution (Fin D × (Fin K → d)),
        probMap Prod.fst ν = p_comp ∧
        probMap Prod.snd ν = μ_spec ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |z p.1 - copyAvgEig K O p.2|) ≤
          1 / (X : ℝ)) := by
  intro X c hm_pos hc_pos hD_pos _ V_id hV_id μ_spec p_ideal
  let K_ker : (Fin K → d) → ProbDistribution (Fin D) :=
    fun e => fejerPhaseDist m c D hm_pos hc_pos hD (copyAvgEig K O e)
  let eSwap : (Fin K → d) × Fin D ≃ Fin D × (Fin K → d) := Equiv.prodComm _ _
  let π : ProbDistribution (Fin D × (Fin K → d)) := ProbDistribution.congr eSwap (probBind μ_spec K_ker)
  have hπ_snd : probMap Prod.snd π = μ_spec := by
    ext e
    rw [probMap_apply]
    have hfib : ∑ p ∈ Finset.univ.filter (fun p : Fin D × (Fin K → d) => p.2 = e), (π p : ℝ) =
        ∑ y : Fin D, (π (y, e) : ℝ) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨y₁, e₁⟩ h₁ ⟨y₂, e₂⟩ h₂ hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext hy (h₁.trans h₂.symm)
      · intro y _; exact ⟨(y, e), by simp, rfl⟩
      · intro ⟨y, e'⟩ h₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁; subst h₁; rfl
    rw [hfib]
    have hval : ∀ y : Fin D, (π (y, e) : ℝ) = (μ_spec e : ℝ) * (K_ker e y : ℝ) := fun y => rfl
    simp_rw [hval, ← Finset.mul_sum, (K_ker e).normalized, mul_one]
  have hπ_fst : probMap Prod.fst π = p_ideal := by
    let U_K := copyEigenUnitary K O
    ext y
    rw [probMap_apply]
    have hfib : ∑ p ∈ Finset.univ.filter (fun p : Fin D × (Fin K → d) => p.1 = y), (π p : ℝ) =
        ∑ e : Fin K → d, (μ_spec e : ℝ) * (K_ker e y : ℝ) := by
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨y₁, e₁⟩ h₁ ⟨y₂, e₂⟩ h₂ he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext (h₁.trans h₂.symm) he
      · intro e _; exact ⟨(y, e), by simp, rfl⟩
      · intro ⟨y', e⟩ h₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁; subst h₁; rfl
    rw [hfib]
    change _ = RCLike.re (((samplerPOVM V_id hV_id).mats y).mat * (ρ ⊗ᴹ^ K).m).trace
    have htr : (((samplerPOVM V_id hV_id).mats y).mat * (ρ ⊗ᴹ^ K).m).trace =
        ∑ e : Fin K → d, ((K_ker e y : ℝ) : ℂ) * (U_Kᴴ * (ρ ⊗ᴹ^ K).m * U_K) e e := by
      change (samplerPOVMMat V_id y * (ρ ⊗ᴹ^ K).m).trace = _
      rw [idealPhaseUnitary_povm_diag O hm_pos hc_pos hD y]
      have hcyc : (U_K * Matrix.diagonal (fun e => ((K_ker e y : ℝ) : ℂ)) * U_Kᴴ * (ρ ⊗ᴹ^ K).m).trace =
          (Matrix.diagonal (fun e => ((K_ker e y : ℝ) : ℂ)) * (U_Kᴴ * (ρ ⊗ᴹ^ K).m * U_K)).trace := by
        have h1 : U_K * Matrix.diagonal (fun e => ((K_ker e y : ℝ) : ℂ)) * U_Kᴴ * (ρ ⊗ᴹ^ K).m =
            U_K * (Matrix.diagonal (fun e => ((K_ker e y : ℝ) : ℂ)) * (U_Kᴴ * (ρ ⊗ᴹ^ K).m)) := by
          simp only [Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    rw [htr, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [U_K]
    rw [← copyEigenUnitary_diag_npow O ρ e]
    simp [mul_comm]
  have hπ_tail :
      probEvent π (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |z p.1 - copyAvgEig K O p.2|) ≤
        1 / (2 * (X : ℝ)) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hswap_exp : probEvent π (fun p =>
        1 / (2 * Real.sqrt (K : ℝ)) < |z p.1 - copyAvgEig K O p.2|) =
      probExpect μ_spec (fun e =>
        probEvent (K_ker e) (fun y => 1 / (2 * Real.sqrt (K : ℝ)) < |z y - copyAvgEig K O e|)) := by
      rw [probEvent_eq_expect]
      simp only [probExpect, probEvent_eq_expect]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by
        change ((μ_spec e : ℝ) * (K_ker e y : ℝ)) * _ = _; ring
    rw [hswap_exp]
    calc probExpect μ_spec (fun e =>
            probEvent (K_ker e) (fun y => 1 / (2 * Real.sqrt (K : ℝ)) < |z y - copyAvgEig K O e|))
        ≤ probExpect μ_spec (fun _ => 1 / (2 * (X : ℝ))) := by
          refine probExpect_mono μ_spec fun e => ?_
          have heig_le : |copyAvgEig K O e| ≤ 1 := by
            unfold copyAvgEig
            have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
            rw [abs_mul, abs_of_pos (inv_pos.mpr hKpos), inv_mul_le_iff₀ hKpos, mul_one]
            calc |∑ t : Fin K, O.H.eigenvalues (e t)|
                ≤ ∑ t : Fin K, |O.H.eigenvalues (e t)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _t : Fin K, (1 : ℝ) :=
                  Finset.sum_le_sum fun t _ => abs_le.mpr (eigenvalues_abs_le_one_of_opNorm_le_one O hO (e t))
              _ = (K : ℝ) := by simp
          have htail := convolution_window_phase_tail hK1 hxExp hm hD hs (copyAvgEig K O e)
          refine (probEvent_mono (K_ker e) fun y hy => ?_).trans (htail.1.trans htail.2.1)
          exact le_of_not_gt fun hgood =>
            (not_le_of_gt hy) (finite_phase_readout_close hK1 heig_le (hz y) hgood)
      _ = 1 / (2 * (X : ℝ)) := probExpect_const _ _
  refine ⟨⟨π, hπ_fst, hπ_snd, hπ_tail⟩, ?_⟩
  intro p_comp htv
  obtain ⟨ν, hν1, hν2, hν_ev⟩ := coupling_glue_tv p_comp p_ideal μ_spec π hπ_fst hπ_snd
  refine ⟨ν, hν1, hν2, ?_⟩
  have hle := hν_ev (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |z p.1 - copyAvgEig K O p.2|)
  have hsum : 1 / (2 * (X : ℝ)) + 1 / (2 * (X : ℝ)) = 1 / (X : ℝ) := by ring
  linarith


open scoped Matrix.Norms.L2Operator

/-- H.1 for the same compiled indexed sampler with an arbitrary finite readout
whose pointwise principal-angle error is at most a quarter of the sampling scale. -/
theorem lem_finite_indexed_projective_phase_z {M a n S : ℕ}
    (kExp xExp : ℕ) (hxExp : 1 ≤ xExp)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let s_dyad : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K : ℝ)⌉₊
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := finiteIndexedSampler (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      p_g q_M hqM m_win c_win r_g C
    let w_at := fun i : Fin M => finiteAddressWrapper (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      p_g q_M hqM m_win c_win r_g C i
    let V_real := fun i : Fin M =>
      reindexMat (h1IdxSplitEquiv q_M J q_b m_tay q_D a n) (evalCliffordTWord (w_at i))
    let V_id := fun i : Fin M =>
      idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    ∀ (z : Fin (2 ^ q_D) → ℝ),
      (∀ y, |z y - wrapAngle (2 * Real.pi * (y.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ))| ≤
        1 / (4 * Real.sqrt (K : ℝ))) →
    ∀ (i : Fin M) (ρ : MState (QubitVec n)),
      ∃ ν : ProbDistribution (Fin (2 ^ q_D) × (Fin K → QubitVec n)),
        probMap Prod.fst ν =
          (samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd ν = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) <
            |z p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D s_dyad r_g m_tay p_g w_idx w_at V_real V_id
  intro z hz i ρ
  have h := lem_finite_indexed_projective_phase kExp xExp hxExp C O hO_norm hO_zb
  have hK_eq : K = 2 ^ kExp := h.1
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hD_win : c_win * m_win ≤ D := Nat.le_pow_clog (by norm_num) _
  have hm_ge : 64 * Real.sqrt (K : ℝ) ≤ (m_win : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  have hs_ge : 4 * Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ s_dyad :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  exact (finite_projective_phase_ideal_z hK_ge1 hxExp hm_ge hD_win hs_ge z hz (O i) (hO_norm i) ρ).2
    ((samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K))
    (h.2.2.2.2.2 i ρ).1

end WUP.GeneralTomography.SynthesisWork
