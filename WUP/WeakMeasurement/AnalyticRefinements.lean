import WUP.WeakMeasurement.RetainedBatch

/-!
# Analytic Extensions & Optional Refinements (`WUP.WeakMeasurement.AnalyticRefinements`)

Cleanly separated from the base statistical theorems (`WUP.WeakMeasurement.RetainedBatch`,
`WUP.FeedbackInfo`), this module resolves Repair Item 23 across Appendices A.2, A.4, A.5, B,
and optional linear-field truncation:

1. **Section 1 (23A — Attainment of `minVariance`):**
   `minVariance_attained`: finite-dimensional compactness of the density-matrix simplex and
   continuity of `totalVar` yield attainment of both `min_τ V_τ = minVariance tests` and
   `min_c λ_min(Q(c)) = minVariance tests`.
2. **Section 2 (23B — Measure-Theoretic `lem_start_pulse_measure` + Split-Atom Check):**
   `lem_start_pulse_measure`: proves Lemma A.4 for an arbitrary probability measure `μ` with
   law symmetry `μ.map G = μ.map (-G)` and `Integrable (‖G‖^2) μ`, removing any finite
   weight-preserving permutation restriction.
   `item23_split_atom_regression`: concrete 3-atom distribution `(1/2, 1/4, 1/4)` on `(Z, -Z, -Z)`
   proving NO weight-preserving sign-flipping permutation exists while `lem_start_pulse_measure`
   applies directly.
3. **Section 3 (23C — Piecewise `lem_occupation_piecewise` + Nonincreasing/Power-Law Stopping):**
   `lem_occupation_piecewise`: Lemma A.5 for arbitrary `K` consecutive tridiagonal Hamiltonians
   `H : Fin K → HermitianMat d ℂ` with durations `τ : Fin K → ℝ` (`0 ≤ τ k`).
   `item23_two_hamiltonian_regression`: concrete `K = 2` non-commuting `{X, Y}` check.
   `lem_conservation_general_density` and `lem_conservation_power_law`: Lemma A.2 field
   conservation for general continuous nonincreasing stopping densities `w` on `[0, 1]` and
   for power-law densities `w_λ(t) = λ t^{λ - 1}` (`0 < λ ≤ 1`).
4. **Section 4 (23D — Optional Linear Field `S̃_* = √(I - D)` Catalan Truncation & Duhamel Budget):**
   `sqrtTailCoeff`, `sqrtPoly`, `sqrtPolyHerm`, `optional_linear_field_truncation`,
   `optional_linear_field_duhamel_budget`, and `item23_optional_field_precision_check`:
   exact finite Catalan polynomial identity proving `‖P_k(D) - √(I - D)‖ ≤ 4^{-(k+1)}` on
   `0 ≤ D ≤ (1/4) • 1`, `T`-pulse Duhamel vector-error budget `≤ 4 T b_* √(r N) 4^{-(k+1)}`,
   and explicit `k = O(log X)` precision check achieving `≤ 1 / (16 (M + 1) X)`.
-/

noncomputable section

namespace WUP.WeakMeasurement

open BigOperators Matrix MeasureTheory Set WUP.Foundations
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-! ## Section 1 (Item 23A): Compactness Attainment of `minVariance` -/

section MinVarianceAttainment

private lemma posSemidef_trace_one_entry_norm_le_one {d : Type} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hpsd : M.PosSemidef) (htr : M.trace = 1) (i j : d) :
    ‖M i j‖ ≤ 1 := by
  have hdiag : ∀ k : d, 0 ≤ (M k k).re ∧ (M k k).im = 0 := fun k => by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Pi.single k (1 : ℂ))
    have heval : star (Pi.single k (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single k (1 : ℂ)) = M k k := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [heval] at hq
    exact ⟨(Complex.nonneg_iff.mp hq).1, (Complex.nonneg_iff.mp hq).2.symm⟩
  have hdiag_le : ∀ k : d, (M k k).re ≤ 1 := fun k => by
    have hsum : ∑ a : d, (M a a).re = 1 := by
      have h1 := congrArg Complex.re htr
      simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using h1
    have hle : (M k k).re ≤ ∑ a : d, (M a a).re :=
      Finset.single_le_sum (fun a _ => (hdiag a).1) (Finset.mem_univ k)
    linarith
  by_cases hij : M i j = 0
  · simp [hij]
  · by_cases heq : i = j
    · subst heq
      have hnorm : ‖M i i‖ = (M i i).re := by
        rw [Complex.norm_def, Complex.normSq_apply, (hdiag i).2, mul_zero, add_zero, ← sq,
          Real.sqrt_sq (hdiag i).1]
      rw [hnorm]; exact hdiag_le i
    · let α : ℂ := -((M i j) / (‖M i j‖ : ℂ))
      have hα_norm : ‖α‖ = 1 := by
        have hpos : (0 : ℝ) < ‖M i j‖ := norm_pos_iff.mpr hij
        simp [α, div_self hpos.ne']
      have hα_mul : star α * α = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm]; simp
      have hα_M : M i j * star α = -(‖M i j‖ : ℂ) := by
        have hpos : (0 : ℝ) < ‖M i j‖ := norm_pos_iff.mpr hij
        have hne : (‖M i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        dsimp only [α]
        rw [star_neg, Complex.star_def, map_div₀, Complex.conj_ofReal, mul_neg, mul_div_assoc',
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hne]
      let v : d → ℂ := Pi.single i (1 : ℂ) + Pi.single j (star α)
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
      have hMji : M j i = star (M i j) := by
        have := congrFun₂ hpsd.1.eq j i
        simpa [Matrix.conjTranspose_apply] using this.symm
      have heval : star v ⬝ᵥ (M *ᵥ v) = M i i + M j j + (M i j * star α + star (M i j * star α)) := by
        have hmv : ∀ k : d, (M *ᵥ v) k = M k i + M k j * star α := fun k => by
          simp only [Matrix.mulVec, dotProduct, v, Pi.add_apply, Pi.single_apply, mul_add]
          rw [Finset.sum_add_distrib]
          have h1 : ∑ x : d, M k x * (if x = i then (1 : ℂ) else 0) = M k i := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have h2 : ∑ x : d, M k x * (if x = j then star α else 0) = M k j * star α := by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [h1, h2]
        simp only [dotProduct, Pi.star_apply, hmv, v, Pi.add_apply, Pi.single_apply, star_add, add_mul]
        rw [Finset.sum_add_distrib]
        have hs1 : ∑ k : d, star (if k = i then (1 : ℂ) else 0) * (M k i + M k j * star α) =
            M i i + M i j * star α := by
          simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hs2 : ∑ k : d, star (if k = j then star α else 0) * (M k i + M k j * star α) =
            α * (M j i + M j j * star α) := by
          simp only [apply_ite star, star_star, star_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hs1, hs2, mul_add, hMji]
        have h1 : α * (M j j * star α) = M j j := by
          calc α * (M j j * star α) = M j j * (star α * α) := by ring
            _ = M j j * 1 := by rw [hα_mul]
            _ = M j j := mul_one _
        have h2 : α * star (M i j) = star (M i j * star α) := by
          rw [star_mul, star_star, mul_comm]
        rw [h1, h2]; ring
      rw [heval, hα_M] at hq
      have hre := (Complex.nonneg_iff.mp hq).1
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, star_neg, Complex.star_def,
        Complex.conj_ofReal] at hre
      linarith [hdiag_le i, hdiag_le j]

/-- **Item 23A (Attainment of `minVariance`):**
    By finite-dimensional compactness of the density-matrix simplex and continuity of `totalVar`,
    there exist BOTH a minimizing quantum state `ρ₀ : MState d` attaining
    `totalVar tests ρ₀ = minVariance tests` AND a minimizing target vector `c₀ : ι → ℝ` attaining
    `lambdaMin (lossOp tests c₀) = minVariance tests`. -/
theorem minVariance_attained {d ι : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype ι]
    (tests : ι → QuantumTest d) :
    (∃ ρ₀ : MState d, totalVar tests ρ₀ = minVariance tests) ∧
    (∃ c₀ : ι → ℝ, lambdaMin (lossOp tests c₀) = minVariance tests) := by
  let S : Set (Matrix d d ℂ) := {M | M.PosSemidef ∧ M.trace = 1}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {M : Matrix d d ℂ | M.IsHermitian} := by
      have heq : {M : Matrix d d ℂ | M.IsHermitian} =
          ⋂ i : d, ⋂ j : d, {M : Matrix d d ℂ | star (M j i) = M i j} := by
        ext M
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h i j
          have := congrFun₂ h.eq i j
          simpa [Matrix.conjTranspose_apply] using this
        · intro h
          show Mᴴ = M
          ext i j
          simpa [Matrix.conjTranspose_apply] using h i j
      rw [heq]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      exact isClosed_eq (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
        ((continuous_apply j).comp (continuous_apply i))
    have h2 : IsClosed {M : Matrix d d ℂ | ∀ v : d → ℂ, 0 ≤ star v ⬝ᵥ (M *ᵥ v)} := by
      have heq : {M : Matrix d d ℂ | ∀ v : d → ℂ, 0 ≤ star v ⬝ᵥ (M *ᵥ v)} =
          ⋂ v : d → ℂ,
            ({M : Matrix d d ℂ | 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re} ∩
             {M : Matrix d d ℂ | (star v ⬝ᵥ (M *ᵥ v)).im = 0}) := by
        ext M; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Complex.nonneg_iff]
        exact forall_congr' fun v => by constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩
      rw [heq]
      refine isClosed_iInter fun v => ?_
      have hcont : Continuous (fun M : Matrix d d ℂ => star v ⬝ᵥ (M *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finsetSum _ fun i _ => continuous_const.mul
          (continuous_finsetSum _ fun j _ =>
            (show Continuous (fun M : Matrix d d ℂ => M i j) from
              (continuous_apply j).comp (continuous_apply i)).mul continuous_const)
      exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
        (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)
    have h3 : IsClosed {M : Matrix d d ℂ | M.trace = 1} := by
      have hcont : Continuous (fun M : Matrix d d ℂ => M.trace) := by
        simp only [Matrix.trace, Matrix.diag_apply]
        exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
      exact isClosed_eq hcont continuous_const
    have hS_eq : S = ({M | M.IsHermitian} ∩ {M | ∀ v : d → ℂ, 0 ≤ star v ⬝ᵥ (M *ᵥ v)}) ∩
        {M | M.trace = 1} := by
      ext M
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    rw [hS_eq]
    exact (h1.inter h2).inter h3
  let B : Set (Matrix d d ℂ) :=
    Set.univ.pi fun _ : d => Set.univ.pi fun _ : d => Metric.closedBall (0 : ℂ) 1
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hS_sub : S ⊆ B := by
    intro M hM i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact posSemidef_trace_one_entry_norm_le_one hM.1 hM.2 i j
  have hS_compact : IsCompact S := hB_compact.of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := by
    refine ⟨(MState.uniform : MState d).m, (HermitianMat.zero_le_iff.mp MState.uniform.nonneg), ?_⟩
    have hre : (MState.uniform : MState d).m.trace.re = 1 := MState.uniform.tr
    have him : (MState.uniform : MState d).m.trace.im = 0 := by
      have h := congrArg Complex.im (Matrix.trace_conjTranspose (MState.uniform : MState d).m)
      have hH : (MState.uniform : MState d).mᴴ = (MState.uniform : MState d).m :=
        (MState.uniform : MState d).M.H.eq
      rw [hH] at h
      simp only [Complex.star_def, Complex.conj_im] at h; linarith
    exact Complex.ext hre him
  let f : Matrix d d ℂ → ℝ := fun M =>
    ∑ i : ι, ((M * (tests i).D.mat).trace.re - ((M * (tests i).R.mat).trace.re) ^ 2)
  have hf_cont : Continuous f := by
    refine continuous_finsetSum _ fun i _ => ?_
    have htr : ∀ A : Matrix d d ℂ, Continuous (fun M : Matrix d d ℂ => (M * A).trace.re) := fun A => by
      refine Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        (show Continuous (fun M : Matrix d d ℂ => M x y) from
          (continuous_apply y).comp (continuous_apply x)).mul continuous_const
    exact (htr (tests i).D.mat).sub ((htr (tests i).R.mat).pow 2)
  obtain ⟨M₀, hM₀_mem, hM₀_min⟩ := hS_compact.exists_isMinOn hS_ne hf_cont.continuousOn
  let ρ₀ : MState d :=
    { M := ⟨M₀, hM₀_mem.1.1⟩
      nonneg := HermitianMat.zero_le_iff.mpr hM₀_mem.1
      tr := congrArg Complex.re hM₀_mem.2 }
  have hf_eq : ∀ ρ : MState d, f ρ.m = totalVar tests ρ := fun ρ => rfl
  have hρ₀_eq : totalVar tests ρ₀ = minVariance tests := by
    refine le_antisymm ?_ (minVariance_le_totalVar tests ρ₀)
    refine le_csInf ⟨totalVar tests ρ₀, ρ₀, rfl⟩ ?_
    rintro _ ⟨τ, rfl⟩
    have hτ_mem : τ.m ∈ S := by
      refine ⟨HermitianMat.zero_le_iff.mp τ.nonneg, ?_⟩
      have him : τ.m.trace.im = 0 := by
        have h := congrArg Complex.im (Matrix.trace_conjTranspose τ.m)
        have hH : τ.mᴴ = τ.m := τ.M.H.eq
        rw [hH] at h
        simp only [Complex.star_def, Complex.conj_im] at h; linarith
      exact Complex.ext τ.tr him
    rw [← hf_eq ρ₀, ← hf_eq τ]
    exact hM₀_min hτ_mem
  refine ⟨⟨ρ₀, hρ₀_eq⟩, ?_⟩
  let c₀ : ι → ℝ := fun i => (tests i).testMean ρ₀
  refine ⟨c₀, le_antisymm ?_ ?_⟩
  · calc lambdaMin (lossOp tests c₀)
        ≤ lossVal tests ρ₀ c₀ := lambdaMin_le_exp_val (lossOp tests c₀) ρ₀
      _ = totalVar tests ρ₀ + ∑ i : ι, ((tests i).testMean ρ₀ - c₀ i) ^ 2 :=
          loss_bias_variance tests ρ₀ c₀
      _ = totalVar tests ρ₀ := by simp [c₀]
      _ = minVariance tests := hρ₀_eq
  · rw [minVariance_eq_inf_lambdaMin]
    have hbdd : BddBelow (Set.range fun c : ι → ℝ => lambdaMin (lossOp tests c)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨c, rfl⟩
      obtain ⟨τ, hτ⟩ := exists_mstate_exp_val_eq_lambdaMin (lossOp tests c)
      dsimp only
      rw [← hτ]
      change 0 ≤ lossVal tests τ c
      rw [loss_bias_variance]
      exact add_nonneg (totalVar_nonneg tests τ) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact csInf_le hbdd ⟨c₀, rfl⟩

end MinVarianceAttainment

/-! ## Section 2 (Item 23B): Measure-Theoretic `lem_start_pulse_measure` + Split-Atom Check -/

section StartPulseMeasure

open scoped Matrix.Norms.L2Operator

private def matExpImag {d : Type} [Fintype d] [DecidableEq d] (t : ℝ) (X : Matrix d d ℂ) :
    Matrix d d ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • X)

private lemma continuous_matExpImag {d : Type} [Fintype d] [DecidableEq d] (t : ℝ) :
    Continuous (matExpImag (d := d) t) := by
  let _ : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact (NormedSpace.exp_continuous (𝔸 := Matrix d d ℂ)).comp
    (continuous_id.const_smul (-Complex.I * (t : ℂ)))

private lemma unitaryEvol_eq_matExpImag {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) :
    unitaryEvol H t = matExpImag t H.mat := rfl

private def conjTransposeCLM {d : Type} [Fintype d] [DecidableEq d] :
    Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => Mᴴ
      map_add' := fun M N => Matrix.conjTranspose_add M N
      map_smul' := fun r M => by
        change (r • M)ᴴ = r • Mᴴ
        ext x y; simp [Complex.real_smul, Complex.conj_ofReal] }

private def quadFormCLM {d : Type} [Fintype d] [DecidableEq d] (v : d → ℂ) :
    Matrix d d ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => star v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M N => by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M => by
        change star v ⬝ᵥ ((r • M) *ᵥ v) = r • (star v ⬝ᵥ (M *ᵥ v))
        simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }

private lemma integral_conjTranspose {Ω d : Type} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    (μ : Measure Ω) {f : Ω → Matrix d d ℂ} (hf : Integrable f μ) :
    (∫ ω, f ω ∂μ)ᴴ = ∫ ω, (f ω)ᴴ ∂μ :=
  ((conjTransposeCLM (d := d)).integral_comp_comm hf).symm

private lemma integral_posSemidef {Ω d : Type} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    (μ : Measure Ω) {f : Ω → Matrix d d ℂ} (hf : Integrable f μ)
    (hpsd : ∀ ω, (f ω).PosSemidef) :
    (∫ ω, f ω ∂μ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · show (∫ ω, f ω ∂μ)ᴴ = ∫ ω, f ω ∂μ
    rw [integral_conjTranspose μ hf]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => (hpsd ω).1.eq)
  · intro v
    have hq : star v ⬝ᵥ ((∫ ω, f ω ∂μ) *ᵥ v) = ∫ ω, star v ⬝ᵥ (f ω *ᵥ v) ∂μ :=
      ((quadFormCLM v).integral_comp_comm hf).symm
    rw [hq, Complex.nonneg_iff]
    have hre : (∫ ω, star v ⬝ᵥ (f ω *ᵥ v) ∂μ).re = ∫ ω, (star v ⬝ᵥ (f ω *ᵥ v)).re ∂μ :=
      (Complex.reCLM.integral_comp_comm ((quadFormCLM v).integrable_comp hf)).symm
    have him : (∫ ω, star v ⬝ᵥ (f ω *ᵥ v) ∂μ).im = ∫ ω, (star v ⬝ᵥ (f ω *ᵥ v)).im ∂μ :=
      (Complex.imCLM.integral_comp_comm ((quadFormCLM v).integrable_comp hf)).symm
    refine ⟨?_, ?_⟩
    · rw [hre]
      exact integral_nonneg fun ω =>
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd ω)).2 v)).1
    · rw [him]
      have h0 : (fun ω => (star v ⬝ᵥ (f ω *ᵥ v)).im) = fun _ => 0 :=
        funext fun ω =>
          (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd ω)).2 v)).2.symm
      rw [h0, integral_zero]

private lemma integrable_of_continuous_bounded {Ω d : Type} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → Matrix d d ℂ}
    (hg : @Measurable Ω (Matrix d d ℂ) _ (borel (Matrix d d ℂ)) g)
    {φ : Matrix d d ℂ → Matrix d d ℂ} (hφ : Continuous φ)
    {C : ℝ} (hbd : ∀ ω, ‖φ (g ω)‖ ≤ C) :
    Integrable (fun ω => φ (g ω)) μ := by
  let _ : MeasurableSpace (Matrix d d ℂ) := borel (Matrix d d ℂ)
  have _ : BorelSpace (Matrix d d ℂ) := ⟨rfl⟩
  exact Integrable.of_bound (hφ.measurable.comp hg).aestronglyMeasurable C (Filter.Eventually.of_forall hbd)

private def mul_left_CLM {d : Type} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) :
    Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => A * M
      map_add' := fun M N => Matrix.mul_add A M N
      map_smul' := fun r M => by ext x y; simp [Complex.real_smul] }

private def mul_right_CLM {d : Type} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) :
    Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M * A
      map_add' := fun M N => Matrix.add_mul M N A
      map_smul' := fun r M => by ext x y; simp [Complex.real_smul] }

private lemma start_pulse_measure_integrable
    {Ω d : Type} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → HermitianMat d ℂ)
    (hG_meas : @Measurable Ω (Matrix d d ℂ) _ (borel (Matrix d d ℂ)) (fun ω => (G ω).mat))
    (hG_sq_int : Integrable (fun ω => ‖(G ω).mat‖ ^ 2) μ)
    (F A : HermitianMat d ℂ) (κ t : ℝ) :
    let L : Ω → Matrix d d ℂ := fun ω => unitaryEvol (κ • G ω) t - 1
    Integrable (fun ω => heis (κ • G ω + (κ ^ 2) • F) t A.mat) μ ∧
    Integrable (fun ω => heis (κ • G ω) t A.mat) μ ∧
    Integrable L μ ∧
    Integrable (fun ω => (L ω)ᴴ * L ω) μ ∧
    Integrable (fun ω => (L ω)ᴴ * A.mat * L ω) μ ∧
    Integrable (fun ω => (G ω ^ 2).mat) μ := by
  let _ : MeasurableSpace (Matrix d d ℂ) := borel (Matrix d d ℂ)
  have _ : BorelSpace (Matrix d d ℂ) := ⟨rfl⟩
  intro L
  have h1_norm : ‖(1 : Matrix d d ℂ)‖ ≤ 1 := by
    have := unitaryEvol_norm_le_one (0 : HermitianMat d ℂ) 0
    simpa [unitaryEvol_zero] using this
  have hL_norm : ∀ ω, ‖L ω‖ ≤ 2 := fun ω =>
    (norm_sub_le _ _).trans (by linarith [unitaryEvol_norm_le_one (κ • G ω) t, h1_norm])
  have hLH_norm : ∀ ω, ‖(L ω)ᴴ‖ ≤ 2 := fun ω => by
    have hEq : (L ω)ᴴ = unitaryEvol (κ • G ω) (-t) - 1 := by
      simp [L, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, unitaryEvol_conjTranspose]
    rw [hEq]
    exact (norm_sub_le _ _).trans (by linarith [unitaryEvol_norm_le_one (κ • G ω) (-t), h1_norm])
  have hcont_expκ : Continuous (fun X : Matrix d d ℂ => matExpImag t ((κ : ℂ) • X)) :=
    (continuous_matExpImag t).comp (continuous_id.const_smul (κ : ℂ))
  have hcont_expF : Continuous (fun X : Matrix d d ℂ =>
      matExpImag t ((κ : ℂ) • X + ((κ ^ 2 : ℝ) : ℂ) • F.mat)) :=
    (continuous_matExpImag t).comp ((continuous_id.const_smul (κ : ℂ)).add continuous_const)
  have hκ_mat : ∀ ω, (κ • G ω).mat = (κ : ℂ) • (G ω).mat := fun ω => by
    rw [HermitianMat.mat_smul]; ext x y; simp [Complex.real_smul]
  have hheis_bd : ∀ (H : HermitianMat d ℂ), ‖heis H t A.mat‖ ≤ ‖A.mat‖ := fun H => by
    unfold heis
    have h1 : ‖unitaryEvol H t‖ ≤ 1 := unitaryEvol_norm_le_one H t
    have h2 : ‖(unitaryEvol H t)ᴴ‖ ≤ 1 := by
      rw [unitaryEvol_conjTranspose]; exact unitaryEvol_norm_le_one H (-t)
    calc ‖(unitaryEvol H t)ᴴ * A.mat * unitaryEvol H t‖
        ≤ ‖(unitaryEvol H t)ᴴ * A.mat‖ * ‖unitaryEvol H t‖ := norm_mul_le _ _
      _ ≤ (‖(unitaryEvol H t)ᴴ‖ * ‖A.mat‖) * ‖unitaryEvol H t‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖A.mat‖) * 1 := by gcongr
      _ = ‖A.mat‖ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hEq : ∀ ω, heis (κ • G ω + (κ ^ 2) • F) t A.mat =
        (matExpImag t ((κ : ℂ) • (G ω).mat + ((κ ^ 2 : ℝ) : ℂ) • F.mat))ᴴ * A.mat *
          matExpImag t ((κ : ℂ) • (G ω).mat + ((κ ^ 2 : ℝ) : ℂ) • F.mat) := fun ω => by
      unfold heis; rw [unitaryEvol_eq_matExpImag]
      have hmat : (κ • G ω + (κ ^ 2) • F).mat = (κ : ℂ) • (G ω).mat + ((κ ^ 2 : ℝ) : ℂ) • F.mat := by
        rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul]
        ext x y; simp [Complex.real_smul]
      rw [hmat]
    simp_rw [hEq]
    have hc : Continuous (fun X : Matrix d d ℂ =>
        (matExpImag t ((κ : ℂ) • X + ((κ ^ 2 : ℝ) : ℂ) • F.mat))ᴴ * A.mat *
          matExpImag t ((κ : ℂ) • X + ((κ ^ 2 : ℝ) : ℂ) • F.mat)) :=
      ((conjTransposeCLM.continuous.comp hcont_expF).mul continuous_const).mul hcont_expF
    exact integrable_of_continuous_bounded μ hG_meas hc (fun ω => by rw [← hEq]; exact hheis_bd _)
  · have hEq : ∀ ω, heis (κ • G ω) t A.mat =
        (matExpImag t ((κ : ℂ) • (G ω).mat))ᴴ * A.mat * matExpImag t ((κ : ℂ) • (G ω).mat) := fun ω => by
      unfold heis; rw [unitaryEvol_eq_matExpImag, hκ_mat]
    simp_rw [hEq]
    have hc : Continuous (fun X : Matrix d d ℂ =>
        (matExpImag t ((κ : ℂ) • X))ᴴ * A.mat * matExpImag t ((κ : ℂ) • X)) :=
      ((conjTransposeCLM.continuous.comp hcont_expκ).mul continuous_const).mul hcont_expκ
    exact integrable_of_continuous_bounded μ hG_meas hc (fun ω => by rw [← hEq]; exact hheis_bd _)
  · have hEq : ∀ ω, L ω = matExpImag t ((κ : ℂ) • (G ω).mat) - 1 := fun ω => by
      dsimp only [L]; rw [unitaryEvol_eq_matExpImag, hκ_mat]
    change Integrable (fun ω => L ω) μ
    simp_rw [hEq]
    have hc : Continuous (fun X : Matrix d d ℂ => matExpImag t ((κ : ℂ) • X) - 1) :=
      hcont_expκ.sub continuous_const
    exact integrable_of_continuous_bounded μ hG_meas hc (fun ω => by rw [← hEq]; exact hL_norm ω)
  · have hEq : ∀ ω, (L ω)ᴴ * L ω =
        (matExpImag t ((κ : ℂ) • (G ω).mat) - 1)ᴴ * (matExpImag t ((κ : ℂ) • (G ω).mat) - 1) := fun ω => by
      dsimp only [L]; rw [unitaryEvol_eq_matExpImag, hκ_mat]
    simp_rw [hEq]
    have hc : Continuous (fun X : Matrix d d ℂ =>
        (matExpImag t ((κ : ℂ) • X) - 1)ᴴ * (matExpImag t ((κ : ℂ) • X) - 1)) :=
      (conjTransposeCLM.continuous.comp (hcont_expκ.sub continuous_const)).mul (hcont_expκ.sub continuous_const)
    exact integrable_of_continuous_bounded μ hG_meas (C := 4) hc (fun ω => by
      rw [← hEq]
      exact (norm_mul_le _ _).trans (by nlinarith [hLH_norm ω, hL_norm ω, norm_nonneg (L ω), norm_nonneg (L ω)ᴴ]))
  · have hEq : ∀ ω, (L ω)ᴴ * A.mat * L ω =
        (matExpImag t ((κ : ℂ) • (G ω).mat) - 1)ᴴ * A.mat * (matExpImag t ((κ : ℂ) • (G ω).mat) - 1) := fun ω => by
      dsimp only [L]; rw [unitaryEvol_eq_matExpImag, hκ_mat]
    simp_rw [hEq]
    have hc : Continuous (fun X : Matrix d d ℂ =>
        (matExpImag t ((κ : ℂ) • X) - 1)ᴴ * A.mat * (matExpImag t ((κ : ℂ) • X) - 1)) :=
      ((conjTransposeCLM.continuous.comp (hcont_expκ.sub continuous_const)).mul continuous_const).mul
        (hcont_expκ.sub continuous_const)
    exact integrable_of_continuous_bounded μ hG_meas hc (fun ω => by
      rw [← hEq]
      calc ‖(L ω)ᴴ * A.mat * L ω‖ ≤ ‖(L ω)ᴴ * A.mat‖ * ‖L ω‖ := norm_mul_le _ _
        _ ≤ (‖(L ω)ᴴ‖ * ‖A.mat‖) * ‖L ω‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (2 * ‖A.mat‖) * 2 := by gcongr; exact hLH_norm ω; exact hL_norm ω)
  · have hm : AEStronglyMeasurable (fun ω => (G ω ^ 2).mat) μ := by
      have hsq : (fun ω => (G ω ^ 2).mat) = fun ω => (G ω).mat * (G ω).mat :=
        funext fun ω => by rw [HermitianMat.mat_pow, sq]
      rw [hsq]
      exact (continuous_mul.measurable.comp (hG_meas.prodMk hG_meas)).aestronglyMeasurable
    refine hG_sq_int.mono' hm (Filter.Eventually.of_forall fun ω => ?_)
    rw [HermitianMat.mat_pow, sq]
    exact (norm_mul_le _ _).trans (le_of_eq (sq _).symm)

private lemma start_pulse_measure_elal_norm
    {Ω d : Type} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    (μ : Measure Ω)
    (L : Ω → Matrix d d ℂ) (A : HermitianMat d ℂ)
    (hint_L2 : Integrable (fun ω => (L ω)ᴴ * L ω) μ)
    (hint_LAL : Integrable (fun ω => (L ω)ᴴ * A.mat * L ω) μ)
    (EL2 ELAL : HermitianMat d ℂ)
    (hEL2 : EL2.mat = ∫ ω, (L ω)ᴴ * L ω ∂μ)
    (hELAL : ELAL.mat = ∫ ω, (L ω)ᴴ * A.mat * L ω ∂μ) :
    ‖ELAL.mat‖ ≤ ‖A.mat‖ * ‖EL2.mat‖ := by
  have ⟨hAlo, hAhi⟩ := hermitian_bounds_of_l2_opNorm A
  have hint_pos : Integrable (fun ω => ‖A.mat‖ • ((L ω)ᴴ * L ω)) μ := hint_L2.smul ‖A.mat‖
  have hint_neg : Integrable (fun ω => (-‖A.mat‖) • ((L ω)ᴴ * L ω)) μ := hint_L2.smul (-‖A.mat‖)
  have hhi : ELAL ≤ ‖A.mat‖ • EL2 := by
    rw [HermitianMat.le_iff]
    have hpt : ∀ ω, (L ω)ᴴ * (‖A.mat‖ • (1 : HermitianMat d ℂ) - A).mat * L ω =
        ‖A.mat‖ • ((L ω)ᴴ * L ω) - (L ω)ᴴ * A.mat * L ω := fun ω => by
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hmat : (‖A.mat‖ • EL2 - ELAL).mat =
        ∫ ω, ((L ω)ᴴ * (‖A.mat‖ • (1 : HermitianMat d ℂ) - A).mat * L ω) ∂μ := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, hEL2, hELAL]
      rw [← integral_smul, ← integral_sub hint_pos hint_LAL]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hpt ω).symm)
    rw [hmat]
    refine integral_posSemidef μ (by simp_rw [hpt]; exact hint_pos.sub hint_LAL)
      (fun ω => (HermitianMat.le_iff.mp hAhi).conjTranspose_mul_mul_same (L ω))
  have hlo : (-‖A.mat‖) • EL2 ≤ ELAL := by
    rw [HermitianMat.le_iff]
    have hpt : ∀ ω, (L ω)ᴴ * (A - (-‖A.mat‖) • (1 : HermitianMat d ℂ)).mat * L ω =
        (L ω)ᴴ * A.mat * L ω - (-‖A.mat‖) • ((L ω)ᴴ * L ω) := fun ω => by
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hmat : (ELAL - (-‖A.mat‖) • EL2).mat =
        ∫ ω, ((L ω)ᴴ * (A - (-‖A.mat‖) • (1 : HermitianMat d ℂ)).mat * L ω) ∂μ := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, hEL2, hELAL]
      rw [← integral_smul, ← integral_sub hint_LAL hint_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hpt ω).symm)
    rw [hmat]
    refine integral_posSemidef μ (by simp_rw [hpt]; exact hint_LAL.sub hint_neg)
      (fun ω => (HermitianMat.le_iff.mp hAlo).conjTranspose_mul_mul_same (L ω))
  have hEL2_hi : EL2 ≤ ‖EL2.mat‖ • (1 : HermitianMat d ℂ) := (hermitian_bounds_of_l2_opNorm EL2).2
  have hhi' : ELAL ≤ (‖A.mat‖ * ‖EL2.mat‖) • (1 : HermitianMat d ℂ) := by
    refine hhi.trans ?_
    rw [HermitianMat.le_iff] at hEL2_hi ⊢
    have hmat : ((‖A.mat‖ * ‖EL2.mat‖) • (1 : HermitianMat d ℂ) - ‖A.mat‖ • EL2).mat =
        (‖A.mat‖ : ℂ) • (‖EL2.mat‖ • (1 : HermitianMat d ℂ) - EL2).mat := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
        HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
      ext x y; simp [Complex.real_smul]; ring
    rw [hmat]
    exact hEL2_hi.smul (by exact_mod_cast norm_nonneg A.mat)
  have hlo' : (-(‖A.mat‖ * ‖EL2.mat‖)) • (1 : HermitianMat d ℂ) ≤ ELAL := by
    refine le_trans ?_ hlo
    rw [HermitianMat.le_iff] at hEL2_hi ⊢
    have hmat : ((-‖A.mat‖) • EL2 - (-(‖A.mat‖ * ‖EL2.mat‖)) • (1 : HermitianMat d ℂ)).mat =
        (‖A.mat‖ : ℂ) • (‖EL2.mat‖ • (1 : HermitianMat d ℂ) - EL2).mat := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
        HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
      ext x y; simp [Complex.real_smul]; ring
    rw [hmat]
    exact hEL2_hi.smul (by exact_mod_cast norm_nonneg A.mat)
  exact hermitian_l2_opNorm_le_of_bounds ELAL (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hlo' hhi'

/-- **Item 23B — Measure-Theoretic Lemma A.4 (`lem:start-pulse`, `app_measurement.tex:128–143`):**
    For ANY probability measure `μ` on `(Ω, MeasurableSpace Ω)` and Borel-measurable random Hermitian
    matrix `G : Ω → HermitianMat d ℂ` satisfying ONLY law symmetry `μ.map G = μ.map (-G)` and
    finite second moment `Integrable (fun ω => ‖(G ω).mat‖^2) μ`, for any Hermitian `F, A`,
    `κ : ℝ`, and `0 ≤ t ≤ 1`:
    `‖(∫ ω, heis (κ • G ω + κ^2 • F) t A.mat ∂μ) - A.mat‖ ≤ 2 κ^2 (‖∫ ω, (G ω ^ 2).mat ∂μ‖ + ‖F.mat‖) ‖A.mat‖`. -/
theorem lem_start_pulse_measure {Ω d : Type} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → HermitianMat d ℂ)
    (hG_meas : @Measurable Ω (Matrix d d ℂ) _ (borel (Matrix d d ℂ)) (fun ω => (G ω).mat))
    (hG_sym :
      let _ : MeasurableSpace (Matrix d d ℂ) := borel (Matrix d d ℂ)
      μ.map (fun ω => (G ω).mat) = μ.map (fun ω => -(G ω).mat))
    (hG_sq_int : Integrable (fun ω => ‖(G ω).mat‖ ^ 2) μ)
    (F A : HermitianMat d ℂ) (κ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(∫ ω, heis (κ • G ω + (κ ^ 2) • F) t A.mat ∂μ) - A.mat‖ ≤
      2 * κ ^ 2 * (‖∫ ω, (G ω ^ 2).mat ∂μ‖ + ‖F.mat‖) * ‖A.mat‖ := by
  let _ : MeasurableSpace (Matrix d d ℂ) := borel (Matrix d d ℂ)
  have _ : BorelSpace (Matrix d d ℂ) := ⟨rfl⟩
  let V : Ω → Matrix d d ℂ := fun ω => unitaryEvol (κ • G ω) t
  let L : Ω → Matrix d d ℂ := fun ω => V ω - 1
  have ⟨hint_full, hint_drop, hint_L, hint_L2, hint_LAL, hint_G2⟩ :=
    start_pulse_measure_integrable μ G hG_meas hG_sq_int F A κ t
  have hcont_expκ : Continuous (fun X : Matrix d d ℂ => matExpImag t ((κ : ℂ) • X)) :=
    (continuous_matExpImag t).comp (continuous_id.const_smul (κ : ℂ))
  -- Step 1: Drop the `κ^2 F` field term via `duhamel_heis_bound`.
  have hdrop :
      ‖(∫ ω, heis (κ • G ω + (κ ^ 2) • F) t A.mat ∂μ) - (∫ ω, heis (κ • G ω) t A.mat ∂μ)‖ ≤
        2 * κ ^ 2 * ‖F.mat‖ * ‖A.mat‖ := by
    rw [← integral_sub hint_full hint_drop]
    have hpt : ∀ ω, ‖heis (κ • G ω + (κ ^ 2) • F) t A.mat - heis (κ • G ω) t A.mat‖ ≤
        2 * κ ^ 2 * ‖F.mat‖ * ‖A.mat‖ := fun ω => by
      have hdu := duhamel_heis_bound (κ • G ω + (κ ^ 2) • F) (κ • G ω) t A.mat
      have hsub : (κ • G ω + (κ ^ 2) • F).mat - (κ • G ω).mat = ((κ ^ 2 : ℝ) : ℂ) • F.mat := by
        ext x y; simp [HermitianMat.mat_add, HermitianMat.mat_smul, Complex.real_smul]
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg κ),
        abs_of_nonneg ht0] at hdu
      have h1 : 2 * t * (κ ^ 2 * ‖F.mat‖) * ‖A.mat‖ ≤ 2 * 1 * (κ ^ 2 * ‖F.mat‖) * ‖A.mat‖ := by
        gcongr
      linarith
    calc ‖∫ ω, (heis (κ • G ω + (κ ^ 2) • F) t A.mat - heis (κ • G ω) t A.mat) ∂μ‖
        ≤ ∫ ω, ‖heis (κ • G ω + (κ ^ 2) • F) t A.mat - heis (κ • G ω) t A.mat‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, (2 * κ ^ 2 * ‖F.mat‖ * ‖A.mat‖) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hpt)
      _ = 2 * κ ^ 2 * ‖F.mat‖ * ‖A.mat‖ := by simp
  -- Step 2: Symmetry `μ.map G = μ.map (-G)` gives `(∫ L)ᴴ = ∫ L` and `∫ L = (-1/2) ∫ Lᴴ L`.
  let EL : Matrix d d ℂ := ∫ ω, L ω ∂μ
  let EL2 : HermitianMat d ℂ := ⟨∫ ω, (L ω)ᴴ * L ω ∂μ, by
    show (∫ ω, (L ω)ᴴ * L ω ∂μ)ᴴ = ∫ ω, (L ω)ᴴ * L ω ∂μ
    rw [integral_conjTranspose μ hint_L2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      dsimp only; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])⟩
  have hEL_herm : ELᴴ = EL := by
    let φ : Matrix d d ℂ → Matrix d d ℂ := fun X => matExpImag t ((κ : ℂ) • X) - 1
    have hφ_cont : Continuous φ := hcont_expκ.sub continuous_const
    have hL_φ : ∀ ω, L ω = φ (G ω).mat := fun ω => by
      dsimp only [L, V, φ]; rw [unitaryEvol_eq_matExpImag]
      have hmat : (κ • G ω).mat = (κ : ℂ) • (G ω).mat := by
        rw [HermitianMat.mat_smul]; ext x y; simp [Complex.real_smul]
      rw [hmat]
    have hLH_φ : ∀ ω, (L ω)ᴴ = φ (-(G ω).mat) := fun ω => by
      have h1 : (V ω)ᴴ = matExpImag t ((κ : ℂ) • (-(G ω).mat)) := by
        dsimp only [V]
        rw [unitaryEvol_conjTranspose, unitaryEvol_eq_matExpImag]
        unfold matExpImag
        congr 1; rw [HermitianMat.mat_smul]; ext x y
        simp [Complex.real_smul]
      dsimp only [L, φ]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h1]
    rw [show ELᴴ = ∫ ω, (L ω)ᴴ ∂μ from integral_conjTranspose μ hint_L]
    simp_rw [hLH_φ]
    have hneg_meas : Measurable (fun ω => -(G ω).mat) := hG_meas.neg
    rw [← MeasureTheory.integral_map hneg_meas.aemeasurable hφ_cont.aestronglyMeasurable,
      ← hG_sym, MeasureTheory.integral_map hG_meas.aemeasurable hφ_cont.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hL_φ ω).symm)
  have hEL_eq : EL = ((-1 / 2 : ℝ) : ℂ) • EL2.mat := by
    have hpt : ∀ ω, (L ω)ᴴ * L ω = -(L ω)ᴴ - L ω := fun ω => by
      have hu : (V ω)ᴴ * V ω = 1 := (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary _ t)
      dsimp only [L]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, mul_sub,
        Matrix.one_mul, Matrix.mul_one, hu]
      ext x y; simp
    have hint_LH : Integrable (fun ω => (L ω)ᴴ) μ := conjTransposeCLM.integrable_comp hint_L
    have hint_negLH : Integrable (fun ω => -(L ω)ᴴ) μ := hint_LH.neg
    have hsum : EL2.mat = -ELᴴ - EL := by
      change ∫ ω, (L ω)ᴴ * L ω ∂μ = -ELᴴ - EL
      simp_rw [hpt]
      rw [integral_sub hint_negLH hint_L, integral_neg, ← integral_conjTranspose μ hint_L]
    rw [hEL_herm] at hsum
    rw [hsum]; ext x y; simp; ring
  -- Step 3: Loewner bound `0 ≤ EL2 ≤ κ^2 EG2` → `‖EL2‖ ≤ κ^2 ‖EG2‖`.
  let EG2 : HermitianMat d ℂ := ⟨∫ ω, (G ω ^ 2).mat ∂μ, by
    show (∫ ω, (G ω ^ 2).mat ∂μ)ᴴ = ∫ ω, (G ω ^ 2).mat ∂μ
    rw [integral_conjTranspose μ hint_G2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (G ω ^ 2).H.eq)⟩
  have hEL2_nn : 0 ≤ EL2 := by
    rw [HermitianMat.zero_le_iff]
    exact integral_posSemidef μ hint_L2 (fun ω => Matrix.posSemidef_conjTranspose_mul_self (L ω))
  have hEL2_le : EL2 ≤ (κ ^ 2) • EG2 := by
    rw [HermitianMat.le_iff]
    have hG2_sc : ∀ ω, ((κ • G ω) ^ 2).mat = (κ ^ 2 : ℝ) • (G ω ^ 2).mat := fun ω => by
      ext x y
      simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    have hint_sc : Integrable (fun ω => (κ ^ 2 : ℝ) • (G ω ^ 2).mat) μ := hint_G2.smul (κ ^ 2)
    have hmat : ((κ ^ 2) • EG2 - EL2).mat =
        ∫ ω, (((κ • G ω) ^ 2).mat - (L ω)ᴴ * L ω) ∂μ := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul]
      change (κ ^ 2 : ℝ) • (∫ ω, (G ω ^ 2).mat ∂μ) - ∫ ω, (L ω)ᴴ * L ω ∂μ = _
      have hint_L2' : Integrable (fun ω => (L ω)ᴴ * L ω) μ := hint_L2
      rw [← integral_smul, ← integral_sub hint_sc hint_L2']
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by dsimp only; rw [hG2_sc])
    rw [hmat]
    refine integral_posSemidef μ ?_ (fun ω => unitaryEvol_sub_one_sq_le (κ • G ω) ht0 ht1)
    simp_rw [hG2_sc]
    exact hint_sc.sub hint_L2
  have hEL2_norm : ‖EL2.mat‖ ≤ κ ^ 2 * ‖EG2.mat‖ := by
    have hhi : EL2 ≤ (κ ^ 2 * ‖EG2.mat‖) • (1 : HermitianMat d ℂ) := by
      refine hEL2_le.trans ?_
      have hEG := (hermitian_bounds_of_l2_opNorm EG2).2
      rw [HermitianMat.le_iff] at hEG ⊢
      have hmat : ((κ ^ 2 * ‖EG2.mat‖) • (1 : HermitianMat d ℂ) - (κ ^ 2) • EG2).mat =
          ((κ ^ 2 : ℝ) : ℂ) • (‖EG2.mat‖ • (1 : HermitianMat d ℂ) - EG2).mat := by
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
          HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
        ext x y; simp [Complex.real_smul]; ring
      rw [hmat]
      exact hEG.smul (by exact_mod_cast sq_nonneg κ)
    have hlo : (-(κ ^ 2 * ‖EG2.mat‖)) • (1 : HermitianMat d ℂ) ≤ EL2 := by
      refine le_trans ?_ hEL2_nn
      rw [HermitianMat.le_iff]
      have hmat : ((0 : HermitianMat d ℂ) - (-(κ ^ 2 * ‖EG2.mat‖)) • (1 : HermitianMat d ℂ)).mat =
          ((κ ^ 2 * ‖EG2.mat‖ : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
        rw [HermitianMat.mat_sub, HermitianMat.mat_zero, HermitianMat.mat_smul, HermitianMat.mat_one]
        ext x y; simp [Complex.real_smul]
      rw [hmat]
      exact Matrix.PosSemidef.one.smul (by exact_mod_cast mul_nonneg (sq_nonneg κ) (norm_nonneg _))
    exact hermitian_l2_opNorm_le_of_bounds EL2 (mul_nonneg (sq_nonneg κ) (norm_nonneg _)) hlo hhi
  -- Step 4: Bound `‖∫ Lᴴ A L‖ ≤ ‖A‖ * ‖EL2‖`.
  let ELAL : HermitianMat d ℂ := ⟨∫ ω, (L ω)ᴴ * A.mat * L ω ∂μ, by
    show (∫ ω, (L ω)ᴴ * A.mat * L ω ∂μ)ᴴ = ∫ ω, (L ω)ᴴ * A.mat * L ω ∂μ
    rw [integral_conjTranspose μ hint_LAL]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      dsimp only
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        A.H.eq, Matrix.mul_assoc])⟩
  have hELAL_norm : ‖ELAL.mat‖ ≤ ‖A.mat‖ * ‖EL2.mat‖ :=
    start_pulse_measure_elal_norm μ L A hint_L2 hint_LAL EL2 ELAL rfl rfl
  -- Step 5: Expand `heis (κ G) t A - A = Lᴴ A + A L + Lᴴ A L` and combine!
  have hexpand : (∫ ω, heis (κ • G ω) t A.mat ∂μ) - A.mat =
      ELᴴ * A.mat + A.mat * EL + ELAL.mat := by
    have hpt : ∀ ω, heis (κ • G ω) t A.mat - A.mat =
        (L ω)ᴴ * A.mat + A.mat * L ω + (L ω)ᴴ * A.mat * L ω := fun ω => by
      have hV : V ω = 1 + L ω := by simp [L]
      unfold heis
      change (V ω)ᴴ * A.mat * V ω - A.mat = _
      rw [hV, Matrix.conjTranspose_add, Matrix.conjTranspose_one, add_mul, mul_add, add_mul,
        Matrix.one_mul, Matrix.mul_one, add_mul]
      ext x y; simp; ring
    have hint_LH : Integrable (fun ω => (L ω)ᴴ) μ := conjTransposeCLM.integrable_comp hint_L
    have hint1 : Integrable (fun ω => (L ω)ᴴ * A.mat) μ := (mul_right_CLM A.mat).integrable_comp hint_LH
    have hint2 : Integrable (fun ω => A.mat * L ω) μ := (mul_left_CLM A.mat).integrable_comp hint_L
    have hsub : (∫ ω, heis (κ • G ω) t A.mat ∂μ) - A.mat =
        ∫ ω, (heis (κ • G ω) t A.mat - A.mat) ∂μ := by
      rw [integral_sub hint_drop (integrable_const A.mat), integral_const, Measure.real,
        measure_univ, ENNReal.toReal_one, one_smul]
    rw [hsub]
    simp_rw [hpt]
    have hint_LAL' : Integrable (fun ω => (L ω)ᴴ * A.mat * L ω) μ := hint_LAL
    have h12 : Integrable (fun ω => (L ω)ᴴ * A.mat + A.mat * L ω) μ := hint1.add hint2
    rw [integral_add h12 hint_LAL', integral_add hint1 hint2]
    have hI1 : ∫ ω, (L ω)ᴴ * A.mat ∂μ = ELᴴ * A.mat := by
      have h := (mul_right_CLM A.mat).integral_comp_comm hint_LH
      change ∫ ω, (L ω)ᴴ * A.mat ∂μ = (∫ ω, (L ω)ᴴ ∂μ) * A.mat at h
      rw [h, ← integral_conjTranspose μ hint_L]
    have hI2 : ∫ ω, A.mat * L ω ∂μ = A.mat * EL := by
      have h := (mul_left_CLM A.mat).integral_comp_comm hint_L
      exact h
    rw [hI1, hI2]; rfl
  have hmain : ‖(∫ ω, heis (κ • G ω) t A.mat ∂μ) - A.mat‖ ≤
      2 * κ ^ 2 * ‖EG2.mat‖ * ‖A.mat‖ := by
    rw [hexpand, hEL_herm, hEL_eq]
    have h1 : ‖((-1 / 2 : ℝ) : ℂ) • EL2.mat * A.mat‖ ≤ (1 / 2) * ‖EL2.mat‖ * ‖A.mat‖ := by
      rw [Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
    have h2 : ‖A.mat * (((-1 / 2 : ℝ) : ℂ) • EL2.mat)‖ ≤ (1 / 2) * ‖EL2.mat‖ * ‖A.mat‖ := by
      rw [Matrix.mul_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs]
      calc (1 / 2 : ℝ) * ‖A.mat * EL2.mat‖
          ≤ (1 / 2) * (‖A.mat‖ * ‖EL2.mat‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
        _ = (1 / 2) * ‖EL2.mat‖ * ‖A.mat‖ := by ring
    have htri : ‖(((-1 / 2 : ℝ) : ℂ) • EL2.mat) * A.mat + A.mat * (((-1 / 2 : ℝ) : ℂ) • EL2.mat) + ELAL.mat‖ ≤
        2 * ‖EL2.mat‖ * ‖A.mat‖ := by
      calc ‖(((-1 / 2 : ℝ) : ℂ) • EL2.mat) * A.mat + A.mat * (((-1 / 2 : ℝ) : ℂ) • EL2.mat) + ELAL.mat‖
          ≤ ‖(((-1 / 2 : ℝ) : ℂ) • EL2.mat) * A.mat + A.mat * (((-1 / 2 : ℝ) : ℂ) • EL2.mat)‖ + ‖ELAL.mat‖ :=
            norm_add_le _ _
        _ ≤ (‖(((-1 / 2 : ℝ) : ℂ) • EL2.mat) * A.mat‖ + ‖A.mat * (((-1 / 2 : ℝ) : ℂ) • EL2.mat)‖) + ‖ELAL.mat‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((1 / 2) * ‖EL2.mat‖ * ‖A.mat‖ + (1 / 2) * ‖EL2.mat‖ * ‖A.mat‖) + ‖A.mat‖ * ‖EL2.mat‖ :=
            add_le_add (add_le_add h1 h2) hELAL_norm
        _ = 2 * ‖EL2.mat‖ * ‖A.mat‖ := by ring
    calc ‖(((-1 / 2 : ℝ) : ℂ) • EL2.mat) * A.mat + A.mat * (((-1 / 2 : ℝ) : ℂ) • EL2.mat) + ELAL.mat‖
        ≤ 2 * ‖EL2.mat‖ * ‖A.mat‖ := htri
      _ ≤ 2 * (κ ^ 2 * ‖EG2.mat‖) * ‖A.mat‖ := by gcongr
      _ = 2 * κ ^ 2 * ‖EG2.mat‖ * ‖A.mat‖ := by ring
  calc ‖(∫ ω, heis (κ • G ω + (κ ^ 2) • F) t A.mat ∂μ) - A.mat‖
      = ‖((∫ ω, heis (κ • G ω + (κ ^ 2) • F) t A.mat ∂μ) - (∫ ω, heis (κ • G ω) t A.mat ∂μ)) +
          ((∫ ω, heis (κ • G ω) t A.mat ∂μ) - A.mat)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖(∫ ω, heis (κ • G ω + (κ ^ 2) • F) t A.mat ∂μ) - (∫ ω, heis (κ • G ω) t A.mat ∂μ)‖ +
          ‖(∫ ω, heis (κ • G ω) t A.mat ∂μ) - A.mat‖ := norm_add_le _ _
    _ ≤ 2 * κ ^ 2 * ‖F.mat‖ * ‖A.mat‖ + 2 * κ ^ 2 * ‖EG2.mat‖ * ‖A.mat‖ := add_le_add hdrop hmain
    _ = 2 * κ ^ 2 * (‖∫ ω, (G ω ^ 2).mat ∂μ‖ + ‖F.mat‖) * ‖A.mat‖ := by
        change 2 * κ ^ 2 * ‖F.mat‖ * ‖A.mat‖ + 2 * κ ^ 2 * ‖∫ ω, (G ω ^ 2).mat ∂μ‖ * ‖A.mat‖ = _; ring

/-- **Item 23B Regression Check (3-Atom Split-Atom Distribution):**
    On `Ω = Fin 3` with weights `p = (1/2, 1/4, 1/4)` and `G = (Z, -Z, -Z)`:
    1. NO weight-preserving sign-flipping permutation `σ : Equiv.Perm (Fin 3)` exists;
    2. `μ` is a genuine probability measure with exact law symmetry `μ.map G = μ.map (-G)`;
    3. `lem_start_pulse_measure` applies cleanly to `(μ, G)` for all `F, A, κ` and `0 ≤ t ≤ 1`. -/
theorem item23_split_atom_regression (F A : HermitianMat Qubit ℂ) (κ : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let _ : MeasurableSpace (Fin 3) := ⊤
    let _ : MeasurableSpace (Matrix Qubit Qubit ℂ) := borel (Matrix Qubit Qubit ℂ)
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let Z : HermitianMat Qubit ℂ := ⟨pauli1Mat Pauli1.Z, pauli1Mat_hermitian Pauli1.Z⟩
    let G : Fin 3 → HermitianMat Qubit ℂ := ![Z, -Z, -Z]
    let μ : Measure (Fin 3) :=
      ENNReal.ofReal (1 / 2) • Measure.dirac (0 : Fin 3) +
      ENNReal.ofReal (1 / 4) • Measure.dirac (1 : Fin 3) +
      ENNReal.ofReal (1 / 4) • Measure.dirac (2 : Fin 3)
    (¬ ∃ σ : Equiv.Perm (Fin 3), (∀ i, p (σ i) = p i) ∧ (∀ i, G (σ i) = -G i)) ∧
    IsProbabilityMeasure μ ∧
    (μ.map (fun ω => (G ω).mat) = μ.map (fun ω => -(G ω).mat)) ∧
    ‖(∫ ω, heis (κ • G ω + (κ ^ 2) • F) t A.mat ∂μ) - A.mat‖ ≤
      2 * κ ^ 2 * (‖∫ ω, (G ω ^ 2).mat ∂μ‖ + ‖F.mat‖) * ‖A.mat‖ := by
  intro _ _ p Z G μ
  have hno_perm : ¬ ∃ σ : Equiv.Perm (Fin 3), (∀ i, p (σ i) = p i) ∧ (∀ i, G (σ i) = -G i) := by
    rintro ⟨σ, hσp, hσG⟩
    have h0 : σ 0 = 0 := by
      have hp0 := hσp 0
      rcases Fin.eq_zero_or_eq_succ (σ 0) with h | ⟨j, h⟩
      · exact h
      · rw [h] at hp0
        fin_cases j
        · norm_num [p] at hp0
        · norm_num [p] at hp0
    have hG0 := hσG 0
    rw [h0] at hG0
    have hmat := congrFun₂ (congrArg HermitianMat.mat hG0) (0 : Qubit) (0 : Qubit)
    rw [show (G 0).mat = Z.mat from rfl, show (-G 0).mat = -Z.mat from HermitianMat.mat_neg (G 0)] at hmat
    simp [Z, pauli1Mat, Qubit.Z] at hmat
    norm_num at hmat
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hmeas_G : Measurable (fun ω : Fin 3 => (G ω).mat) := measurable_of_finite _
  have hmeas_negG : Measurable (fun ω : Fin 3 => -(G ω).mat) := measurable_of_finite _
  have hsym : μ.map (fun ω => (G ω).mat) = μ.map (fun ω => -(G ω).mat) := by
    classical
    ext s hs
    rw [Measure.map_apply hmeas_G hs, Measure.map_apply hmeas_negG hs]
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (hmeas_G hs), Measure.dirac_apply' _ (hmeas_negG hs), smul_eq_mul]
    have hind : ∀ (f : Fin 3 → Matrix Qubit Qubit ℂ) (i : Fin 3),
        Set.indicator (f ⁻¹' s) (1 : Fin 3 → ENNReal) i = if f i ∈ s then 1 else 0 := fun f i => by
      simp [Set.indicator_apply]
    simp only [hind]
    have hG0 : (G 0).mat = Z.mat := rfl
    have hG1 : (G 1).mat = -Z.mat := rfl
    have hG2 : (G 2).mat = -Z.mat := rfl
    have hneg : -(-Z.mat) = Z.mat := neg_neg _
    simp only [hG0, hG1, hG2, hneg]
    have hq : (4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
      have h4 : (4 : ENNReal)⁻¹ = ENNReal.ofReal (1 / 4) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
      have h2 : (2 : ENNReal)⁻¹ = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
      rw [h4, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    by_cases h1 : Z.mat ∈ s <;> by_cases h2 : -Z.mat ∈ s <;>
      simp [h1, h2, hq, add_comm]
  have hint_sq : Integrable (fun ω : Fin 3 => ‖(G ω).mat‖ ^ 2) μ := by
    refine Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable
      (max (‖Z.mat‖ ^ 2) (‖-Z.mat‖ ^ 2)) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    fin_cases ω
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact le_max_right _ _
  exact ⟨hno_perm, hprob, hsym,
    lem_start_pulse_measure μ G hmeas_G hsym hint_sq F A κ ht0 ht1⟩

end StartPulseMeasure

/-! ## Section 3 (Item 23C): Piecewise Occupation & General Nonincreasing / Power-Law Stopping -/

section PiecewiseOccupationAndGeneralStopping

open scoped Matrix.Norms.L2Operator

/-- Time-ordered product unitary `U_{K-1}(τ_{K-1}) ⋯ U_0(τ_0)` for `K` piecewise-constant
    Hamiltonians `H : Fin K → HermitianMat d ℂ` with durations `τ : Fin K → ℝ`. -/
def piecewiseUnitary {d : Type} [Fintype d] [DecidableEq d] :
    {K : ℕ} → (Fin K → HermitianMat d ℂ) → (Fin K → ℝ) → Matrix d d ℂ
  | 0, _, _ => 1
  | _ + 1, H, τ =>
      unitaryEvol (H (Fin.last _)) (τ (Fin.last _)) *
        piecewiseUnitary (fun j => H j.castSucc) (fun j => τ j.castSucc)

lemma piecewiseUnitary_unitary {d : Type} [Fintype d] [DecidableEq d] :
    ∀ {K : ℕ} (H : Fin K → HermitianMat d ℂ) (τ : Fin K → ℝ),
      piecewiseUnitary H τ ∈ Matrix.unitaryGroup d ℂ
  | 0, _, _ => one_mem _
  | _ + 1, H, τ =>
      mul_mem (unitaryEvol_unitary _ _)
        (piecewiseUnitary_unitary (fun j => H j.castSucc) (fun j => τ j.castSucc))

/-- **Item 23C (Piecewise Time-Dependent Lemma A.5 — `lem:occupation`):**
    Under ANY `K` consecutive tridiagonal Hamiltonians `H : Fin K → HermitianMat d ℂ` with
    durations `τ : Fin K → ℝ` (`0 ≤ τ j`), each having `(m - 1) → m` transition block norm
    at most `a √m`, a state `ψ` (`‖ψ‖ ≤ 1`) starting at level `0` satisfies
    `occNorm level m (piecewiseUnitary H τ ψ) ≤ (a * ∑ j, τ j)^m / √(m!)`. -/
theorem lem_occupation_piecewise {d : Type} [Fintype d] [DecidableEq d] :
    ∀ {K : ℕ} (H : Fin K → HermitianMat d ℂ) (τ : Fin K → ℝ)
      (level : d → ℕ) (ψ : EuclideanSpace ℂ d),
      ‖ψ‖ ≤ 1 →
      (∀ x : d, level x ≠ 0 → ψ.ofLp x = 0) →
      (∀ j : Fin K, ∀ x y : d, level x + 1 < level y ∨ level y + 1 < level x → (H j).mat x y = 0) →
      ∀ {a : ℝ}, 0 ≤ a →
      (∀ j : Fin K, ∀ m : ℕ, 1 ≤ m → ‖projEq level m * (H j).mat * projEq level (m - 1)‖ ≤ a * Real.sqrt m) →
      (∀ j : Fin K, 0 ≤ τ j) →
      ∀ m : ℕ,
        occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H τ) ψ) ≤
          (a * ∑ j : Fin K, τ j) ^ m / Real.sqrt (Nat.factorial m)
  | 0, H, τ, level, ψ, hψ_norm, hψ_zero, _, a, _, _, _, m => by
      simp only [piecewiseUnitary, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix d d ℂ) ψ = ψ := by
        ext x; simp
      rw [h1]
      cases m with
      | zero =>
        unfold occNorm
        rw [projGe_zero]
        have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix d d ℂ) ψ = ψ := by
          ext x; simp
        rw [h2]; simpa using hψ_norm
      | succ k =>
        have h0 : occNorm level (k + 1) ψ = 0 := by
          unfold occNorm
          have hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level (k + 1)) ψ = 0 := by
            ext x
            rw [Matrix.ofLp_toEuclideanCLM]
            simp only [projGe, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
            change ∑ y : d, (if x = y then if k + 1 ≤ level x then (1 : ℂ) else 0 else 0) * ψ.ofLp y = 0
            refine Finset.sum_eq_zero fun y _ => ?_
            by_cases hxy : x = y
            · subst hxy
              by_cases hl : k + 1 ≤ level x
              · rw [hψ_zero x (by omega), mul_zero]
              · simp [hl]
            · simp [hxy]
          rw [hv, norm_zero]
        rw [h0, zero_pow (Nat.succ_ne_zero k), zero_div]
  | k + 1, H, τ, level, ψ, hψ_norm, hψ_zero, htrid, a, ha, hblk, hτ, m => by
      let H_pre : Fin k → HermitianMat d ℂ := fun j => H j.castSucc
      let τ_pre : Fin k → ℝ := fun j => τ j.castSucc
      let ψ₁ : EuclideanSpace ℂ d := Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H_pre τ_pre) ψ
      let t₁ : ℝ := ∑ j : Fin k, τ_pre j
      have ht₁ : 0 ≤ t₁ := Finset.sum_nonneg fun j _ => hτ j.castSucc
      have hpre_bd : ∀ n : ℕ, occNorm level n ψ₁ ≤ (a * t₁) ^ n / Real.sqrt (Nat.factorial n) :=
        fun n => lem_occupation_piecewise H_pre τ_pre level ψ hψ_norm hψ_zero
          (fun j => htrid j.castSucc) ha (fun j => hblk j.castSucc) (fun j => hτ j.castSucc) n
      have hsum_eq : ∑ j : Fin (k + 1), τ j = t₁ + τ (Fin.last k) := Fin.sum_univ_castSucc τ
      rw [hsum_eq]
      have hmul_clm : Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H τ) ψ =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol (H (Fin.last k)) (τ (Fin.last k))) ψ₁ := by
        change Matrix.toEuclideanCLM (𝕜 := ℂ)
            (unitaryEvol (H (Fin.last k)) (τ (Fin.last k)) * piecewiseUnitary H_pre τ_pre) ψ = _
        rw [toEuclideanCLM_mul]
      rw [hmul_clm]
      -- Induct on `m` for general duration `t₂ ≥ 0` on the final pulse `H (Fin.last k)`!
      suffices hgen : ∀ (m : ℕ) {t₂ : ℝ}, 0 ≤ t₂ →
          occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol (H (Fin.last k)) t₂) ψ₁) ≤
            (a * (t₁ + t₂)) ^ m / Real.sqrt (Nat.factorial m) from
        hgen m (hτ (Fin.last k))
      intro m'
      induction m' with
      | zero =>
        intro t₂ _
        unfold occNorm
        rw [projGe_zero]
        have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix d d ℂ)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol (H (Fin.last k)) t₂) ψ₁) =
            Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol (H (Fin.last k)) t₂) ψ₁ := by
          ext x; simp [Matrix.ofLp_toEuclideanCLM]
        rw [h1, norm_toEuclideanCLM_unitary (unitaryEvol_unitary _ _),
          norm_toEuclideanCLM_unitary (piecewiseUnitary_unitary H_pre τ_pre)]
        simpa using hψ_norm
      | succ n ih =>
        intro t₂ ht₂
        have hstep := occupation_duhamel_step_general (H (Fin.last k)) level ψ₁
          (htrid (Fin.last k)) (Nat.succ_pos n) ha ht₂ (hblk (Fin.last k) (n + 1) (Nat.succ_pos n))
        have hψ₁_bd := hpre_bd (n + 1)
        have hcont_occ : Continuous (fun s : ℝ =>
            occNorm level n (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol (H (Fin.last k)) s) ψ₁)) := by
          have hfun : (fun s : ℝ => occNorm level n (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol (H (Fin.last k)) s) ψ₁)) =
              fun s => ‖WithLp.toLp 2 ((projGe level n * unitaryEvol (H (Fin.last k)) s) *ᵥ ψ₁.ofLp)‖ := by
            funext s; unfold occNorm; rw [← toEuclideanCLM_mul]; rfl
          rw [hfun]
          refine ((PiLp.continuous_toLp 2 (fun _ : d => ℂ)).comp (continuous_pi fun x => ?_)).norm
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
          exact continuous_finsetSum _ fun y _ =>
            (continuous_finsetSum _ fun z _ => continuous_const.mul
              ((continuous_apply y).comp ((continuous_apply z).comp (continuous_unitaryEvol _)))).mul continuous_const
        have hcont_rhs : Continuous (fun s : ℝ => (a * (t₁ + s)) ^ n / Real.sqrt (Nat.factorial n)) :=
          ((continuous_const.mul (continuous_const.add continuous_id)).pow n).div_const _
        have hint_le : ∫ s in (0 : ℝ)..t₂,
              occNorm level n (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol (H (Fin.last k)) s) ψ₁) ≤
            ∫ s in (0 : ℝ)..t₂, (a * (t₁ + s)) ^ n / Real.sqrt (Nat.factorial n) :=
          intervalIntegral.integral_mono_on ht₂ (hcont_occ.intervalIntegrable 0 t₂)
            (hcont_rhs.intervalIntegrable 0 t₂) (fun s hs => ih hs.1)
        have hint_eval : ∫ s in (0 : ℝ)..t₂, (a * (t₁ + s)) ^ n / Real.sqrt (Nat.factorial n) =
            (a ^ n / Real.sqrt (Nat.factorial n)) *
              (((t₁ + t₂) ^ (n + 1) - t₁ ^ (n + 1)) / ((n + 1 : ℕ) : ℝ)) := by
          have hrew : (fun s : ℝ => (a * (t₁ + s)) ^ n / Real.sqrt (Nat.factorial n)) =
              fun s => (a ^ n / Real.sqrt (Nat.factorial n)) * (t₁ + s) ^ n := by
            funext s; rw [mul_pow]; ring
          rw [hrew, intervalIntegral.integral_const_mul]
          congr 1
          have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (t₁ + r) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
              ((t₁ + s) ^ n) s := fun s => by
            have h1 : HasDerivAt (fun r : ℝ => t₁ + r) 1 s := (hasDerivAt_id s).const_add t₁
            have h2 := (h1.pow (n + 1)).div_const ((n + 1 : ℕ) : ℝ)
            refine h2.congr_deriv ?_
            have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
            push_cast at hn1 ⊢; field_simp [hn1]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
            (((continuous_const.add continuous_id).pow n).intervalIntegrable 0 t₂)
          simp only [add_zero] at hftc
          rw [hftc, sub_div]
        have hconst_nn : 0 ≤ a * Real.sqrt (n + 1 : ℕ) := mul_nonneg ha (Real.sqrt_nonneg _)
        have hcomb := hstep.trans (add_le_add hψ₁_bd (mul_le_mul_of_nonneg_left hint_le hconst_nn))
        rw [hint_eval] at hcomb
        refine hcomb.trans (le_of_eq ?_)
        have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
        have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hsqrt_n1 : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
        have hsqrt_fact : Real.sqrt (Nat.factorial n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfact_pos).ne'
        have hfact_succ : Real.sqrt (Nat.factorial (n + 1) : ℝ) =
            Real.sqrt (n + 1 : ℝ) * Real.sqrt (Nat.factorial n : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul hn1_pos.le]
        rw [hfact_succ, mul_pow, mul_pow, pow_succ a n]
        push_cast
        field_simp [hn1_pos.ne', hsqrt_n1, hsqrt_fact]
        linear_combination (a ^ n * a * ((t₁ + t₂) ^ (n + 1) - t₁ ^ (n + 1))) * Real.sq_sqrt hn1_pos.le

/-- **Item 23C Regression Check (`K = 2` Non-Commuting Hamiltonians `{X, Y}`):**
    Verifies `lem_occupation_piecewise` on two strictly non-commuting Pauli Hamiltonians
    `H 0 = X` and `H 1 = Y` (`X * Y ≠ Y * X`) with durations `t₁, t₂ ≥ 0`. -/
theorem item23_two_hamiltonian_regression (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ψ : EuclideanSpace ℂ Qubit) (hψ_norm : ‖ψ‖ ≤ 1)
    (hψ_zero : ψ.ofLp (1 : Qubit) = 0) (m : ℕ) :
    let H : Fin 2 → HermitianMat Qubit ℂ :=
      ![⟨pauli1Mat Pauli1.X, pauli1Mat_hermitian Pauli1.X⟩,
        ⟨pauli1Mat Pauli1.Y, pauli1Mat_hermitian Pauli1.Y⟩]
    let τ : Fin 2 → ℝ := ![t₁, t₂]
    let level : Qubit → ℕ := fun q => q.val
    (H 0).mat * (H 1).mat ≠ (H 1).mat * (H 0).mat ∧
    occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H τ) ψ) ≤
      (t₁ + t₂) ^ m / Real.sqrt (Nat.factorial m) := by
  intro H τ level
  have hnoncomm : (H 0).mat * (H 1).mat ≠ (H 1).mat * (H 0).mat := by
    intro h
    have h00 := congrFun₂ h (0 : Qubit) (0 : Qubit)
    simp [H, pauli1Mat, Qubit.X, Qubit.Y, Matrix.mul_apply, Fin.sum_univ_two] at h00
    have him := congrArg Complex.im h00
    norm_num at him
  have hzero : ∀ x : Qubit, level x ≠ 0 → ψ.ofLp x = 0 := fun x hx => by
    fin_cases x
    · exact absurd rfl hx
    · exact hψ_zero
  have htrid : ∀ j : Fin 2, ∀ x y : Qubit, level x + 1 < level y ∨ level y + 1 < level x →
      (H j).mat x y = 0 := fun _ x y hxy => by
    exfalso; fin_cases x <;> fin_cases y <;> simp [level] at hxy
  have hblk : ∀ j : Fin 2, ∀ k : ℕ, 1 ≤ k →
      ‖projEq level k * (H j).mat * projEq level (k - 1)‖ ≤ 1 * Real.sqrt k := by
    intro j k hk
    have hproj_norm : ∀ n : ℕ, ‖projEq level n‖ ≤ 1 := fun n => by
      unfold projEq
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro x; split_ifs <;> norm_num
    have hH_norm : ‖(H j).mat‖ ≤ 1 := by
      have hsq : (H j).matᴴ * (H j).mat = 1 := by
        rw [(H j).H.eq]
        fin_cases j
        · exact pauli1Mat_sq_one Pauli1.X
        · exact pauli1Mat_sq_one Pauli1.Y
      exact unitary_l2_opNorm_le_one ((Matrix.mem_unitaryGroup_iff').mpr hsq)
    have h1_le_sq : (1 : ℝ) ≤ Real.sqrt k := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
    calc ‖projEq level k * (H j).mat * projEq level (k - 1)‖
        ≤ ‖projEq level k * (H j).mat‖ * ‖projEq level (k - 1)‖ := norm_mul_le _ _
      _ ≤ (‖projEq level k‖ * ‖(H j).mat‖) * ‖projEq level (k - 1)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := by gcongr; exact hproj_norm k; exact hproj_norm (k - 1)
      _ = 1 := by ring
      _ ≤ 1 * Real.sqrt k := by linarith
  have hτ : ∀ j : Fin 2, 0 ≤ τ j := fun j => by fin_cases j <;> simpa [τ]
  have hocc := lem_occupation_piecewise H τ level ψ hψ_norm hzero htrid zero_le_one hblk hτ m
  have hsum : ∑ j : Fin 2, τ j = t₁ + t₂ := by simp [τ, Fin.sum_univ_two]
  rw [hsum, one_mul] at hocc
  exact ⟨hnoncomm, hocc⟩

private lemma intervalIntegrable_ofReal_local {w : ℝ → ℝ} {a b : ℝ}
    (hw : IntervalIntegrable w volume a b) :
    IntervalIntegrable (fun t => (w t : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hw.1, Complex.ofRealCLM.integrable_comp hw.2⟩

private lemma intervalIntegrable_finset_sum_fun {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- General stopping-density weighted replay state `σ_w = ∫_0^1 w(t) ω_t dt` for ANY nonnegative
    integrable density `w` on `[0, 1]` with `∫_0^1 w(t) dt = 1` (covering both continuous
    nonincreasing densities and power-law densities `w_λ(t) = λ t^{λ-1}`, `0 < λ ≤ 1`). -/
def weightedReplayState {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (w : ℝ → ℝ)
    (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_int : IntervalIntegrable w volume 0 1)
    (hw_sum : ∫ t in (0 : ℝ)..1, w t = 1)
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) : MState d where
  M := ⟨Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).M.mat x y, by
    show (Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).M.mat x y)ᴴ =
      Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).M.mat x y
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    have hint : IntervalIntegrable (fun t => (w t : ℂ) * (reducedDataState F R u ω t).m y x) volume 0 1 :=
      (intervalIntegrable_ofReal_local hw_int).mul_continuousOn
        (continuous_reducedDataState_entry F R u ω y x).continuousOn
    have hconj : star (∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m y x) =
        ∫ t in (0 : ℝ)..1, star ((w t : ℂ) * (reducedDataState F R u ω t).m y x) := by
      simpa [Complex.star_def] using
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint).symm
    change star (∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m y x) =
      ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m x y
    rw [hconj]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hH : star ((reducedDataState F R u ω t).m y x) = (reducedDataState F R u ω t).m x y := by
      have h := congrFun₂ (reducedDataState F R u ω t).M.H.eq x y
      rw [Matrix.conjTranspose_apply] at h
      exact h
    rw [← Complex.star_def, hH]⟩
  nonneg := by
    refine HermitianMat.zero_le_iff.mpr (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩)
    · show (Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).M.mat x y)ᴴ =
        Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).M.mat x y
      ext x y
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      have hint : IntervalIntegrable (fun t => (w t : ℂ) * (reducedDataState F R u ω t).m y x) volume 0 1 :=
        (intervalIntegrable_ofReal_local hw_int).mul_continuousOn
          (continuous_reducedDataState_entry F R u ω y x).continuousOn
      have hconj : star (∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m y x) =
          ∫ t in (0 : ℝ)..1, star ((w t : ℂ) * (reducedDataState F R u ω t).m y x) := by
        simpa [Complex.star_def] using
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint).symm
      change star (∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m y x) =
        ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m x y
      rw [hconj]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      have hH : star ((reducedDataState F R u ω t).m y x) = (reducedDataState F R u ω t).m x y := by
        have h := congrFun₂ (reducedDataState F R u ω t).M.H.eq x y
        rw [Matrix.conjTranspose_apply] at h
        exact h
      rw [← Complex.star_def, hH]
    · intro v
      have hint_xy : ∀ x y : d, IntervalIntegrable
          (fun t => star (v x) * ((w t : ℂ) * (reducedDataState F R u ω t).m x y * v y)) volume 0 1 := fun x y => by
        have h1 : IntervalIntegrable (fun t => (w t : ℂ) * (reducedDataState F R u ω t).m x y) volume 0 1 :=
          (intervalIntegrable_ofReal_local hw_int).mul_continuousOn
            (continuous_reducedDataState_entry F R u ω x y).continuousOn
        exact (h1.mul_const (v y)).const_mul (star (v x))
      have hquad : star v ⬝ᵥ
          ((Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m x y) *ᵥ v) =
          ∫ t in (0 : ℝ)..1, (w t : ℂ) * (star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
        calc ∑ x : d, star (v x) * ∑ y : d,
              (∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m x y) * v y
            = ∑ x : d, ∑ y : d, ∫ t in (0 : ℝ)..1,
                star (v x) * ((w t : ℂ) * (reducedDataState F R u ω t).m x y * v y) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
          _ = ∑ x : d, ∫ t in (0 : ℝ)..1, ∑ y : d,
                star (v x) * ((w t : ℂ) * (reducedDataState F R u ω t).m x y * v y) := by
              refine Finset.sum_congr rfl fun x _ =>
                (intervalIntegral.integral_finsetSum (fun y _ => hint_xy x y)).symm
          _ = ∫ t in (0 : ℝ)..1, ∑ x : d, ∑ y : d,
                star (v x) * ((w t : ℂ) * (reducedDataState F R u ω t).m x y * v y) :=
              (intervalIntegral.integral_finsetSum (fun x _ =>
                intervalIntegrable_finset_sum_fun Finset.univ _ fun y _ => hint_xy x y)).symm
          _ = ∫ t in (0 : ℝ)..1, (w t : ℂ) *
                ∑ x : d, star (v x) * ∑ y : d, (reducedDataState F R u ω t).m x y * v y := by
              refine intervalIntegral.integral_congr fun t _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
      change 0 ≤ star v ⬝ᵥ
          ((Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m x y) *ᵥ v)
      rw [hquad, Complex.nonneg_iff]
      have hint_q : IntervalIntegrable
          (fun t => (w t : ℂ) * (star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v))) volume 0 1 := by
        have hcont : Continuous (fun t => star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v)) := by
          simp only [dotProduct, Matrix.mulVec]
          exact continuous_finsetSum _ fun x _ => continuous_const.mul
            (continuous_finsetSum _ fun y _ => (continuous_reducedDataState_entry F R u ω x y).mul continuous_const)
        exact (intervalIntegrable_ofReal_local hw_int).mul_continuousOn hcont.continuousOn
      have hre : (∫ t in (0 : ℝ)..1, (w t : ℂ) * (star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v))).re =
          ∫ t in (0 : ℝ)..1, w t * (star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v)).re := by
        change Complex.reCLM (∫ t in (0 : ℝ)..1, (w t : ℂ) * (star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v))) = _
        rw [← Complex.reCLM.intervalIntegral_comp_comm hint_q]
        refine intervalIntegral.integral_congr fun t _ => by simp
      have him : (∫ t in (0 : ℝ)..1, (w t : ℂ) * (star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v))).im =
          ∫ t in (0 : ℝ)..1, w t * (star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v)).im := by
        change Complex.imCLM (∫ t in (0 : ℝ)..1, (w t : ℂ) * (star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v))) = _
        rw [← Complex.imCLM.intervalIntegral_comp_comm hint_q]
        refine intervalIntegral.integral_congr fun t _ => by simp
      refine ⟨?_, ?_⟩
      · rw [hre]
        exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
          mul_nonneg (hw_nn t ht)
            (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
              (HermitianMat.zero_le_iff.mp (reducedDataState F R u ω t).nonneg)).2 v)).1
      · rw [him]
        have h0 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            w t * (star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v)).im = 0 := fun t _ => by
          have him0 : (0 : ℝ) = (star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v)).im :=
            (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
              (HermitianMat.zero_le_iff.mp (reducedDataState F R u ω t).nonneg)).2 v)).2
          rw [← him0, mul_zero]
        rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  tr := by
    have hint_xx : ∀ x : d, IntervalIntegrable
        (fun t => (w t : ℂ) * (reducedDataState F R u ω t).m x x) volume 0 1 := fun x =>
      (intervalIntegrable_ofReal_local hw_int).mul_continuousOn
        (continuous_reducedDataState_entry F R u ω x x).continuousOn
    have htr_c : (Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m x y).trace =
        ∫ t in (0 : ℝ)..1, (w t : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      rw [← intervalIntegral.integral_finsetSum (fun x _ => hint_xx x)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← Finset.mul_sum]
      have h1 : (reducedDataState F R u ω t).m.trace = 1 := by
        have him : (reducedDataState F R u ω t).m.trace.im = 0 := by
          have h := congrArg Complex.im (Matrix.trace_conjTranspose (reducedDataState F R u ω t).m)
          have hH : (reducedDataState F R u ω t).mᴴ = (reducedDataState F R u ω t).m :=
            (reducedDataState F R u ω t).M.H.eq
          rw [hH] at h
          simp only [Complex.star_def, Complex.conj_im] at h; linarith
        exact Complex.ext (reducedDataState F R u ω t).tr him
      change (w t : ℂ) * (reducedDataState F R u ω t).m.trace = _
      rw [h1, mul_one]
    change (Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m x y).trace.re = 1
    rw [htr_c]
    change Complex.reCLM (∫ t in (0 : ℝ)..1, (w t : ℂ)) = 1
    rw [← Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_ofReal_local hw_int)]
    simpa using hw_sum

lemma weightedReplayState_exp_val {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (w : ℝ → ℝ)
    (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_int : IntervalIntegrable w volume 0 1)
    (hw_sum : ∫ t in (0 : ℝ)..1, w t = 1)
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (B : HermitianMat d ℂ) :
    (weightedReplayState w hw_nn hw_int hw_sum F R u ω).exp_val B =
      ∫ t in (0 : ℝ)..1, w t * (reducedDataState F R u ω t).exp_val B := by
  have hint_xy : ∀ x y : d, IntervalIntegrable
      (fun t => (w t : ℂ) * (reducedDataState F R u ω t).m x y * B.mat y x) volume 0 1 := fun x y =>
    ((intervalIntegrable_ofReal_local hw_int).mul_continuousOn
      (continuous_reducedDataState_entry F R u ω x y).continuousOn).mul_const (B.mat y x)
  have htr : ((weightedReplayState w hw_nn hw_int hw_sum F R u ω).m * B.mat).trace =
      ∫ t in (0 : ℝ)..1, (w t : ℂ) * ((reducedDataState F R u ω t).m * B.mat).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, weightedReplayState, MState.m]
    calc ∑ x : d, ∑ y : d, (∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m x y) * B.mat y x
        = ∑ x : d, ∑ y : d, ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m x y * B.mat y x := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            (intervalIntegral.integral_mul_const _ _).symm
      _ = ∑ x : d, ∫ t in (0 : ℝ)..1, ∑ y : d, (w t : ℂ) * (reducedDataState F R u ω t).m x y * B.mat y x := by
          refine Finset.sum_congr rfl fun x _ =>
            (intervalIntegral.integral_finsetSum (fun y _ => hint_xy x y)).symm
      _ = ∫ t in (0 : ℝ)..1, ∑ x : d, ∑ y : d, (w t : ℂ) * (reducedDataState F R u ω t).m x y * B.mat y x :=
          (intervalIntegral.integral_finsetSum (fun x _ =>
            intervalIntegrable_finset_sum_fun Finset.univ _ fun y _ => hint_xy x y)).symm
      _ = ∫ t in (0 : ℝ)..1, (w t : ℂ) * ∑ x : d, ∑ y : d, (reducedDataState F R u ω t).m x y * B.mat y x := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  change (((weightedReplayState w hw_nn hw_int hw_sum F R u ω).m * B.mat).trace).re = _
  rw [htr]
  have hint_tr : IntervalIntegrable
      (fun t => (w t : ℂ) * ((reducedDataState F R u ω t).m * B.mat).trace) volume 0 1 := by
    have hcont : Continuous (fun t => ((reducedDataState F R u ω t).m * B.mat).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        (continuous_reducedDataState_entry F R u ω x y).mul continuous_const
    exact (intervalIntegrable_ofReal_local hw_int).mul_continuousOn hcont.continuousOn
  change Complex.reCLM (∫ t in (0 : ℝ)..1, (w t : ℂ) * ((reducedDataState F R u ω t).m * B.mat).trace) = _
  rw [← Complex.reCLM.intervalIntegral_comp_comm hint_tr]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change ((w t : ℂ) * ((reducedDataState F R u ω t).m * B.mat).trace).re =
    w t * ((reducedDataState F R u ω t).m * B.mat).trace.re
  simp

private lemma continuous_heis_im_inner_local {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat (QubitVec M × d) ℂ) (ψ : EuclideanSpace ℂ (QubitVec M × d))
    (X Y : Matrix (QubitVec M × d) (QubitVec M × d) ℂ) :
    Continuous (fun s : ℝ => (vecExpVal ψ (heis H s X * Y)).im) := by
  refine Complex.continuous_im.comp ?_
  simp only [vecExpVal, dotProduct, Matrix.mulVec, Matrix.mul_apply]
  refine continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_finsetSum _ fun q _ =>
    (continuous_finsetSum _ fun r _ =>
      ((continuous_apply r).comp ((continuous_apply p).comp (continuous_heis H X))).mul continuous_const).mul
      continuous_const)

private lemma field_pure_int_local {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (A : Fin M → HermitianMat d ℂ) (u : ℝ) (φ : Ket d) (t : ℝ) :
    (reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F =
      2 * u ^ 2 * ∫ s in (0 : ℝ)..t,
        ∑ i : Fin M,
          (vecExpVal (WithLp.toLp 2 (ketPlusAll M ⊗ᵠ φ).vec)
            (heis (weakMeasH F A u) s (probeX M i ⊗ₖ (A i).mat) *
              heis (weakMeasH F A u) t ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ (A i).mat))).im := by
  let H := weakMeasH F A u
  let ψ : EuclideanSpace ℂ (QubitVec M × d) := WithLp.toLp 2 (ketPlusAll M ⊗ᵠ φ).vec
  let I_M : Matrix (QubitVec M) (QubitVec M) ℂ := 1
  let I_d : Matrix d d ℂ := 1
  have hH_const : heis H t H.mat = H.mat := by
    have hu : (unitaryEvol H t)ᴴ * unitaryEvol H t = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary H t)
    unfold heis
    rw [Matrix.mul_assoc, ← unitaryEvol_comm_H H t, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hZ_heis : ∀ i : Fin M, heis H t (probeZ M i ⊗ₖ I_d) = probeZ M i ⊗ₖ I_d := by
    intro i; unfold heis
    have hu : (unitaryEvol H t)ᴴ * unitaryEvol H t = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary H t)
    have hUZ : unitaryEvol H t * (probeZ M i ⊗ₖ I_d) = (probeZ M i ⊗ₖ I_d) * unitaryEvol H t := by
      have hU := unitaryEvol_blockDiag (branchH F A u) t
      change unitaryEvol H t = _ at hU
      rw [hU]; ext ⟨z₁, x⟩ ⟨z₂, y⟩
      simp only [I_d, blockDiag, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
        probeZ_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single z₁, Finset.sum_eq_single z₂]
      · by_cases hz : z₁ = z₂
        · subst hz
          rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro k _ hkx; simp [Ne.symm hkx]
          · simp
          · intro k _ hky; simp [hky]
          · simp
        · simp [hz]
      · intro z' _ hz'; refine Finset.sum_eq_zero fun k _ => by simp [hz']
      · simp
      · intro z' _ hz'; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hz']
      · simp
    rw [Matrix.mul_assoc, ← hUZ, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hrel : ∀ i : Fin M,
      (probeZ M i ⊗ₖ I_d) *ᵥ ψ.ofLp = Complex.I • ((probeY M i ⊗ₖ I_d) *ᵥ ψ.ofLp) := by
    intro i; ext ⟨z, x⟩
    have hvec : ∀ a' : QubitVec M, ∀ b' : d,
        ψ.ofLp (a', b') = (ketPlusAll M).vec a' * φ.vec b' := fun _ _ => rfl
    simp only [I_d, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul, hvec]
    have hinner : ∀ (P : Matrix (QubitVec M) (QubitVec M) ℂ) (a' : QubitVec M),
        ∑ b' : d, (P z a' * (if x = b' then 1 else 0)) * ((ketPlusAll M).vec a' * φ.vec b') =
          P z a' * (ketPlusAll M).vec a' * φ.vec x := fun P a' => by
      rw [Finset.sum_eq_single x]
      · simp [mul_assoc]
      · intro b' _ hbx; simp [Ne.symm hbx]
      · simp
    simp_rw [hinner, ← Finset.sum_mul, ← mul_assoc]
    have hZ := congrFun (probeZ_mulVec_ketPlusAll M i) z
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hZ
    rw [hZ]
  have hcov : ∀ (i : Fin M) (r : ℝ),
      (vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H r (I_M ⊗ₖ (A i).mat))).re =
      -2 * u * ∫ s in (0 : ℝ)..r,
        (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H r (I_M ⊗ₖ (A i).mat))).im := by
    intro i r
    have hZH : (probeZ M i ⊗ₖ I_d).IsHermitian := by
      show (probeZ M i ⊗ₖ I_d)ᴴ = probeZ M i ⊗ₖ I_d
      rw [Matrix.conjTranspose_kronecker, show I_dᴴ = I_d from Matrix.conjTranspose_one]
      exact congrArg (fun X => X ⊗ₖ I_d) (pauliMat_hermitian _)
    have hYH : (probeY M i ⊗ₖ I_d).IsHermitian := by
      show (probeY M i ⊗ₖ I_d)ᴴ = probeY M i ⊗ₖ I_d
      rw [Matrix.conjTranspose_kronecker, show I_dᴴ = I_d from Matrix.conjTranspose_one]
      exact congrArg (fun X => X ⊗ₖ I_d) (pauliMat_hermitian _)
    have hAH : (I_M ⊗ₖ (A i).mat).IsHermitian := by
      show (I_M ⊗ₖ (A i).mat)ᴴ = I_M ⊗ₖ (A i).mat
      rw [Matrix.conjTranspose_kronecker, show I_Mᴴ = I_M from Matrix.conjTranspose_one, (A i).H]
    have hcommYA : (probeY M i ⊗ₖ I_d) * (I_M ⊗ₖ (A i).mat) =
        (I_M ⊗ₖ (A i).mat) * (probeY M i ⊗ₖ I_d) := by
      simp [I_M, I_d, ← Matrix.mul_kronecker_mul]
    have hc := cov_identity_conserve H ψ hZH hYH hAH (hrel i) hcommYA r
    rw [hc.1, hc.2]
    have hpull : ∀ s : ℝ,
        Complex.I • (H.mat * heis H s (probeY M i ⊗ₖ I_d) -
          heis H s (probeY M i ⊗ₖ I_d) * H.mat) =
        ((2 * u : ℝ) : ℂ) • heis H s (probeX M i ⊗ₖ (A i).mat) := fun s => by
      rw [heis_comm_H, weakMeasH_comm_probeY]; unfold heis
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hcongr : ∀ s : ℝ,
        (vecExpVal ψ ((Complex.I • (H.mat * heis H s (probeY M i ⊗ₖ I_d) -
          heis H s (probeY M i ⊗ₖ I_d) * H.mat)) *
          heis H r (I_M ⊗ₖ (A i).mat))).im =
        (2 * u) * (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) *
          heis H r (I_M ⊗ₖ (A i).mat))).im := fun s => by
      rw [hpull s, Matrix.smul_mul, vecExpVal_smul, Complex.im_ofReal_mul]
    simp_rw [hcongr]; rw [intervalIntegral.integral_const_mul]; ring
  have hF_diff :
      (reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F =
      -u * ∑ i : Fin M,
        (vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat))).re := by
    have hFt : (reducedDataState F A u (MState.pure φ) t).exp_val F =
        (vecExpVal ψ (heis H t (I_M ⊗ₖ F.mat))).re := by
      rw [← weakMeasState_exp_val_data]; unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]; rfl
    have hF0 : (MState.pure φ).exp_val F = (vecExpVal ψ (I_M ⊗ₖ F.mat)).re := by
      have h0 := (weakMeasState_exp_val_data F A u (MState.pure φ) 0 F).symm
      have hred0 : reducedDataState F A u (MState.pure φ) 0 = MState.pure φ := by
        apply MState.ext_m; rw [reducedDataState_eq_avg]
        simp only [unitaryEvol_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin]
        have h2 : (((1 : ℝ) / (2 ^ M : ℝ) : ℂ) * ((2 : ℂ) ^ M)) = 1 := by
          have h2pos : (2 : ℝ) ^ M ≠ 0 := by positivity
          exact_mod_cast (one_div_mul_cancel h2pos)
        ext x y; rw [Matrix.smul_apply, Matrix.smul_apply]
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← mul_assoc, h2, one_mul]
      rw [← hred0, h0]; unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]; simp [ψ, I_M]
    have hE := congrArg (fun M => (vecExpVal ψ M).re) hH_const
    have hH_split : H.mat = I_M ⊗ₖ F.mat +
        ∑ i : Fin M, (u : ℂ) • (probeZ M i ⊗ₖ (A i).mat) := weakMeasH_eq_sum F A u
    have hheis_H : heis H t H.mat = heis H t (I_M ⊗ₖ F.mat) +
        ∑ i : Fin M, (u : ℂ) • ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat)) := by
      rw [hH_split]; unfold heis
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Finset.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_; congr 1
      have hprod : probeZ M i ⊗ₖ (A i).mat = (probeZ M i ⊗ₖ I_d) * (I_M ⊗ₖ (A i).mat) := by
        simp [I_M, I_d, ← Matrix.mul_kronecker_mul]
      rw [hprod]
      have hu : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H t)
      calc (unitaryEvol H t)ᴴ * ((probeZ M i ⊗ₖ I_d) * (I_M ⊗ₖ (A i).mat)) * unitaryEvol H t
          = ((unitaryEvol H t)ᴴ * (probeZ M i ⊗ₖ I_d) * unitaryEvol H t) *
            ((unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i).mat) * unitaryEvol H t) := by
            symm; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (unitaryEvol H t) (unitaryEvol H t)ᴴ, hu, Matrix.one_mul]
        _ = (probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat) := by
            change heis H t (probeZ M i ⊗ₖ I_d) * _ = _; rw [hZ_heis i]; rfl
    have hE_lhs : (vecExpVal ψ (heis H t H.mat)).re =
        (vecExpVal ψ (heis H t (I_M ⊗ₖ F.mat))).re +
        u * ∑ i : Fin M, (vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat))).re := by
      rw [hheis_H, vecExpVal_add, Complex.add_re]; congr 1
      have hsum_v : vecExpVal ψ (∑ i : Fin M, (u : ℂ) • ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat))) =
          ∑ i : Fin M, (u : ℂ) * vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat)) := by
        simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hsum_v, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Complex.re_ofReal_mul u _
    have hE_rhs : (vecExpVal ψ H.mat).re = (vecExpVal ψ (I_M ⊗ₖ F.mat)).re := by
      rw [hH_split, vecExpVal_add, Complex.add_re]
      have hsum0 : (vecExpVal ψ (∑ i : Fin M, (u : ℂ) • (probeZ M i ⊗ₖ (A i).mat))).re = 0 := by
        have hsum_v : vecExpVal ψ (∑ i : Fin M, (u : ℂ) • (probeZ M i ⊗ₖ (A i).mat)) =
            ∑ i : Fin M, (u : ℂ) * vecExpVal ψ (probeZ M i ⊗ₖ (A i).mat) := by
          simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        rw [hsum_v, Complex.re_sum]; refine Finset.sum_eq_zero fun i _ => ?_
        rw [Complex.re_ofReal_mul]
        have hprod : probeZ M i ⊗ₖ (A i).mat = (probeZ M i ⊗ₖ I_d) * heis H 0 (I_M ⊗ₖ (A i).mat) := by
          simp [I_M, I_d, heis_zero, ← Matrix.mul_kronecker_mul]
        rw [hprod, hcov i 0]; simp
      rw [hsum0, add_zero]
    rw [hFt, hF0]; linarith [hE, hE_lhs, hE_rhs]
  have hcont_im : ∀ i : Fin M, Continuous (fun s : ℝ =>
      (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im) :=
    fun i => continuous_heis_im_inner_local H ψ (probeX M i ⊗ₖ (A i).mat) (heis H t (I_M ⊗ₖ (A i).mat))
  rw [hF_diff]; simp_rw [hcov _ t, ← Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont_im i).intervalIntegrable 0 t)]; ring

private lemma field_pure_pt_local {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (A : Fin M → HermitianMat d ℂ) (u : ℝ) (φ : Ket d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F| ≤
      2 * u ^ 2 *
        (Real.sqrt (∑ i : Fin M, (reducedDataState F A u (MState.pure φ) t).exp_val (A i ^ 2)) *
          ∫ s in (0 : ℝ)..t,
            Real.sqrt (∑ i : Fin M, (reducedDataState F A u (MState.pure φ) s).exp_val (A i ^ 2))) := by
  let H := weakMeasH F A u
  let ψ : EuclideanSpace ℂ (QubitVec M × d) := WithLp.toLp 2 (ketPlusAll M ⊗ᵠ φ).vec
  let I_M : Matrix (QubitVec M) (QubitVec M) ℂ := 1
  let a : ℝ → ℝ := fun r =>
    Real.sqrt (∑ i : Fin M, (reducedDataState F A u (MState.pure φ) r).exp_val (A i ^ 2))
  have ha_cont : Continuous a := by
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
    change Continuous (fun r => Complex.re (((reducedDataState F A u (MState.pure φ) r).m * (A i ^ 2).mat).trace))
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      (continuous_reducedDataState_entry F A u (MState.pure φ) x y).mul continuous_const
  have hcont_im : ∀ i : Fin M, Continuous (fun s : ℝ =>
      (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im) :=
    fun i => continuous_heis_im_inner_local H ψ (probeX M i ⊗ₖ (A i).mat) (heis H t (I_M ⊗ₖ (A i).mat))
  have hF_int := field_pure_int_local F A u φ t
  have hintegrand : ∀ s : ℝ,
      |∑ i : Fin M,
        (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| ≤
      a s * a t := fun s => by
    let uvec : Fin M → EuclideanSpace ℂ (QubitVec M × d) := fun i =>
      WithLp.toLp 2 (heis H s (probeX M i ⊗ₖ (A i).mat) *ᵥ ψ.ofLp)
    let vvec : Fin M → EuclideanSpace ℂ (QubitVec M × d) := fun i =>
      WithLp.toLp 2 (heis H t (I_M ⊗ₖ (A i).mat) *ᵥ ψ.ofLp)
    have hu_sq : ∀ i : Fin M, ‖uvec i‖ ^ 2 = (reducedDataState F A u (MState.pure φ) s).exp_val (A i ^ 2) := fun i => by
      have hv := vecExpVal_conjTranspose_mul_self ψ (heis H s (probeX M i ⊗ₖ (A i).mat))
      have hX2 : probeX M i * probeX M i = 1 := pauliMat_sq_one _
      have hXH : (probeX M i)ᴴ = probeX M i := pauliMat_hermitian _
      have hsq : (heis H s (probeX M i ⊗ₖ (A i).mat))ᴴ * heis H s (probeX M i ⊗ₖ (A i).mat) =
          heis H s (I_M ⊗ₖ (A i ^ 2).mat) := by
        unfold heis
        have hu1 : unitaryEvol H s * (unitaryEvol H s)ᴴ = 1 :=
          (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H s)
        calc ((unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (A i).mat) * unitaryEvol H s)ᴴ *
              ((unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (A i).mat) * unitaryEvol H s)
            = (unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (A i).mat)ᴴ * (unitaryEvol H s * (unitaryEvol H s)ᴴ) *
              (probeX M i ⊗ₖ (A i).mat) * unitaryEvol H s := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = (unitaryEvol H s)ᴴ * ((probeX M i ⊗ₖ (A i).mat)ᴴ * (probeX M i ⊗ₖ (A i).mat)) * unitaryEvol H s := by
              rw [hu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (unitaryEvol H s)ᴴ * (I_M ⊗ₖ (A i ^ 2).mat) * unitaryEvol H s := by
              rw [Matrix.conjTranspose_kronecker, hXH, (A i).H, ← Matrix.mul_kronecker_mul,
                hX2, HermitianMat.mat_pow, sq]
      rw [hsq] at hv
      have hre := congrArg Complex.re hv; simp only [Complex.ofReal_re] at hre
      rw [← hre, ← weakMeasState_exp_val_data]; unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]; rfl
    have hv_sq : ∀ i : Fin M, ‖vvec i‖ ^ 2 = (reducedDataState F A u (MState.pure φ) t).exp_val (A i ^ 2) := fun i => by
      have hv := vecExpVal_conjTranspose_mul_self ψ (heis H t (I_M ⊗ₖ (A i).mat))
      have hsq : (heis H t (I_M ⊗ₖ (A i).mat))ᴴ * heis H t (I_M ⊗ₖ (A i).mat) =
          heis H t (I_M ⊗ₖ (A i ^ 2).mat) := by
        unfold heis
        have hu1 : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 :=
          (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H t)
        calc ((unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i).mat) * unitaryEvol H t)ᴴ *
              ((unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i).mat) * unitaryEvol H t)
            = (unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i).mat)ᴴ * (unitaryEvol H t * (unitaryEvol H t)ᴴ) *
              (I_M ⊗ₖ (A i).mat) * unitaryEvol H t := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = (unitaryEvol H t)ᴴ * ((I_M ⊗ₖ (A i).mat)ᴴ * (I_M ⊗ₖ (A i).mat)) * unitaryEvol H t := by
              rw [hu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i ^ 2).mat) * unitaryEvol H t := by
              rw [Matrix.conjTranspose_kronecker, show I_Mᴴ = I_M from Matrix.conjTranspose_one, (A i).H,
                ← Matrix.mul_kronecker_mul, Matrix.one_mul, HermitianMat.mat_pow, sq]
      rw [hsq] at hv
      have hre := congrArg Complex.re hv; simp only [Complex.ofReal_re] at hre
      rw [← hre, ← weakMeasState_exp_val_data]; unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]; rfl
    have hterm : ∀ i : Fin M,
        |(vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| ≤
        ‖uvec i‖ * ‖vvec i‖ := fun i => by
      have hH_u : (heis H s (probeX M i ⊗ₖ (A i).mat))ᴴ = heis H s (probeX M i ⊗ₖ (A i).mat) := by
        have hXH : (probeX M i)ᴴ = probeX M i := pauliMat_hermitian _
        unfold heis
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_kronecker, hXH, (A i).H, Matrix.mul_assoc]
      have hinner : vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat)) =
          inner ℂ (uvec i) (vvec i) := by
        rw [vecExpVal_mul, hH_u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hinner]
      exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
    calc |∑ i : Fin M, (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im|
        ≤ ∑ i : Fin M, |(vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin M, ‖uvec i‖ * ‖vvec i‖ := Finset.sum_le_sum fun i _ => hterm i
      _ ≤ Real.sqrt (∑ i : Fin M, ‖uvec i‖ ^ 2) * Real.sqrt (∑ i : Fin M, ‖vvec i‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = a s * a t := by simp_rw [hu_sq, hv_sq]; rfl
  rw [hF_int, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * u ^ 2)]
  have habs_int :
      |∫ s in (0 : ℝ)..t, ∑ i : Fin M,
        (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| ≤
      ∫ s in (0 : ℝ)..t, |∑ i : Fin M,
        (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm ht.1
      (f := fun s => ∑ i : Fin M, (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (((continuous_finsetSum _ fun i _ => hcont_im i).abs).intervalIntegrable 0 t)
    ((ha_cont.mul continuous_const).intervalIntegrable 0 t)
    (fun s _ => hintegrand s)
  simp only [Pi.mul_apply] at hmono
  have hmul_out : ∫ s in (0 : ℝ)..t, a s * a t = a t * ∫ s in (0 : ℝ)..t, a s := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
  rw [hmul_out] at hmono
  nlinarith [habs_int, hmono, show (0 : ℝ) ≤ 2 * u ^ 2 by positivity]

private lemma unitaryEvol_add_smul_one_local {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (c t : ℝ) :
    unitaryEvol (H + c • (1 : HermitianMat d ℂ)) t =
      Complex.exp ((-Complex.I) * (c * t : ℂ)) • unitaryEvol H t := by
  let Hc : HermitianMat d ℂ := H + c • (1 : HermitianMat d ℂ)
  let g : ℝ → Matrix d d ℂ := fun s =>
    unitaryEvol H (-s) * (Complex.exp (Complex.I * (c * s : ℂ)) • unitaryEvol Hc s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => unitaryEvol H (-r))
        (Complex.I • (unitaryEvol H (-s) * H.mat)) s := by
      have hd := (hasDerivAt_unitaryEvol H (-s)).scomp s (hasDerivAt_neg s)
      refine hd.congr_deriv ?_
      have hcomm : H.mat * unitaryEvol H (-s) = unitaryEvol H (-s) * H.mat :=
        (unitaryEvol_comm_H H (-s)).symm
      rw [Matrix.smul_mul, hcomm]; simp
    have h2_exp : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (c * r : ℂ)))
        ((Complex.I * (c : ℂ)) * Complex.exp (Complex.I * (c * s : ℂ))) s := by
      have harg : HasDerivAt (fun r : ℝ => Complex.I * ((c : ℂ) * (r : ℂ))) (Complex.I * (c : ℂ)) s := by
        have h1' : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
        simpa [mul_assoc] using (h1'.const_mul (Complex.I * (c : ℂ)))
      have he := (Complex.hasDerivAt_exp _).comp s harg
      refine he.congr_deriv ?_; ring
    have h2_u : HasDerivAt (fun r : ℝ => unitaryEvol Hc r)
        ((-Complex.I) • (Hc.mat * unitaryEvol Hc s)) s := by
      simpa [Matrix.smul_mul] using hasDerivAt_unitaryEvol Hc s
    have hprod := h1.mul (h2_exp.smul h2_u)
    refine hprod.congr_deriv ?_
    have hHc : Hc.mat = H.mat + (c : ℂ) • (1 : Matrix d d ℂ) := by
      dsimp only [Hc]; rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one]
      ext a b; simp [Complex.real_smul]
    change Complex.I • (unitaryEvol H (-s) * H.mat) *
        (Complex.exp (Complex.I * (c * s : ℂ)) • unitaryEvol Hc s) +
      unitaryEvol H (-s) *
        (Complex.exp (Complex.I * (c * s : ℂ)) • ((-Complex.I) • (Hc.mat * unitaryEvol Hc s)) +
         (Complex.I * (c : ℂ) * Complex.exp (Complex.I * (c * s : ℂ))) • unitaryEvol Hc s) = 0
    rw [hHc, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_add, smul_add,
      Matrix.mul_add, Matrix.mul_add]
    simp_rw [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    have hcoef1 : Complex.I * Complex.exp (Complex.I * (c * s : ℂ)) =
        -(Complex.exp (Complex.I * (c * s : ℂ)) * (-Complex.I)) := by ring
    have hcoef2 : Complex.I * (c : ℂ) * Complex.exp (Complex.I * (c * s : ℂ)) =
        -(Complex.exp (Complex.I * (c * s : ℂ)) * ((-Complex.I) * (c : ℂ))) := by ring
    rw [hcoef1, hcoef2, neg_smul, neg_smul]
    abel
  have hconst := is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
    (fun s => (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 1 := by simp [g, unitaryEvol_zero]
  rw [hg0] at hconst
  have hmul := congrArg (fun M => Complex.exp ((-Complex.I) * (c * t : ℂ)) • (unitaryEvol H t * M)) hconst
  dsimp only [g] at hmul
  rw [Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← unitaryEvol_add,
    add_neg_cancel, unitaryEvol_zero, Matrix.one_mul, ← Complex.exp_add, Matrix.mul_one] at hmul
  have hcancel : (-Complex.I) * (c * t : ℂ) + Complex.I * (c * t : ℂ) = 0 := by ring
  rw [hcancel, Complex.exp_zero, one_smul] at hmul
  exact hmul

private lemma branchH_shift_eq_local {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (m : Fin M → ℝ) (z : QubitVec M) :
    branchH F (fun i => R i - m i • (1 : HermitianMat d ℂ)) u z =
      branchH F R u z + (-(u * ∑ i : Fin M, qubitSign (z i) * m i)) • (1 : HermitianMat d ℂ) := by
  unfold branchH
  have hsum : ∑ i : Fin M, (u * qubitSign (z i)) • (R i - m i • (1 : HermitianMat d ℂ)) =
      (∑ i : Fin M, (u * qubitSign (z i)) • R i) -
        (u * ∑ i : Fin M, qubitSign (z i) * m i) • (1 : HermitianMat d ℂ) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, smul_smul]
    rw [← Finset.sum_smul]
    congr 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, neg_smul]
  abel

private lemma reducedDataState_shift_invariance_local {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) (ω : MState d)
    (m : Fin M → ℝ) (t : ℝ) :
    reducedDataState F (fun i => R i - m i • (1 : HermitianMat d ℂ)) u ω t =
      reducedDataState F R u ω t := by
  apply MState.ext_m
  rw [reducedDataState_eq_avg, reducedDataState_eq_avg]
  refine congrArg ((((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) • ·) (Finset.sum_congr rfl fun z _ => ?_)
  let c : ℝ := u * ∑ i : Fin M, qubitSign (z i) * m i
  rw [branchH_shift_eq_local F R u m z, unitaryEvol_add_smul_one_local, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hphase : star (Complex.exp ((-Complex.I) * (((-c : ℝ) : ℂ) * (t : ℂ)))) *
      Complex.exp ((-Complex.I) * (((-c : ℝ) : ℂ) * (t : ℂ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    have harg : (starRingEnd ℂ) ((-Complex.I) * (((-c : ℝ) : ℂ) * (t : ℂ))) =
        -((-Complex.I) * (((-c : ℝ) : ℂ) * (t : ℂ))) := by
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [harg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  change (star (Complex.exp ((-Complex.I) * (((-c : ℝ) : ℂ) * (t : ℂ)))) *
      Complex.exp ((-Complex.I) * (((-c : ℝ) : ℂ) * (t : ℂ)))) • _ = _
  rw [hphase, one_smul]

private lemma weightedReplayState_field_pure {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (w : ℝ → ℝ)
    (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_int : IntervalIntegrable w volume 0 1)
    (hw_sum : ∫ t in (0 : ℝ)..1, w t = 1)
    (hwork : ∀ a : ℝ → ℝ, ContinuousOn a (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a t) →
      2 * ∫ t in (0 : ℝ)..1, w t * a t * (∫ s in (0 : ℝ)..t, a s) ≤
        ∫ t in (0 : ℝ)..1, w t * a t ^ 2)
    (F : HermitianMat d ℂ) (A : Fin M → HermitianMat d ℂ) (u : ℝ) (φ : Ket d) :
    |(weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure φ)).exp_val F - (MState.pure φ).exp_val F| ≤
      u ^ 2 * ∑ i : Fin M, (weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure φ)).exp_val (A i ^ 2) := by
  let a : ℝ → ℝ := fun r =>
    Real.sqrt (∑ i : Fin M, (reducedDataState F A u (MState.pure φ) r).exp_val (A i ^ 2))
  have ha_sq_nn : ∀ r : ℝ,
      0 ≤ ∑ i : Fin M, (reducedDataState F A u (MState.pure φ) r).exp_val (A i ^ 2) := fun r =>
    Finset.sum_nonneg fun i _ => MState.exp_val_nonneg _ (by
      rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
      nth_rw 1 [← (A i).H]; exact Matrix.posSemidef_conjTranspose_mul_self _)
  have ha_cont : Continuous a := by
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
    change Continuous (fun r => (((reducedDataState F A u (MState.pure φ) r).m * (A i ^ 2).mat).trace).re)
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      (continuous_reducedDataState_entry F A u (MState.pure φ) x y).mul continuous_const
  have hcont_F0 : Continuous (fun t : ℝ => (reducedDataState F A u (MState.pure φ) t).exp_val F) := by
    change Continuous (fun t => (((reducedDataState F A u (MState.pure φ) t).m * F.mat).trace).re)
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      (continuous_reducedDataState_entry F A u (MState.pure φ) x y).mul continuous_const
  have hdiff_rep :
      (weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure φ)).exp_val F - (MState.pure φ).exp_val F =
      ∫ t in (0 : ℝ)..1,
        w t * ((reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F) := by
    rw [weightedReplayState_exp_val]
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (hw_int.mul_continuousOn hcont_F0.continuousOn)
      (hw_int.mul_const _), intervalIntegral.integral_mul_const, hw_sum, one_mul]
  have hA_cont : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, a s) :=
    intervalIntegral.continuous_primitive (fun a' b' => ha_cont.intervalIntegrable a' b') 0
  rw [hdiff_rep]
  have habs_int :
      |∫ t in (0 : ℝ)..1, w t * ((reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F)| ≤
      ∫ t in (0 : ℝ)..1, |w t * ((reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F)| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm zero_le_one
      (f := fun t => w t * ((reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F))
  have hint_lhs : IntervalIntegrable
      (fun t => |w t * ((reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F)|) volume 0 1 :=
    (hw_int.mul_continuousOn (hcont_F0.sub continuous_const).continuousOn).abs
  have hint_rhs : IntervalIntegrable
      (fun t => (2 * u ^ 2) * (w t * a t * ∫ s in (0 : ℝ)..t, a s)) volume 0 1 := by
    have h1 : IntervalIntegrable (fun t => w t * (a t * ∫ s in (0 : ℝ)..t, a s)) volume 0 1 :=
      hw_int.mul_continuousOn (ha_cont.mul hA_cont).continuousOn
    have h2 : IntervalIntegrable (fun t => (2 * u ^ 2) * (w t * (a t * ∫ s in (0 : ℝ)..t, a s))) volume 0 1 :=
      h1.const_mul (2 * u ^ 2)
    exact h2.congr (fun t _ => by ring)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hint_lhs hint_rhs
    fun t ht => by
      rw [abs_mul, abs_of_nonneg (hw_nn t ht)]
      have hpt := field_pure_pt_local F A u φ ht
      calc w t * |(reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F|
          ≤ w t * (2 * u ^ 2 * (a t * ∫ s in (0 : ℝ)..t, a s)) :=
            mul_le_mul_of_nonneg_left hpt (hw_nn t ht)
        _ = (2 * u ^ 2) * (w t * a t * ∫ s in (0 : ℝ)..t, a s) := by ring
  rw [intervalIntegral.integral_const_mul] at hmono
  have hstop := hwork a ha_cont.continuousOn (fun t _ => Real.sqrt_nonneg _)
  have ha_sq_int : ∫ t in (0 : ℝ)..1, w t * a t ^ 2 =
      ∑ i : Fin M, (weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure φ)).exp_val (A i ^ 2) := by
    simp_rw [weightedReplayState_exp_val]
    have hint_i : ∀ i : Fin M, IntervalIntegrable
        (fun t => w t * (reducedDataState F A u (MState.pure φ) t).exp_val (A i ^ 2)) volume 0 1 := fun i => by
      have hc : Continuous (fun t => (reducedDataState F A u (MState.pure φ) t).exp_val (A i ^ 2)) := by
        change Continuous (fun t => (((reducedDataState F A u (MState.pure φ) t).m * (A i ^ 2).mat).trace).re)
        refine Complex.continuous_re.comp ?_
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
          (continuous_reducedDataState_entry F A u (MState.pure φ) x y).mul continuous_const
      exact hw_int.mul_continuousOn hc.continuousOn
    rw [← intervalIntegral.integral_finsetSum (fun i _ => hint_i i)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Real.sq_sqrt (ha_sq_nn t), Finset.mul_sum]
  have hbound : 2 * u ^ 2 * ∫ t in (0 : ℝ)..1, w t * a t * ∫ s in (0 : ℝ)..t, a s ≤
      u ^ 2 * ∫ t in (0 : ℝ)..1, w t * a t ^ 2 := by
    nlinarith [hstop, sq_nonneg u]
  rw [ha_sq_int] at hbound
  linarith [habs_int, hmono, hbound]

private lemma weightedReplayState_field_of_work {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (w : ℝ → ℝ)
    (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_int : IntervalIntegrable w volume 0 1)
    (hw_sum : ∫ t in (0 : ℝ)..1, w t = 1)
    (hwork : ∀ a : ℝ → ℝ, ContinuousOn a (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a t) →
      2 * ∫ t in (0 : ℝ)..1, w t * a t * (∫ s in (0 : ℝ)..t, a s) ≤
        ∫ t in (0 : ℝ)..1, w t * a t ^ 2)
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) (ω : MState d) :
    |(weightedReplayState w hw_nn hw_int hw_sum F R u ω).exp_val F - ω.exp_val F| ≤
      u ^ 2 * ∑ i : Fin M,
        ((weightedReplayState w hw_nn hw_int hw_sum F R u ω).exp_val (R i ^ 2) -
          ((weightedReplayState w hw_nn hw_int hw_sum F R u ω).exp_val (R i)) ^ 2) := by
  have huncentered : ∀ (A : Fin M → HermitianMat d ℂ),
      |(weightedReplayState w hw_nn hw_int hw_sum F A u ω).exp_val F - ω.exp_val F| ≤
        u ^ 2 * ∑ i : Fin M, (weightedReplayState w hw_nn hw_int hw_sum F A u ω).exp_val (A i ^ 2) := by
    intro A
    obtain ⟨p, φ, hp_nn, _, hω_decomp⟩ := mstate_spectral_decomp ω
    have hlin_exp : ∀ (B : HermitianMat d ℂ),
        (weightedReplayState w hw_nn hw_int hw_sum F A u ω).exp_val B =
          ∑ k : d, p k * (weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure (φ k))).exp_val B := by
      intro B
      simp_rw [weightedReplayState_exp_val]
      have hint_k : ∀ k : d, IntervalIntegrable
          (fun t => p k * (w t * (reducedDataState F A u (MState.pure (φ k)) t).exp_val B)) volume 0 1 := fun k => by
        have hc : Continuous (fun t => (reducedDataState F A u (MState.pure (φ k)) t).exp_val B) := by
          change Continuous (fun t => (((reducedDataState F A u (MState.pure (φ k)) t).m * B.mat).trace).re)
          refine Complex.continuous_re.comp ?_
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
            (continuous_reducedDataState_entry F A u (MState.pure (φ k)) x y).mul continuous_const
        exact (hw_int.mul_continuousOn hc.continuousOn).const_mul (p k)
      have hpull : ∑ k : d, p k * ∫ t in (0 : ℝ)..1, w t * (reducedDataState F A u (MState.pure (φ k)) t).exp_val B =
          ∫ t in (0 : ℝ)..1, ∑ k : d, p k * (w t * (reducedDataState F A u (MState.pure (φ k)) t).exp_val B) := by
        simp_rw [← intervalIntegral.integral_const_mul]
        exact (intervalIntegral.integral_finsetSum (fun k _ => hint_k k)).symm
      rw [hpull]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hlin_t : (reducedDataState F A u ω t).exp_val B =
          ∑ k : d, p k * (reducedDataState F A u (MState.pure (φ k)) t).exp_val B := by
        change ((reducedDataState F A u ω t).m * B.mat).trace.re = _
        rw [reducedDataState_eq_avg, hω_decomp]
        have hmat : (((1 : ℝ) / (2 ^ M : ℝ) : ℂ) •
            ∑ z : QubitVec M, unitaryEvol (branchH F A u z) t *
              (∑ k : d, (p k : ℂ) • (MState.pure (φ k)).m) *
              (unitaryEvol (branchH F A u z) t)ᴴ) * B.mat =
            ∑ k : d, (p k : ℂ) • ((((1 : ℝ) / (2 ^ M : ℝ) : ℂ) •
              ∑ z : QubitVec M, unitaryEvol (branchH F A u z) t * (MState.pure (φ k)).m *
                (unitaryEvol (branchH F A u z) t)ᴴ) * B.mat) := by
          simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.sum_mul, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun z _ => by rw [Matrix.smul_mul, smul_comm]
        rw [hmat, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        congr 1; change _ = ((reducedDataState F A u (MState.pure (φ k)) t).m * B.mat).trace.re
        rw [reducedDataState_eq_avg]
      rw [hlin_t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hω_exp : ω.exp_val F = ∑ k : d, p k * (MState.pure (φ k)).exp_val F := by
      change (ω.m * F.mat).trace.re = _
      rw [hω_decomp, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl
    rw [hlin_exp F, hω_exp, ← Finset.sum_sub_distrib]
    calc |∑ k : d, (p k * (weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure (φ k))).exp_val F -
            p k * (MState.pure (φ k)).exp_val F)|
        ≤ ∑ k : d, |p k * ((weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure (φ k))).exp_val F -
            (MState.pure (φ k)).exp_val F)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => by rw [← mul_sub]))
      _ ≤ ∑ k : d, p k * (u ^ 2 * ∑ i : Fin M,
            (weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure (φ k))).exp_val (A i ^ 2)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hp_nn k)]
          exact mul_le_mul_of_nonneg_left
            (weightedReplayState_field_pure w hw_nn hw_int hw_sum hwork F A u (φ k)) (hp_nn k)
      _ = u ^ 2 * ∑ i : Fin M, (weightedReplayState w hw_nn hw_int hw_sum F A u ω).exp_val (A i ^ 2) := by
          simp_rw [hlin_exp, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  set σ := weightedReplayState w hw_nn hw_int hw_sum F R u ω
  let m : Fin M → ℝ := fun i => σ.exp_val (R i)
  let A : Fin M → HermitianMat d ℂ := fun i => R i - m i • (1 : HermitianMat d ℂ)
  have hshift_state : weightedReplayState w hw_nn hw_int hw_sum F A u ω = σ := by
    apply MState.ext_m; ext x y
    change ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F A u ω t).m x y =
      ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m x y
    exact intervalIntegral.integral_congr fun t _ => by
      rw [reducedDataState_shift_invariance_local F R u ω m t]
  have hbase := huncentered A
  rw [hshift_state] at hbase
  refine hbase.trans (le_of_eq ?_)
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  have hsq : A i ^ 2 = R i ^ 2 - (2 * m i) • R i + (m i ^ 2) • (1 : HermitianMat d ℂ) := by
    apply Subtype.ext
    change (A i ^ 2).mat = (R i ^ 2 - (2 * m i) • R i + (m i ^ 2) • (1 : HermitianMat d ℂ)).mat
    dsimp only [A]
    rw [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_sub,
      HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one,
      HermitianMat.mat_pow, sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    ext a b; simp [Complex.real_smul]; ring
  rw [hsq, MState.exp_val_add, MState.exp_val_sub, MState.exp_val_smul, MState.exp_val_smul,
    MState.exp_val_one]
  dsimp only [m]; ring

/-- **Item 23C (General Nonincreasing Stopping Density Field Conservation, Lemma A.2):**
    For ANY continuous nonnegative nonincreasing density `w` on `[0, 1]` with `∫_0^1 w(t) dt = 1`,
    the weighted replay state `σ_w = ∫_0^1 w(t) ω_t dt` satisfies exact field conservation
    `|Tr((σ_w - ω) F)| ≤ u^2 ∑_i Var_{σ_w}(R_i)`. -/
theorem lem_conservation_general_density {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (w : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Icc 0 1))
    (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_anti : AntitoneOn w (Icc 0 1))
    (hw_sum : ∫ t in (0 : ℝ)..1, w t = 1)
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) (ω : MState d) :
    let σ := weightedReplayState w hw_nn (hw_cont.intervalIntegrable_of_Icc zero_le_one) hw_sum F R u ω
    |σ.exp_val F - ω.exp_val F| ≤
      u ^ 2 * ∑ i : Fin M, (σ.exp_val (R i ^ 2) - (σ.exp_val (R i)) ^ 2) :=
  weightedReplayState_field_of_work w hw_nn (hw_cont.intervalIntegrable_of_Icc zero_le_one) hw_sum
    (fun _a ha_cont ha_nn =>
      let h := nonincreasing_stop_work ha_cont ha_nn hw_cont hw_nn hw_anti
      h.1.trans h.2)
    F R u ω

/-- Power-law stopping density `w_λ(t) = λ t^{λ - 1}` for `0 < λ ≤ 1`. -/
def powerLawDensity (lam : ℝ) (t : ℝ) : ℝ := lam * t ^ (lam - 1)

lemma powerLawDensity_int {lam : ℝ} (hlam0 : 0 < lam) :
    IntervalIntegrable (powerLawDensity lam) volume 0 1 ∧
    ∫ t in (0 : ℝ)..1, powerLawDensity lam t = 1 := by
  have hrpow : IntervalIntegrable (fun t : ℝ => t ^ (lam - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine ⟨hrpow.const_mul lam, ?_⟩
  unfold powerLawDensity
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have h1 : lam - 1 + 1 = lam := by ring
  rw [h1, Real.one_rpow, Real.zero_rpow hlam0.ne', sub_zero]
  field_simp [hlam0.ne']

/-- **Power-law stopping-time work inequality (`eq:stop-work`, `0 < λ ≤ 1`):**
    Extends `nonincreasing_stop_work` to the integrable singular power-law density
    `w_λ(t) = λ t^{λ - 1}` (`0 < λ ≤ 1`). -/
theorem nonincreasing_stop_work_power_law {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {a : ℝ → ℝ} (ha_cont : ContinuousOn a (Icc 0 1)) (ha_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a t) :
    2 * ∫ t in (0 : ℝ)..1, powerLawDensity lam t * a t * (∫ s in (0 : ℝ)..t, a s) ≤
      (∫ t in (0 : ℝ)..1, Real.sqrt (powerLawDensity lam t) * a t) ^ 2 ∧
    (∫ t in (0 : ℝ)..1, Real.sqrt (powerLawDensity lam t) * a t) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, powerLawDensity lam t * a t ^ 2 := by
  let w := powerLawDensity lam
  let f : ℝ → ℝ := fun t => Real.sqrt (w t) * a t
  have hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t := fun t ht =>
    mul_nonneg hlam0.le (Real.rpow_nonneg ht.1 _)
  have hw_int : IntervalIntegrable w volume 0 1 := (powerLawDensity_int hlam0).1
  have hsqrt_w_eq : ∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt (w t) = Real.sqrt lam * t ^ ((lam - 1) / 2) := fun t ht => by
    dsimp only [w, powerLawDensity]
    rw [Real.sqrt_mul hlam0.le]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.1]
    congr 1; ring
  have hsqrt_w_int : IntervalIntegrable (fun t => Real.sqrt (w t)) volume 0 1 := by
    have h1 : IntervalIntegrable (fun t : ℝ => Real.sqrt lam * t ^ ((lam - 1) / 2)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    exact h1.congr (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      exact (hsqrt_w_eq t ⟨ht.1.le, ht.2⟩).symm)
  have ha_cont_u : ContinuousOn a (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have hf_int : IntervalIntegrable f volume 0 1 := hsqrt_w_int.mul_continuousOn ha_cont_u
  have hf_int_t : ∀ t ∈ Icc (0 : ℝ) 1, IntervalIntegrable f volume 0 t := fun t ht =>
    hf_int.mono_set (by intro x hx; rw [uIcc_of_le ht.1] at hx; rw [uIcc_of_le zero_le_one]; exact ⟨hx.1, hx.2.trans ht.2⟩)
  let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f s
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) (μ := volume)
      (by rw [uIcc_of_le zero_le_one]; exact hf_int.1.congr_set_ae Ioc_ae_eq_Icc.symm)
    rwa [uIcc_of_le zero_le_one] at hc
  have hF_cont_u : ContinuousOn F (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have hf_cont_Ioo : ContinuousOn f (Ioo 0 1) := by
    have hw_cont : ContinuousOn w (Ioo 0 1) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ht.1.ne')
    exact (Real.continuous_sqrt.comp_continuousOn hw_cont).mul (ha_cont.mono Ioo_subset_Icc_self)
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f t) t := fun t ht => by
    have hcontAt : ContinuousAt f t := hf_cont_Ioo.continuousAt (Ioo_mem_nhds ht.1 ht.2)
    have hmeas : StronglyMeasurableAtFilter f (nhds t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hf_cont_Ioo t ht
    exact intervalIntegral.integral_hasDerivAt_right (hf_int_t t ⟨ht.1.le, ht.2.le⟩) hmeas hcontAt
  have hFsq_eq : 2 * ∫ t in (0 : ℝ)..1, f t * F t = (∫ t in (0 : ℝ)..1, f t) ^ 2 := by
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => F x ^ 2) (2 * (f t * F t)) t := fun t ht => by
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hF_deriv t ht).fun_pow 2
    have hint2 : IntervalIntegrable (fun t => 2 * (f t * F t)) volume 0 1 :=
      (hf_int.mul_continuousOn hF_cont_u).const_mul 2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((continuous_pow 2).comp_continuousOn hF_cont) hd hint2
    have hF0 : F 0 = 0 := by simp [F]
    dsimp only [Function.comp_def] at hftc
    rw [intervalIntegral.integral_const_mul, hF0, zero_pow two_ne_zero, sub_zero] at hftc
    exact hftc
  have hA_cont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, a s) (Icc 0 1) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) (μ := volume)
      (by rw [uIcc_of_le zero_le_one]; exact ha_cont.integrableOn_Icc)
    rwa [uIcc_of_le zero_le_one] at hc
  constructor
  · have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
        w t * a t * (∫ s in (0 : ℝ)..t, a s) ≤ f t * F t := fun t ht => by
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hinner : Real.sqrt (w t) * (∫ s in (0 : ℝ)..t, a s) ≤ F t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_ae_restrict ht.1.le
          (((continuousOn_const.mul ha_cont).mono
            (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_of_Icc ht.1.le)
          (hf_int_t t ht_icc) ?_
        have hae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) t)), s ∈ Ioc (0 : ℝ) t := by
          rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
          exact ae_restrict_mem measurableSet_Ioc
        filter_upwards [hae] with s hs
        have hs_pos : 0 < s := hs.1
        have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hle_w : w t ≤ w s := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hs_pos hs.2 (by linarith)) hlam0.le
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle_w) (ha_nn s hs_icc)
      calc w t * a t * (∫ s in (0 : ℝ)..t, a s)
          = (Real.sqrt (w t) * a t) * (Real.sqrt (w t) * (∫ s in (0 : ℝ)..t, a s)) := by
            rw [show (Real.sqrt (w t) * a t) * (Real.sqrt (w t) * ∫ s in (0 : ℝ)..t, a s) =
                (Real.sqrt (w t) * Real.sqrt (w t)) * a t * ∫ s in (0 : ℝ)..t, a s by ring,
              Real.mul_self_sqrt (hw_nn t ht_icc)]
        _ ≤ f t * F t :=
            mul_le_mul_of_nonneg_left hinner (mul_nonneg (Real.sqrt_nonneg _) (ha_nn t ht_icc))
    have haA_cont_u : ContinuousOn (fun t => a t * ∫ s in (0 : ℝ)..t, a s) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]; exact ha_cont.mul hA_cont
    have hint_L : IntervalIntegrable (fun t => w t * a t * ∫ s in (0 : ℝ)..t, a s) volume 0 1 :=
      (hw_int.mul_continuousOn haA_cont_u).congr (fun t _ => by ring)
    have hmono : ∫ t in (0 : ℝ)..1, w t * a t * (∫ s in (0 : ℝ)..t, a s) ≤
        ∫ t in (0 : ℝ)..1, f t * F t := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_L (hf_int.mul_continuousOn hF_cont_u) ?_
      have hae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Ioc (0 : ℝ) 1 := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact ae_restrict_mem measurableSet_Ioc
      filter_upwards [hae] with t ht
      exact hpt t ht
    linarith [hFsq_eq, hmono]
  · let c : ℝ := ∫ t in (0 : ℝ)..1, f t
    have ha2_cont_u : ContinuousOn (fun t => a t ^ 2) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]; exact ha_cont.pow 2
    have hint_sq : IntervalIntegrable (fun t => (f t - c) ^ 2) volume 0 1 := by
      have hexp : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (f t - c) ^ 2 = w t * a t ^ 2 - 2 * c * f t + c ^ 2 := fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        dsimp only [f]
        have hsq : (Real.sqrt (w t) * a t) ^ 2 = w t * a t ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hw_nn t ht)]
        linear_combination hsq
      exact (((hw_int.mul_continuousOn ha2_cont_u).sub (hf_int.const_mul (2 * c))).add
        (intervalIntegrable_const)).congr (fun t ht => (hexp t (uIoc_subset_uIcc ht)).symm)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (f t - c) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have heval : ∫ t in (0 : ℝ)..1, (f t - c) ^ 2 = (∫ t in (0 : ℝ)..1, w t * a t ^ 2) - c ^ 2 := by
      have hexp : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (f t - c) ^ 2 = w t * a t ^ 2 - 2 * c * f t + c ^ 2 := fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        dsimp only [f]
        have hsq : (Real.sqrt (w t) * a t) ^ 2 = w t * a t ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hw_nn t ht)]
        linear_combination hsq
      rw [intervalIntegral.integral_congr hexp,
        intervalIntegral.integral_add ((hw_int.mul_continuousOn ha2_cont_u).sub (hf_int.const_mul (2 * c)))
          intervalIntegrable_const,
        intervalIntegral.integral_sub (hw_int.mul_continuousOn ha2_cont_u) (hf_int.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, one_mul, c]; ring
    linarith

/-- **Item 23C (Power-Law Stopping Density Field Conservation, `w_λ(t) = λ t^{λ-1}`, `0 < λ ≤ 1`):**
    Exact field conservation for the integrable power-law stopping density `powerLawDensity lam`. -/
theorem lem_conservation_power_law {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) (ω : MState d) :
    let hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ powerLawDensity lam t :=
      fun _t ht => mul_nonneg hlam0.le (Real.rpow_nonneg ht.1 _)
    let σ := weightedReplayState (powerLawDensity lam) hw_nn
      (powerLawDensity_int hlam0).1 (powerLawDensity_int hlam0).2 F R u ω
    |σ.exp_val F - ω.exp_val F| ≤
      u ^ 2 * ∑ i : Fin M, (σ.exp_val (R i ^ 2) - (σ.exp_val (R i)) ^ 2) :=
  weightedReplayState_field_of_work (powerLawDensity lam)
    (fun _t ht => mul_nonneg hlam0.le (Real.rpow_nonneg ht.1 _))
    (powerLawDensity_int hlam0).1 (powerLawDensity_int hlam0).2
    (fun _a ha_cont ha_nn =>
      let h := nonincreasing_stop_work_power_law hlam0 hlam1 ha_cont ha_nn
      h.1.trans h.2)
    F R u ω

end PiecewiseOccupationAndGeneralStopping

/-! ## Section 4 (Item 23D): Optional Linear Field `S̃_* = √(I - D)` Catalan Truncation & Duhamel Budget -/

section OptionalLinearFieldTruncation

open scoped Matrix.Norms.L2Operator

/-- Catalan numbers `C_0 = 1`, `C_{n+1} = ∑_{i=0}^n C_i C_{n-i}`. -/
def catalanNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), catalanNat i.val * catalanNat (n - i.val)

lemma catalanNat_pos : ∀ n : ℕ, 0 < catalanNat n
  | 0 => by simp [catalanNat]
  | n + 1 => by
    unfold catalanNat
    have h0 : 0 < catalanNat 0 * catalanNat (n - 0) := by
      have h1 : 0 < catalanNat 0 := by simp [catalanNat]
      exact Nat.mul_pos h1 (catalanNat_pos (n - 0))
    have hle : catalanNat (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).val *
        catalanNat (n - (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).val) ≤
        ∑ i : Fin (n + 1), catalanNat i.val * catalanNat (n - i.val) :=
      Finset.single_le_sum (f := fun i : Fin (n + 1) => catalanNat i.val * catalanNat (n - i.val))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)))
    dsimp only at hle
    omega

/-- Explicit Catalan binomial-series coefficients of `1 - √(1 - x) = ∑_{n ≥ 1} c_n x^n`:
    `c_n = C_{n-1} / (2 * 4^{n-1})` for `n ≥ 1`, and `c_0 = 0`. -/
def sqrtTailCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else (catalanNat (n - 1) : ℝ) / (2 * (4 : ℝ) ^ (n - 1))

lemma sqrtTailCoeff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sqrtTailCoeff n := by
  unfold sqrtTailCoeff
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hcr : (0 : ℝ) < (catalanNat (n - 1) : ℝ) := by exact_mod_cast catalanNat_pos (n - 1)
  positivity

lemma sqrtTailCoeff_conv {m : ℕ} (hm : 2 ≤ m) :
    2 * sqrtTailCoeff m =
      ∑ i ∈ Finset.Icc 1 (m - 1), sqrtTailCoeff i * sqrtTailCoeff (m - i) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hcat : catalanNat (n + 1) = ∑ i ∈ Finset.range (n + 1), catalanNat i * catalanNat (n - i) := by
    simp only [catalanNat]
    rw [Finset.sum_range]
  have hcat_r : (catalanNat (n + 1) : ℝ) =
      ∑ i ∈ Finset.range (n + 1), (catalanNat i : ℝ) * (catalanNat (n - i) : ℝ) := by
    exact_mod_cast hcat
  have hreidx : ∑ i ∈ Finset.Icc 1 (n + 1), sqrtTailCoeff i * sqrtTailCoeff (n + 2 - i) =
      ∑ j ∈ Finset.range (n + 1),
        ((catalanNat j : ℝ) * (catalanNat (n - j) : ℝ)) / (4 * (4 : ℝ) ^ n) := by
    refine Finset.sum_bij (fun i _ => i - 1)
      (fun i hi => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h => by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩)
      (fun i hi => ?_)
    rw [Finset.mem_Icc] at hi
    unfold sqrtTailCoeff
    have hi0 : i ≠ 0 := by omega
    have hmi0 : n + 2 - i ≠ 0 := by omega
    simp only [hi0, hmi0, ↓reduceIte]
    have hsub : n + 2 - i - 1 = n - (i - 1) := by omega
    rw [hsub]
    have hexp : (4 : ℝ) ^ (i - 1) * (4 : ℝ) ^ (n - (i - 1)) = (4 : ℝ) ^ n := by
      rw [← pow_add]; congr 1; omega
    calc (catalanNat (i - 1) : ℝ) / (2 * (4 : ℝ) ^ (i - 1)) *
            ((catalanNat (n - (i - 1)) : ℝ) / (2 * (4 : ℝ) ^ (n - (i - 1))))
        = ((catalanNat (i - 1) : ℝ) * (catalanNat (n - (i - 1)) : ℝ)) /
            (4 * ((4 : ℝ) ^ (i - 1) * (4 : ℝ) ^ (n - (i - 1)))) := by ring
      _ = ((catalanNat (i - 1) : ℝ) * (catalanNat (n - (i - 1)) : ℝ)) / (4 * (4 : ℝ) ^ n) := by rw [hexp]
  have hlhs : 2 * sqrtTailCoeff (n + 2) = (catalanNat (n + 1) : ℝ) / (4 * (4 : ℝ) ^ n) := by
    unfold sqrtTailCoeff
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub, pow_succ]; ring
  have hsub2 : n + 2 - 1 = n + 1 := by omega
  rw [hlhs, hsub2, hreidx, ← Finset.sum_div, hcat_r]

/-- Explicit degree-`k` polynomial approximant `P_k(x) = 1 - ∑_{n=1}^k c_n x^n` to `√(1 - x)`. -/
def sqrtPoly (k : ℕ) (x : ℝ) : ℝ :=
  1 - ∑ n ∈ Finset.Icc 1 k, sqrtTailCoeff n * x ^ n

/-- **Exact finite polynomial square identity (zero infinite series!):**
    For `1 ≤ k`, `P_k(x)^2 - (1 - x) = ∑_{1 ≤ i, j ≤ k, i + j > k} c_i c_j x^{i + j}`. -/
theorem sqrtPoly_sq_sub {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    sqrtPoly k x ^ 2 - (1 - x) =
      ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k,
        if k < i + j then sqrtTailCoeff i * sqrtTailCoeff j * x ^ (i + j) else 0 := by
  let S := Finset.Icc 1 k
  have hexp : sqrtPoly k x ^ 2 - (1 - x) =
      x - 2 * (∑ n ∈ S, sqrtTailCoeff n * x ^ n) +
        ∑ i ∈ S, ∑ j ∈ S, sqrtTailCoeff i * sqrtTailCoeff j * x ^ (i + j) := by
    unfold sqrtPoly
    have hsq : (∑ n ∈ S, sqrtTailCoeff n * x ^ n) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, sqrtTailCoeff i * sqrtTailCoeff j * x ^ (i + j) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
    linear_combination hsq
  rw [hexp]
  have hsplit : ∑ i ∈ S, ∑ j ∈ S, sqrtTailCoeff i * sqrtTailCoeff j * x ^ (i + j) =
      (∑ i ∈ S, ∑ j ∈ S, if i + j ≤ k then sqrtTailCoeff i * sqrtTailCoeff j * x ^ (i + j) else 0) +
      (∑ i ∈ S, ∑ j ∈ S, if k < i + j then sqrtTailCoeff i * sqrtTailCoeff j * x ^ (i + j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i + j ≤ k
    · have h' : ¬ k < i + j := by omega
      simp [h, h']
    · have h' : k < i + j := by omega
      simp [h, h']
  have hlow : ∑ i ∈ S, ∑ j ∈ S,
        (if i + j ≤ k then sqrtTailCoeff i * sqrtTailCoeff j * x ^ (i + j) else 0) =
      ∑ m ∈ Finset.Icc 2 k, (2 * sqrtTailCoeff m) * x ^ m := by
    rw [← Finset.sum_product']
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ k))
      (t := Finset.Icc 2 k) (g := fun p : ℕ × ℕ => p.1 + p.2)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hp ⊢
        omega)
      (fun p : ℕ × ℕ => sqrtTailCoeff p.1 * sqrtTailCoeff p.2 * x ^ (p.1 + p.2))
    rw [← Finset.sum_filter, ← hfib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [sqrtTailCoeff_conv hm.1, Finset.sum_mul]
    refine Finset.sum_bij (fun p _ => p.1)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hp ⊢; omega)
      (fun p₁ hp₁ p₂ hp₂ h => by
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (by omega))
      (fun i hi => ⟨(i, m - i), by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hi ⊢; omega, rfl⟩)
      (fun p hp => by
        simp only [Finset.mem_filter] at hp
        have hp2 : p.2 = m - p.1 := by omega
        rw [hp.2, hp2])
  have hcancel : x - 2 * (∑ n ∈ S, sqrtTailCoeff n * x ^ n) +
      ∑ m ∈ Finset.Icc 2 k, (2 * sqrtTailCoeff m) * x ^ m = 0 := by
    have hS1 : S = insert 1 (Finset.Icc 2 k) := by
      ext n; simp only [S, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hS1, Finset.sum_insert (by simp)]
    have hc1 : sqrtTailCoeff 1 = 1 / 2 := by
      unfold sqrtTailCoeff; simp [catalanNat]
    rw [hc1, pow_one, mul_add, Finset.mul_sum]
    have hterm : ∑ m ∈ Finset.Icc 2 k, 2 * (sqrtTailCoeff m * x ^ m) =
        ∑ m ∈ Finset.Icc 2 k, (2 * sqrtTailCoeff m) * x ^ m :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hterm]; ring
  rw [hsplit, hlow]; linarith

/-- Elementary bound `∑_{n=1}^k c_n < 1` proved purely from `sqrtPoly_sq_sub` at `x = 1`:
    `2 c_{k+1} = ∑_{i=1}^k c_i c_{k+1-i} ≤ P_k(1)^2 = (1 - S_k)^2`, so `S_{k+1} ≤ S_k + (1 - S_k)^2 / 2 < 1`. -/
theorem sqrtTailCoeff_sum_lt_one (k : ℕ) : ∑ n ∈ Finset.Icc 1 k, sqrtTailCoeff n < 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : Finset.Icc 1 1 = {1} := by ext n; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [h1, Finset.sum_singleton]; unfold sqrtTailCoeff; simp [catalanNat]; norm_num
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hP1 : sqrtPoly m 1 = 1 - ∑ n ∈ Finset.Icc 1 m, sqrtTailCoeff n := by
        unfold sqrtPoly; simp
      have hsq := sqrtPoly_sq_sub hm1 (1 : ℝ)
      rw [hP1, sub_self, sub_zero] at hsq
      have hconv : 2 * sqrtTailCoeff (m + 1) ≤ (1 - ∑ n ∈ Finset.Icc 1 m, sqrtTailCoeff n) ^ 2 := by
        rw [hsq, sqrtTailCoeff_conv (by omega)]
        refine Finset.sum_le_sum fun i hi => ?_
        have him : m + 1 - i ∈ Finset.Icc 1 m := by rw [Finset.mem_Icc] at hi ⊢; omega
        have hle := Finset.single_le_sum (f := fun j =>
            if m < i + j then sqrtTailCoeff i * sqrtTailCoeff j * (1 : ℝ) ^ (i + j) else 0)
          (fun j hj => by
            split_ifs
            · exact mul_nonneg (mul_nonneg (sqrtTailCoeff_pos (Finset.mem_Icc.mp hi).1).le
                (sqrtTailCoeff_pos (Finset.mem_Icc.mp hj).1).le) (by positivity)
            · exact le_rfl) him
        have hgt : m < i + (m + 1 - i) := by rw [Finset.mem_Icc] at hi; omega
        simpa [hgt] using hle
      have hSn : 0 ≤ ∑ n ∈ Finset.Icc 1 m, sqrtTailCoeff n :=
        Finset.sum_nonneg fun n hn => (sqrtTailCoeff_pos (Finset.mem_Icc.mp hn).1).le
      have ht_pos : 0 < 1 - ∑ n ∈ Finset.Icc 1 m, sqrtTailCoeff n := by linarith
      have ht_le1 : 1 - ∑ n ∈ Finset.Icc 1 m, sqrtTailCoeff n ≤ 1 := by linarith
      have hsq_lt : (1 - ∑ n ∈ Finset.Icc 1 m, sqrtTailCoeff n) ^ 2 ≤
          1 - ∑ n ∈ Finset.Icc 1 m, sqrtTailCoeff n := by nlinarith
      linarith

/-- Scalar truncation accuracy on `[0, 1/4]`: for every `k : ℕ` and `0 ≤ x ≤ 1/4`,
    `0 ≤ sqrtPoly k x - √(1 - x) ≤ 4^{-(k+1)}` AND `0 ≤ sqrtPoly k x ^ 2 - (1 - x) ≤ 4^{-(k+1)}`. -/
theorem sqrtPoly_approx_sqrt (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    0 ≤ sqrtPoly k x - Real.sqrt (1 - x) ∧
    sqrtPoly k x - Real.sqrt (1 - x) ≤ (1 / 4 : ℝ) ^ (k + 1) ∧
    0 ≤ sqrtPoly k x ^ 2 - (1 - x) ∧
    sqrtPoly k x ^ 2 - (1 - x) ≤ (1 / 4 : ℝ) ^ (k + 1) := by
  have hsum_lt : ∑ n ∈ Finset.Icc 1 k, sqrtTailCoeff n < 1 := sqrtTailCoeff_sum_lt_one k
  have hP_ge : (3 / 4 : ℝ) ≤ sqrtPoly k x := by
    unfold sqrtPoly
    have hle : ∑ n ∈ Finset.Icc 1 k, sqrtTailCoeff n * x ^ n ≤
        (1 / 4 : ℝ) * ∑ n ∈ Finset.Icc 1 k, sqrtTailCoeff n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hc : 0 ≤ sqrtTailCoeff n := (sqrtTailCoeff_pos hn.1).le
      have hxpow : x ^ n ≤ 1 / 4 := by
        calc x ^ n ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ hx0 hx1 n
          _ ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn.1
          _ = 1 / 4 := pow_one _
      calc sqrtTailCoeff n * x ^ n ≤ sqrtTailCoeff n * (1 / 4) := mul_le_mul_of_nonneg_left hxpow hc
        _ = (1 / 4 : ℝ) * sqrtTailCoeff n := by ring
    linarith
  have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - x) := by
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ 1 - x := by linarith
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt h1
  have hadd_ge1 : (1 : ℝ) ≤ sqrtPoly k x + Real.sqrt (1 - x) := by linarith
  have hsq_bounds : 0 ≤ sqrtPoly k x ^ 2 - (1 - x) ∧ sqrtPoly k x ^ 2 - (1 - x) ≤ (1 / 4 : ℝ) ^ (k + 1) := by
    by_cases hk0 : k = 0
    · subst hk0
      have hP0 : sqrtPoly 0 x = 1 := by simp [sqrtPoly]
      rw [hP0]; norm_num; exact ⟨hx0, hx1⟩
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [sqrtPoly_sq_sub hk1 x]
      constructor
      · refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
        split_ifs
        · exact mul_nonneg (mul_nonneg (sqrtTailCoeff_pos (Finset.mem_Icc.mp hi).1).le
            (sqrtTailCoeff_pos (Finset.mem_Icc.mp hj).1).le) (pow_nonneg hx0 _)
        · exact le_rfl
      · calc ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k,
                (if k < i + j then sqrtTailCoeff i * sqrtTailCoeff j * x ^ (i + j) else 0)
            ≤ ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k,
                sqrtTailCoeff i * sqrtTailCoeff j * (1 / 4 : ℝ) ^ (k + 1) := by
              refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
              have hci : 0 ≤ sqrtTailCoeff i := (sqrtTailCoeff_pos (Finset.mem_Icc.mp hi).1).le
              have hcj : 0 ≤ sqrtTailCoeff j := (sqrtTailCoeff_pos (Finset.mem_Icc.mp hj).1).le
              split_ifs with hij
              · have hxp : x ^ (i + j) ≤ (1 / 4 : ℝ) ^ (k + 1) := by
                  calc x ^ (i + j) ≤ (1 / 4 : ℝ) ^ (i + j) := pow_le_pow_left₀ hx0 hx1 _
                    _ ≤ (1 / 4 : ℝ) ^ (k + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
                exact mul_le_mul_of_nonneg_left hxp (mul_nonneg hci hcj)
              · exact mul_nonneg (mul_nonneg hci hcj) (by positivity)
          _ = (∑ i ∈ Finset.Icc 1 k, sqrtTailCoeff i) * (∑ j ∈ Finset.Icc 1 k, sqrtTailCoeff j) *
                (1 / 4 : ℝ) ^ (k + 1) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ 1 * 1 * (1 / 4 : ℝ) ^ (k + 1) := by
              have hsnn : 0 ≤ ∑ i ∈ Finset.Icc 1 k, sqrtTailCoeff i :=
                Finset.sum_nonneg fun i hi => (sqrtTailCoeff_pos (Finset.mem_Icc.mp hi).1).le
              have hprod : (∑ i ∈ Finset.Icc 1 k, sqrtTailCoeff i) * (∑ j ∈ Finset.Icc 1 k, sqrtTailCoeff j) ≤ 1 * 1 :=
                mul_le_mul hsum_lt.le hsum_lt.le hsnn zero_le_one
              exact mul_le_mul_of_nonneg_right hprod (by positivity)
          _ = (1 / 4 : ℝ) ^ (k + 1) := by ring
  have hdiff_mul : (sqrtPoly k x - Real.sqrt (1 - x)) * (sqrtPoly k x + Real.sqrt (1 - x)) =
      sqrtPoly k x ^ 2 - (1 - x) := by
    have hsq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
    linear_combination -hsq
  have hdiff_nn : 0 ≤ sqrtPoly k x - Real.sqrt (1 - x) := by
    nlinarith [hsq_bounds.1, hdiff_mul, hadd_ge1]
  have hdiff_le : sqrtPoly k x - Real.sqrt (1 - x) ≤ (1 / 4 : ℝ) ^ (k + 1) := by
    nlinarith [hsq_bounds.2, hdiff_mul, hadd_ge1, hdiff_nn]
  exact ⟨hdiff_nn, hdiff_le, hsq_bounds.1, hsq_bounds.2⟩

/-- Explicit degree-`k` matrix polynomial approximant `P_k(D) = I - ∑_{n=1}^k c_n D^n`
    to `S̃_* = √(I - D)`. -/
def sqrtPolyHerm {d : Type} [Fintype d] [DecidableEq d] (k : ℕ) (D : HermitianMat d ℂ) :
    HermitianMat d ℂ :=
  (1 : HermitianMat d ℂ) - ∑ n ∈ Finset.Icc 1 k, sqrtTailCoeff n • (D ^ n)

private lemma hermitianFunc_pow_nat {d : Type} [Fintype d] [DecidableEq d]
    (D : HermitianMat d ℂ) (n : ℕ) :
    hermitianFunc D (fun x => x ^ n) = D ^ n := by
  induction n with
  | zero =>
    simpa using hermitianFunc_const D 1
  | succ m ih =>
    apply Subtype.ext
    change (hermitianFunc D (fun x => x ^ (m + 1))).mat = (D ^ (m + 1)).mat
    rw [HermitianMat.mat_pow, pow_succ, ← HermitianMat.mat_pow, ← ih,
      show D.mat = (hermitianFunc D id).mat from congrArg HermitianMat.mat (hermitianFunc_id D).symm,
      hermitianFunc_mul]
    exact congrArg HermitianMat.mat (congrArg (hermitianFunc D) (funext fun x => pow_succ x m))

lemma sqrtPolyHerm_eq_hermitianFunc {d : Type} [Fintype d] [DecidableEq d]
    (k : ℕ) (D : HermitianMat d ℂ) :
    sqrtPolyHerm k D = hermitianFunc D (sqrtPoly k) := by
  have hsum : ∀ (S : Finset ℕ) (c : ℕ → ℝ),
      ∑ n ∈ S, c n • (D ^ n) = hermitianFunc D (fun x => ∑ n ∈ S, c n * x ^ n) := by
    intro S c
    induction S using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : hermitianFunc D (fun _ => (0 : ℝ)) = 0 := by
        rw [hermitianFunc_const]; simp
      exact h0.symm
    | cons a s ha ih =>
      rw [Finset.sum_cons, ih]
      apply Subtype.ext
      change (c a • (D ^ a)).mat + (hermitianFunc D (fun x => ∑ n ∈ s, c n * x ^ n)).mat =
        (hermitianFunc D (fun x => ∑ n ∈ Finset.cons a s ha, c n * x ^ n)).mat
      rw [HermitianMat.mat_smul, ← hermitianFunc_pow_nat D a]
      set U : Matrix d d ℂ := (D.H.eigenvectorUnitary : Matrix d d ℂ)
      change (c a : ℝ) • (U * Matrix.diagonal (fun k => ((D.H.eigenvalues k ^ a : ℝ) : ℂ)) * Uᴴ) +
          U * Matrix.diagonal (fun k => ((∑ n ∈ s, c n * D.H.eigenvalues k ^ n : ℝ) : ℂ)) * Uᴴ =
        U * Matrix.diagonal (fun k => ((∑ n ∈ Finset.cons a s ha, c n * D.H.eigenvalues k ^ n : ℝ) : ℂ)) * Uᴴ
      have hsm : (c a : ℝ) • (U * Matrix.diagonal (fun k => ((D.H.eigenvalues k ^ a : ℝ) : ℂ)) * Uᴴ) =
          U * Matrix.diagonal (fun k => ((c a * D.H.eigenvalues k ^ a : ℝ) : ℂ)) * Uᴴ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp [Complex.real_smul, Complex.ofReal_mul]
        · simp [hij]
      rw [hsm, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [Finset.sum_insert ha]
      · simp [hij]
  unfold sqrtPolyHerm sqrtPoly
  rw [hsum (Finset.Icc 1 k) sqrtTailCoeff, ← one_smul ℝ (1 : HermitianMat d ℂ),
    ← hermitianFunc_const D 1, ← hermitianFunc_sub]

/-- **Item 23D (Exact Spectral Truncation Bound for `S̃_* = √(I - D)`):**
    For any Hermitian `0 ≤ D ≤ (1/4) • 1` (in particular `D = ∑_i S̃_i^2` of
    `optional_linear_field_variance`), the degree-`k` Catalan polynomial `P_k(D) = sqrtPolyHerm k D`
    approximates `S̃_* = √(I - D)` AND `P_k(D)^2` approximates `I - D` in L2 operator norm to
    precision `4^{-(k+1)}`:
    - `‖P_k(D) - S̃_*‖ ≤ 4^{-(k+1)}`,
    - `‖P_k(D)^2 - (I - D)‖ ≤ 4^{-(k+1)}`. -/
theorem optional_linear_field_truncation {d : Type} [Fintype d] [DecidableEq d]
    (D : HermitianMat d ℂ) (hD0 : 0 ≤ D) (hD4 : D ≤ (1 / 4 : ℝ) • (1 : HermitianMat d ℂ))
    (k : ℕ) :
    let Sstar : HermitianMat d ℂ := hermitianFunc D (fun x => Real.sqrt (1 - x))
    let Pk : HermitianMat d ℂ := sqrtPolyHerm k D
    ‖Pk.mat - Sstar.mat‖ ≤ (1 / 4 : ℝ) ^ (k + 1) ∧
    ‖(Pk ^ 2).mat - ((1 : HermitianMat d ℂ) - D).mat‖ ≤ (1 / 4 : ℝ) ^ (k + 1) := by
  intro Sstar Pk
  have hev : ∀ j : d, 0 ≤ D.H.eigenvalues j ∧ D.H.eigenvalues j ≤ 1 / 4 := fun j => by
    have h0 := (HermitianMat.zero_le_iff.mp hD0).eigenvalues_nonneg j
    have h4 : D.H.eigenvalues j ≤ 1 / 4 := by
      let v : d → ℂ := D.H.eigenvectorBasis j
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.le_iff.mp hD4)).2 v
      have hv_norm : star v ⬝ᵥ v = 1 := by
        have h1 := D.H.eigenvectorBasis.orthonormal.1 j
        rw [EuclideanSpace.norm_eq] at h1
        have hsq : ∑ x : d, ‖(D.H.eigenvectorBasis j).ofLp x‖ ^ 2 = 1 := by
          have := congrArg (· ^ 2) h1
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at this
          exact this
        have hdot : star v ⬝ᵥ v = (∑ x : d, ‖(D.H.eigenvectorBasis j).ofLp x‖ ^ 2 : ℝ) := by
          simp only [dotProduct, Pi.star_apply, v, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hdot, hsq]; simp
      have hDv : D.mat *ᵥ v = (D.H.eigenvalues j : ℂ) • v := by
        have h := D.H.mulVec_eigenvectorBasis j
        simpa [v] using h
      have heval : star v ⬝ᵥ (((1 / 4 : ℝ) • (1 : HermitianMat d ℂ) - D).mat *ᵥ v) =
          (((1 / 4 : ℝ) - D.H.eigenvalues j : ℝ) : ℂ) := by
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, hDv, dotProduct_sub, dotProduct_smul,
          dotProduct_smul, hv_norm]
        simp [Complex.real_smul]
      rw [heval] at hq
      have hre := (Complex.nonneg_iff.mp hq).1
      simp only [Complex.ofReal_re] at hre
      linarith
    exact ⟨h0, h4⟩
  have hnorm_func : ∀ (f : ℝ → ℝ) (C : ℝ), 0 ≤ C →
      (∀ j : d, 0 ≤ f (D.H.eigenvalues j) ∧ f (D.H.eigenvalues j) ≤ C) →
      ‖(hermitianFunc D f).mat‖ ≤ C := fun f C hC hf => by
    have hhi : hermitianFunc D f ≤ C • (1 : HermitianMat d ℂ) := by
      rw [← hermitianFunc_const D C, HermitianMat.le_iff]
      have hsub : (hermitianFunc D (fun _ => C) - hermitianFunc D f).mat =
          (hermitianFunc D (fun x => C - f x)).mat := by
        rw [← hermitianFunc_sub]
      rw [hsub]
      set U : Matrix d d ℂ := (D.H.eigenvectorUnitary : Matrix d d ℂ)
      change (U * Matrix.diagonal (fun j => ((C - f (D.H.eigenvalues j) : ℝ) : ℂ)) * Uᴴ).PosSemidef
      have hdiag : (Matrix.diagonal (fun j => ((C - f (D.H.eigenvalues j) : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro j; exact_mod_cast sub_nonneg.mpr (hf j).2
      exact hdiag.mul_mul_conjTranspose_same U
    have hlo : (-C) • (1 : HermitianMat d ℂ) ≤ hermitianFunc D f := by
      rw [← hermitianFunc_const D (-C), HermitianMat.le_iff]
      have hsub : (hermitianFunc D f - hermitianFunc D (fun _ => -C)).mat =
          (hermitianFunc D (fun x => f x - (-C))).mat := by
        rw [← hermitianFunc_sub]
      rw [hsub]
      set U : Matrix d d ℂ := (D.H.eigenvectorUnitary : Matrix d d ℂ)
      change (U * Matrix.diagonal (fun j => ((f (D.H.eigenvalues j) - (-C) : ℝ) : ℂ)) * Uᴴ).PosSemidef
      have hdiag : (Matrix.diagonal (fun j => ((f (D.H.eigenvalues j) - (-C) : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro j; exact_mod_cast (show 0 ≤ f (D.H.eigenvalues j) - (-C) by linarith [(hf j).1])
      exact hdiag.mul_mul_conjTranspose_same U
    exact hermitian_l2_opNorm_le_of_bounds (hermitianFunc D f) hC hlo hhi
  constructor
  · have heq : Pk.mat - Sstar.mat = (hermitianFunc D (fun x => sqrtPoly k x - Real.sqrt (1 - x))).mat := by
      rw [hermitianFunc_sub, ← sqrtPolyHerm_eq_hermitianFunc]
      rfl
    rw [heq]
    refine hnorm_func (fun x => sqrtPoly k x - Real.sqrt (1 - x)) ((1 / 4 : ℝ) ^ (k + 1)) (by positivity) fun j => ?_
    have h := sqrtPoly_approx_sqrt k (hev j).1 (hev j).2
    exact ⟨h.1, h.2.1⟩
  · have heq : (Pk ^ 2).mat - ((1 : HermitianMat d ℂ) - D).mat =
        (hermitianFunc D (fun x => sqrtPoly k x ^ 2 - (1 - x))).mat := by
      have h1 : Pk ^ 2 = hermitianFunc D (fun x => sqrtPoly k x ^ 2) := by
        dsimp only [Pk]; rw [sqrtPolyHerm_eq_hermitianFunc, hermitianFunc_sq]
      have h2 : (1 : HermitianMat d ℂ) - D = hermitianFunc D (fun x => 1 - x) := by
        rw [hermitianFunc_sub, hermitianFunc_const, one_smul]
        change (1 : HermitianMat d ℂ) - D = 1 - hermitianFunc D id
        rw [hermitianFunc_id]
      rw [h1, h2, ← HermitianMat.mat_sub, ← hermitianFunc_sub]
    rw [heq]
    refine hnorm_func (fun x => sqrtPoly k x ^ 2 - (1 - x)) ((1 / 4 : ℝ) ^ (k + 1)) (by positivity) fun j => ?_
    have h := sqrtPoly_approx_sqrt k (hev j).1 (hev j).2
    exact ⟨h.2.2.1, h.2.2.2⟩

/-- Single-pulse Duhamel vector-error bound:
    `‖unitaryEvol H t ψ - unitaryEvol H2 t ψ‖ ≤ t * ‖H - H2‖ * ‖ψ‖` for `0 ≤ t`. -/
lemma duhamel_unitaryEvol_vec_bound {d : Type} [Fintype d] [DecidableEq d]
    (H H2 : HermitianMat d ℂ) {t : ℝ} (ht : 0 ≤ t) (ψ : EuclideanSpace ℂ d) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ -
        Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H2 t) ψ‖ ≤
      t * ‖H.mat - H2.mat‖ * ‖ψ‖ := by
  let φ : ℝ → EuclideanSpace ℂ d := fun s =>
    Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H2 (t - s) * unitaryEvol H s) ψ
  let φ' : ℝ → EuclideanSpace ℂ d := fun s =>
    (-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ)
      (unitaryEvol H2 (t - s) * (H.mat - H2.mat) * unitaryEvol H s) ψ
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => unitaryEvol H2 (t - r))
        (-((-Complex.I) • (unitaryEvol H2 (t - s) * H2.mat))) s := by
      have hd := (hasDerivAt_unitaryEvol H2 (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
      refine hd.congr_deriv ?_
      have hcomm : H2.mat * unitaryEvol H2 (t - s) = unitaryEvol H2 (t - s) * H2.mat :=
        (unitaryEvol_comm_H H2 (t - s)).symm
      rw [Matrix.smul_mul, hcomm]; simp
    have h2 : HasDerivAt (fun r : ℝ => unitaryEvol H r)
        ((-Complex.I) • (H.mat * unitaryEvol H s)) s := by
      simpa [Matrix.smul_mul] using hasDerivAt_unitaryEvol H s
    have hprod := h1.mul h2
    have hderiv_mat :
        (-((-Complex.I) • (unitaryEvol H2 (t - s) * H2.mat))) * unitaryEvol H s +
          unitaryEvol H2 (t - s) * ((-Complex.I) • (H.mat * unitaryEvol H s)) =
        (-Complex.I) • (unitaryEvol H2 (t - s) * (H.mat - H2.mat) * unitaryEvol H s) := by
      rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_neg, ← smul_add]
      congr 1
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      abel
    rw [hderiv_mat] at hprod
    let evalCLM : Matrix d d ℂ →L[ℝ] EuclideanSpace ℂ d :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => Matrix.toEuclideanCLM (𝕜 := ℂ) M ψ
          map_add' := fun M N => by ext x; simp [Matrix.ofLp_toEuclideanCLM]
          map_smul' := fun r M => by ext x; simp [Matrix.ofLp_toEuclideanCLM, Matrix.smul_mulVec] }
    have hcomp := evalCLM.hasFDerivAt.comp_hasDerivAt s hprod
    refine hcomp.congr_deriv ?_
    change Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((-Complex.I) • (unitaryEvol H2 (t - s) * (H.mat - H2.mat) * unitaryEvol H s)) ψ = φ' s
    ext x; simp [φ', Matrix.ofLp_toEuclideanCLM]
  have hφ'_cont : Continuous φ' := by
    have hmat_cont : Continuous (fun s : ℝ =>
        unitaryEvol H2 (t - s) * (H.mat - H2.mat) * unitaryEvol H s) :=
      (((continuous_unitaryEvol H2).comp (continuous_const.sub continuous_id)).mul continuous_const).mul
        (continuous_unitaryEvol H)
    let evalCLM : Matrix d d ℂ →L[ℝ] EuclideanSpace ℂ d :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => (-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) M ψ
          map_add' := fun M N => by
            ext x; simp [Matrix.ofLp_toEuclideanCLM]
          map_smul' := fun r M => by
            ext x; simp [Matrix.ofLp_toEuclideanCLM, Matrix.smul_mulVec]; ring }
    exact evalCLM.continuous.comp hmat_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ_deriv s)
    (hφ'_cont.intervalIntegrable 0 t)
  have hφt : φ t = Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ := by
    simp [φ, sub_self, unitaryEvol_zero]
  have hφ0 : φ 0 = Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H2 t) ψ := by
    simp [φ, sub_zero, unitaryEvol_zero]
  rw [hφt, hφ0] at hftc
  have hbd : ∀ s : ℝ, ‖φ' s‖ ≤ ‖H.mat - H2.mat‖ * ‖ψ‖ := fun s => by
    dsimp only [φ']
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, Matrix.mul_assoc,
      toEuclideanCLM_mul, norm_toEuclideanCLM_unitary (unitaryEvol_unitary H2 (t - s)),
      toEuclideanCLM_mul]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (H.mat - H2.mat)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (H.mat - H2.mat)‖ *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖H.mat - H2.mat‖ * ‖ψ‖ := by
          rw [norm_toEuclideanCLM_unitary (unitaryEvol_unitary H s)]; rfl
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H2 t) ψ‖
      = ‖∫ s in (0 : ℝ)..t, φ' s‖ := by rw [hftc]
    _ ≤ ∫ s in (0 : ℝ)..t, ‖φ' s‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ _s in (0 : ℝ)..t, (‖H.mat - H2.mat‖ * ‖ψ‖) :=
        intervalIntegral.integral_mono_on ht (hφ'_cont.norm.intervalIntegrable 0 t)
          (intervalIntegrable_const) (fun s _ => hbd s)
    _ = t * ‖H.mat - H2.mat‖ * ‖ψ‖ := by simp; ring

/-- Multi-pulse Duhamel vector-error bound: telescoping over `T` consecutive pulses. -/
theorem duhamel_piecewise_vec_bound {d : Type} [Fintype d] [DecidableEq d] :
    ∀ {T : ℕ} (H H2 : Fin T → HermitianMat d ℂ) (τ : Fin T → ℝ),
      (∀ j : Fin T, 0 ≤ τ j) →
      ∀ (ψ : EuclideanSpace ℂ d),
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H τ) ψ -
            Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H2 τ) ψ‖ ≤
          (∑ j : Fin T, τ j * ‖(H j).mat - (H2 j).mat‖) * ‖ψ‖
  | 0, _, _, _, _, ψ => by simp [piecewiseUnitary]
  | k + 1, H, H2, τ, hτ, ψ => by
      let H_pre : Fin k → HermitianMat d ℂ := fun j => H j.castSucc
      let H2_pre : Fin k → HermitianMat d ℂ := fun j => H2 j.castSucc
      let τ_pre : Fin k → ℝ := fun j => τ j.castSucc
      let U_last := unitaryEvol (H (Fin.last k)) (τ (Fin.last k))
      let U2_last := unitaryEvol (H2 (Fin.last k)) (τ (Fin.last k))
      let ψ₁ := Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H_pre τ_pre) ψ
      let ψ2₁ := Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H2_pre τ_pre) ψ
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H τ) ψ =
          Matrix.toEuclideanCLM (𝕜 := ℂ) U_last ψ₁ := by
        change Matrix.toEuclideanCLM (𝕜 := ℂ) (U_last * piecewiseUnitary H_pre τ_pre) ψ = _
        rw [toEuclideanCLM_mul]
      have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H2 τ) ψ =
          Matrix.toEuclideanCLM (𝕜 := ℂ) U2_last ψ2₁ := by
        change Matrix.toEuclideanCLM (𝕜 := ℂ) (U2_last * piecewiseUnitary H2_pre τ_pre) ψ = _
        rw [toEuclideanCLM_mul]
      rw [h1, h2]
      have hsplit : Matrix.toEuclideanCLM (𝕜 := ℂ) U_last ψ₁ - Matrix.toEuclideanCLM (𝕜 := ℂ) U2_last ψ2₁ =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U_last ψ₁ - Matrix.toEuclideanCLM (𝕜 := ℂ) U2_last ψ₁) +
          Matrix.toEuclideanCLM (𝕜 := ℂ) U2_last (ψ₁ - ψ2₁) := by
        rw [map_sub]; abel
      rw [hsplit]
      have ht1 := duhamel_unitaryEvol_vec_bound (H (Fin.last k)) (H2 (Fin.last k)) (hτ (Fin.last k)) ψ₁
      have hψ₁_norm : ‖ψ₁‖ = ‖ψ‖ := norm_toEuclideanCLM_unitary (piecewiseUnitary_unitary H_pre τ_pre) ψ
      rw [hψ₁_norm] at ht1
      have ht2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U2_last (ψ₁ - ψ2₁)‖ ≤
          (∑ j : Fin k, τ_pre j * ‖(H_pre j).mat - (H2_pre j).mat‖) * ‖ψ‖ := by
        rw [norm_toEuclideanCLM_unitary (unitaryEvol_unitary _ _)]
        exact duhamel_piecewise_vec_bound H_pre H2_pre τ_pre (fun j => hτ j.castSucc) ψ
      have hsum : ∑ j : Fin (k + 1), τ j * ‖(H j).mat - (H2 j).mat‖ =
          (∑ j : Fin k, τ_pre j * ‖(H_pre j).mat - (H2_pre j).mat‖) +
            τ (Fin.last k) * ‖(H (Fin.last k)).mat - (H2 (Fin.last k)).mat‖ :=
        Fin.sum_univ_castSucc (fun j => τ j * ‖(H j).mat - (H2 j).mat‖)
      rw [hsum, add_mul]
      exact (norm_add_le _ _).trans (by linarith [ht1, ht2])

/-- Operator-norm bound `‖a‖ ≤ √(r N)` for the truncated bosonic annihilation operator
    `counterAnn N r` on `Fin (N + 1)` (`r ≥ 0`). -/
theorem counterAnn_norm_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖counterAnn N r‖ ≤ Real.sqrt (r * (N : ℝ)) := by
  have hC : 0 ≤ Real.sqrt (r * (N : ℝ)) := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r) v‖ ^ 2 ≤
      (Real.sqrt (r * (N : ℝ)) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (mul_nonneg hr (Nat.cast_nonneg N)),
      EuclideanSpace.norm_sq_eq, Finset.mul_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hlast : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r) v).ofLp (Fin.last N)‖ ^ 2 = 0 := by
      have hz : (Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r) v).ofLp (Fin.last N) = 0 := by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, counterAnn, Matrix.of_apply]
        exact Finset.sum_eq_zero fun m _ => by
          have hne : (Fin.last N).val + 1 ≠ m.val := by simp; omega
          rw [ite_eq_right hne, zero_mul]
      simp [hz]
    have hstep : ∀ k : Fin N,
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r) v).ofLp k.castSucc‖ ^ 2 ≤
          (r * (N : ℝ)) * ‖v.ofLp k.succ‖ ^ 2 := fun k => by
      have hmul : (Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r) v).ofLp k.castSucc =
          (Real.sqrt (r * ((k.succ.val : ℕ) : ℝ)) : ℂ) * v.ofLp k.succ := by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, counterAnn, Matrix.of_apply]
        rw [Finset.sum_eq_single k.succ]
        · simp
        · intro m _ hm
          have hne : k.castSucc.val + 1 ≠ m.val := fun h => hm (Fin.ext (by simpa using h.symm))
          rw [ite_eq_right hne, zero_mul]
        · simp
      rw [hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (mul_nonneg hr (Nat.cast_nonneg _))]
      have hk_le : ((k.succ.val : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k.succ.val ≤ N by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hr) (sq_nonneg _)
    rw [hlast, add_zero]
    have h0_nn : 0 ≤ (r * (N : ℝ)) * ‖v.ofLp 0‖ ^ 2 := by positivity
    linarith [Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => hstep k]
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r) v‖ ≤ Real.sqrt (r * (N : ℝ)) * ‖v‖
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r) v),
    mul_nonneg hC (norm_nonneg v)]

/-- Operator-norm bound `‖a†‖ ≤ √(r N)` for the truncated bosonic creation operator
    `(counterAnn N r)ᴴ` on `Fin (N + 1)` (`r ≥ 0`). -/
theorem counterAnn_conjTranspose_norm_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖(counterAnn N r)ᴴ‖ ≤ Real.sqrt (r * (N : ℝ)) := by
  have hC : 0 ≤ Real.sqrt (r * (N : ℝ)) := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r)ᴴ v‖ ^ 2 ≤
      (Real.sqrt (r * (N : ℝ)) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (mul_nonneg hr (Nat.cast_nonneg N)),
      EuclideanSpace.norm_sq_eq, Finset.mul_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hzero : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r)ᴴ v).ofLp 0‖ ^ 2 = 0 := by
      have hz : (Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r)ᴴ v).ofLp 0 = 0 := by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          counterAnn, Matrix.of_apply]
        exact Finset.sum_eq_zero fun m _ => by
          have hne : m.val + 1 ≠ (0 : Fin (N + 1)).val := by simp
          rw [ite_eq_right hne, star_zero, zero_mul]
      simp [hz]
    have hstep : ∀ k : Fin N,
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r)ᴴ v).ofLp k.succ‖ ^ 2 ≤
          (r * (N : ℝ)) * ‖v.ofLp k.castSucc‖ ^ 2 := fun k => by
      have hmul : (Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r)ᴴ v).ofLp k.succ =
          (Real.sqrt (r * ((k.succ.val : ℕ) : ℝ)) : ℂ) * v.ofLp k.castSucc := by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          counterAnn, Matrix.of_apply]
        rw [Finset.sum_eq_single k.castSucc]
        · simp
        · intro m _ hm
          have hne : m.val + 1 ≠ k.succ.val := fun h => hm (Fin.ext (by simp at h ⊢; omega))
          rw [ite_eq_right hne, star_zero, zero_mul]
        · simp
      rw [hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (mul_nonneg hr (Nat.cast_nonneg _))]
      have hk_le : ((k.succ.val : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k.succ.val ≤ N by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hr) (sq_nonneg _)
    rw [hzero, zero_add]
    have hlast_nn : 0 ≤ (r * (N : ℝ)) * ‖v.ofLp (Fin.last N)‖ ^ 2 := by positivity
    linarith [Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => hstep k]
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r)ᴴ v‖ ≤ Real.sqrt (r * (N : ℝ)) * ‖v‖
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (counterAnn N r)ᴴ v),
    mul_nonneg hC (norm_nonneg v)]

/-- Operator-norm bound `‖counterZ N r‖ ≤ 2 √(r N)` (`r ≥ 0`). -/
theorem counterZ_norm_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖counterZ N r‖ ≤ 2 * Real.sqrt (r * (N : ℝ)) := by
  unfold counterZ
  calc ‖counterAnn N r + (counterAnn N r)ᴴ‖
      ≤ ‖counterAnn N r‖ + ‖(counterAnn N r)ᴴ‖ := norm_add_le _ _
    _ ≤ Real.sqrt (r * (N : ℝ)) + Real.sqrt (r * (N : ℝ)) :=
        add_le_add (counterAnn_norm_le N hr) (counterAnn_conjTranspose_norm_le N hr)
    _ = 2 * Real.sqrt (r * (N : ℝ)) := by ring

/-- Operator-norm bound `‖counterY N r‖ ≤ 2 √(r N)` (`r ≥ 0`). -/
theorem counterY_norm_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖counterY N r‖ ≤ 2 * Real.sqrt (r * (N : ℝ)) := by
  unfold counterY
  calc ‖Complex.I • (counterAnn N r - (counterAnn N r)ᴴ)‖
      = ‖counterAnn N r - (counterAnn N r)ᴴ‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ ‖counterAnn N r‖ + ‖(counterAnn N r)ᴴ‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (r * (N : ℝ)) + Real.sqrt (r * (N : ℝ)) :=
        add_le_add (counterAnn_norm_le N hr) (counterAnn_conjTranspose_norm_le N hr)
    _ = 2 * Real.sqrt (r * (N : ℝ)) := by ring

private lemma kronecker_one_left_norm_le {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (Y : Matrix β β ℂ) :
    ‖(1 : Matrix α α ℂ) ⊗ₖ Y‖ ≤ ‖Y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y) fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix α α ℂ) ⊗ₖ Y) v‖ ^ 2 ≤
      (‖Y‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ => ?_
    let va : EuclideanSpace ℂ β := WithLp.toLp 2 (fun b => v.ofLp (a, b))
    have hslice : ∀ b : β,
        (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix α α ℂ) ⊗ₖ Y) v).ofLp (a, b) =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) Y va).ofLp b := fun b => by
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
        Matrix.one_apply, va, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [Ne.symm ha']
      · simp
    simp_rw [hslice]
    have hnorm_va : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Y va‖ ^ 2 ≤ (‖Y‖ * ‖va‖) ^ 2 := by
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Y va‖ ≤ ‖Y‖ * ‖va‖ :=
        ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) Y) va
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum] at hnorm_va
    simpa [va] using hnorm_va
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix α α ℂ) ⊗ₖ Y) v‖ ≤ ‖Y‖ * ‖v‖
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix α α ℂ) ⊗ₖ Y) v),
    mul_nonneg (norm_nonneg Y) (norm_nonneg v)]

private lemma kronecker_one_right_norm_le {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (X : Matrix α α ℂ) :
    ‖X ⊗ₖ (1 : Matrix β β ℂ)‖ ≤ ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X ⊗ₖ (1 : Matrix β β ℂ)) v‖ ^ 2 ≤
      (‖X‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun b _ => ?_
    let vb : EuclideanSpace ℂ α := WithLp.toLp 2 (fun a => v.ofLp (a, b))
    have hslice : ∀ a : α,
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (X ⊗ₖ (1 : Matrix β β ℂ)) v).ofLp (a, b) =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) X vb).ofLp a := fun a => by
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
        Matrix.one_apply, vb, Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · simp
    simp_rw [hslice]
    have hnorm_vb : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X vb‖ ^ 2 ≤ (‖X‖ * ‖vb‖) ^ 2 := by
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X vb‖ ≤ ‖X‖ * ‖vb‖ :=
        ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) X) vb
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum] at hnorm_vb
    simpa [vb] using hnorm_vb
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X ⊗ₖ (1 : Matrix β β ℂ)) v‖ ≤ ‖X‖ * ‖v‖
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (X ⊗ₖ (1 : Matrix β β ℂ)) v),
    mul_nonneg (norm_nonneg X) (norm_nonneg v)]

private lemma siteOp_norm_le {κ α : Type} [Fintype κ] [Fintype α]
    [DecidableEq κ] [DecidableEq α] (p : κ) (O : Matrix α α ℂ) :
    ‖siteOp p O‖ ≤ ‖O‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg O) fun v => ?_
  let e : (κ → α) ≃ α × ({q : κ // q ≠ p} → α) :=
    { toFun := fun x => (x p, fun q => x q.1)
      invFun := fun z q => if h : q = p then z.1 else z.2 ⟨q, h⟩
      left_inv := fun x => by funext q; by_cases h : q = p <;> simp [h]
      right_inv := fun z => Prod.ext (by simp) (funext fun q => by simp [q.2]) }
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (siteOp p O) v‖ ^ 2 ≤ (‖O‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right,
      Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun rest _ => ?_
    let vr : EuclideanSpace ℂ α := WithLp.toLp 2 (fun a => v.ofLp (e.symm (a, rest)))
    have hslice : ∀ a : α,
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (siteOp p O) v).ofLp (e.symm (a, rest)) =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) O vr).ofLp a := fun a => by
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, siteOp_apply, vr]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single rest]
      · refine Finset.sum_congr rfl fun a' _ => ?_
        have hall : ∀ q : κ, q ≠ p → e.symm (a, rest) q = e.symm (a', rest) q := fun q hq => by
          simp [e, hq]
        rw [ite_eq_left hall]
        simp [e]
      · intro rest' _ hne
        refine Finset.sum_eq_zero fun a' _ => ?_
        have hnot : ¬ ∀ q : κ, q ≠ p → e.symm (a, rest) q = e.symm (a', rest') q := by
          intro h
          apply hne; funext q
          have hq := h q.1 q.2
          simpa [e, q.2] using hq.symm
        rw [ite_eq_right hnot, zero_mul]
      · simp
    simp_rw [hslice]
    have hnorm_vr : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O vr‖ ^ 2 ≤ (‖O‖ * ‖vr‖) ^ 2 := by
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O vr‖ ≤ ‖O‖ * ‖vr‖ :=
        ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) O) vr
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum] at hnorm_vr
    simpa [vr] using hnorm_vr
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (siteOp p O) v‖ ≤ ‖O‖ * ‖v‖
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (siteOp p O) v),
    mul_nonneg (norm_nonneg O) (norm_nonneg v)]

private lemma regOp_norm_le {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (k : Fin B) (X : Matrix d d ℂ) :
    ‖regOp k X‖ ≤ ‖X‖ := by
  have heq : regOp k X = siteOp k X := by
    ext x y; rw [regOp_apply, siteOp_apply]
    by_cases h : ∀ a : Fin B, a ≠ k → x a = y a <;> simp [h]
  rw [heq]; exact siteOp_norm_le k X

/-- Operator-norm bound `‖liftData X‖ ≤ ‖X‖` on `KeepSpace`. -/
lemma liftData_norm_le {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (X : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) :
    ‖liftData (M := M) (T := T) (N := N) X‖ ≤ ‖X‖ :=
  kronecker_one_right_norm_le X

/-- Operator-norm bound `‖counterLift j i O‖ ≤ ‖O‖` on `KeepSpace`. -/
lemma counterLift_norm_le {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (j : Fin T) (i : Fin M) (O : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    ‖counterLift (B := B) (d_reg := d_reg) j i O‖ ≤ ‖O‖ :=
  (kronecker_one_left_norm_le (siteOp (j, i) O)).trans (siteOp_norm_le (j, i) O)

/-- Concrete adjacent-layer counter sum norm bound (`app_keep.tex:283–284`):
    `‖Z_{j,i} + Y_{j',i}‖ ≤ 4 √(r N)` on `KeepSpace`. -/
theorem counterLift_Z_add_Y_norm_le {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (j j_prev : Fin T) (i : Fin M) {r : ℝ} (hr : 0 ≤ r) :
    ‖counterLift (B := B) (d_reg := d_reg) j i (counterZ N r) +
        counterLift j_prev i (counterY N r)‖ ≤
      4 * Real.sqrt (r * (N : ℝ)) := by
  calc ‖counterLift (B := B) (d_reg := d_reg) j i (counterZ N r) +
          counterLift j_prev i (counterY N r)‖
      ≤ ‖counterLift (B := B) (d_reg := d_reg) j i (counterZ N r)‖ +
          ‖counterLift (B := B) (d_reg := d_reg) j_prev i (counterY N r)‖ := norm_add_le _ _
    _ ≤ ‖counterZ N r‖ + ‖counterY N r‖ :=
        add_le_add (counterLift_norm_le j i _) (counterLift_norm_le j_prev i _)
    _ ≤ 2 * Real.sqrt (r * (N : ℝ)) + 2 * Real.sqrt (r * (N : ℝ)) :=
        add_le_add (counterZ_norm_le N hr) (counterY_norm_le N hr)
    _ = 4 * Real.sqrt (r * (N : ℝ)) := by ring

/-- Dropped-quadratic linear-field pulse Hamiltonian (`app_keep.tex:280–281`) on
    `KeepSpace B (M + 1) T N d_reg` for layer `j : Fin T`, coupling `β`, counter scale `r`,
    and enlarged observable family `S : Fin (M + 1) → HermitianMat d_reg ℂ`:
    `H_lin(j) = β ∑_i (Z_{j,i} + Y_{j-1,i}) A_i` (with `Y_{-1,i} = 0` at `j = 0`). -/
def optionalLinearFieldPulse {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (r : ℝ) (j : Fin T) (β : ℝ) (S : Fin (M + 1) → HermitianMat d_reg ℂ) :
    HermitianMat (KeepSpace B (M + 1) T N d_reg) ℂ :=
  let prevY : Fin (M + 1) → Matrix (KeepSpace B (M + 1) T N d_reg)
      (KeepSpace B (M + 1) T N d_reg) ℂ := fun i =>
    if h : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i (counterY N r) else 0
  ⟨(β : ℂ) • ∑ i : Fin (M + 1),
      (counterLift j i (counterZ N r) + prevY i) * liftData (batchAvgA B S i).mat, by
    change ((β : ℂ) • ∑ i : Fin (M + 1),
        (counterLift j i (counterZ N r) + prevY i) * liftData (batchAvgA B S i).mat)ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprevH : (prevY i)ᴴ = prevY i := by
      dsimp only [prevY]
      split_ifs with h
      · rw [counterLift_conjTranspose, (counterY_hermitian N r).eq]
      · simp
    have hcomm : liftData (batchAvgA B S i).mat * (counterLift j i (counterZ N r) + prevY i) =
        (counterLift j i (counterZ N r) + prevY i) * liftData (batchAvgA B S i).mat := by
      rw [Matrix.mul_add, Matrix.add_mul, ← counterLift_comm_liftData]
      congr 1
      dsimp only [prevY]
      split_ifs with h
      · exact (counterLift_comm_liftData _ _ _ _).symm
      · simp
    rw [Matrix.conjTranspose_mul, liftData_conjTranspose, (batchAvgA B S i).H,
      Matrix.conjTranspose_add, counterLift_conjTranspose, (counterZ_hermitian N r).eq,
      hprevH, hcomm]⟩

/-- **Item 23D (`T`-Pulse Optional-Linear-Field Duhamel Error Budget, `app_keep.tex:280–286`):**
    Dropping the scalar quadratic term in `eq:keep-pulse` leaves a purely linear coupling with
    adjacent-layer counter norm `‖Z_{j,*} + Y_{j-1,*}‖ ≤ 4 √(r N)`. Replacing `S̃_* = √(I - D)`
    by the degree-`k` Catalan polynomial `P_k(D) = sqrtPolyHerm k D` across `T` pulses of
    durations `0 ≤ τ_j ≤ 1` and couplings `|β_j| ≤ b_*` incurs total state-vector error at most
    `4 * T * b_* * √(r * N) * 4^{-(k + 1)}` on any vector `ψ` with `‖ψ‖ ≤ 1`. -/
theorem optional_linear_field_duhamel_budget {T : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (D : HermitianMat d ℂ) (hD0 : 0 ≤ D) (hD4 : D ≤ (1 / 4 : ℝ) • (1 : HermitianMat d ℂ))
    (k : ℕ) {b_star r N : ℝ} (hb_nn : 0 ≤ b_star) (_hr_nn : 0 ≤ r) (_hN_nn : 0 ≤ N)
    (H H2 : Fin T → HermitianMat d ℂ) (τ : Fin T → ℝ)
    (hτ0 : ∀ j : Fin T, 0 ≤ τ j) (hτ1 : ∀ j : Fin T, τ j ≤ 1)
    (hdiff_pulse : ∀ j : Fin T,
      let Sstar := hermitianFunc D (fun x => Real.sqrt (1 - x))
      let Pk := sqrtPolyHerm k D
      ‖(H j).mat - (H2 j).mat‖ ≤
        b_star * (4 * Real.sqrt (r * N)) * ‖Pk.mat - Sstar.mat‖)
    (ψ : EuclideanSpace ℂ d) (hψ : ‖ψ‖ ≤ 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H τ) ψ -
        Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H2 τ) ψ‖ ≤
      4 * (T : ℝ) * b_star * Real.sqrt (r * N) * (1 / 4 : ℝ) ^ (k + 1) := by
  have ⟨h1, _⟩ := optional_linear_field_truncation D hD0 hD4 k
  have hstep : ∀ j : Fin T, ‖(H j).mat - (H2 j).mat‖ ≤
      4 * b_star * Real.sqrt (r * N) * (1 / 4 : ℝ) ^ (k + 1) := fun j => by
    have hd := hdiff_pulse j
    dsimp only at hd
    have hnn : 0 ≤ b_star * (4 * Real.sqrt (r * N)) := mul_nonneg hb_nn (by positivity)
    calc ‖(H j).mat - (H2 j).mat‖
        ≤ b_star * (4 * Real.sqrt (r * N)) *
            ‖(sqrtPolyHerm k D).mat - (hermitianFunc D (fun x => Real.sqrt (1 - x))).mat‖ := hd
      _ ≤ b_star * (4 * Real.sqrt (r * N)) * (1 / 4 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ = 4 * b_star * Real.sqrt (r * N) * (1 / 4 : ℝ) ^ (k + 1) := by ring
  have hdu := duhamel_piecewise_vec_bound H H2 τ hτ0 ψ
  have hsum : ∑ j : Fin T, τ j * ‖(H j).mat - (H2 j).mat‖ ≤
      4 * (T : ℝ) * b_star * Real.sqrt (r * N) * (1 / 4 : ℝ) ^ (k + 1) := by
    calc ∑ j : Fin T, τ j * ‖(H j).mat - (H2 j).mat‖
        ≤ ∑ _j : Fin T, (1 : ℝ) * (4 * b_star * Real.sqrt (r * N) * (1 / 4 : ℝ) ^ (k + 1)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul (hτ1 j) (hstep j) (norm_nonneg _) zero_le_one
      _ = (T : ℝ) * (4 * b_star * Real.sqrt (r * N) * (1 / 4 : ℝ) ^ (k + 1)) := by
          simp [one_mul]
      _ = 4 * (T : ℝ) * b_star * Real.sqrt (r * N) * (1 / 4 : ℝ) ^ (k + 1) := by ring
  have hsum_nn : 0 ≤ ∑ j : Fin T, τ j * ‖(H j).mat - (H2 j).mat‖ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hτ0 j) (norm_nonneg _)
  have hmul1 : (∑ j : Fin T, τ j * ‖(H j).mat - (H2 j).mat‖) * ‖ψ‖ ≤
      (∑ j : Fin T, τ j * ‖(H j).mat - (H2 j).mat‖) * 1 :=
    mul_le_mul_of_nonneg_left hψ hsum_nn
  linarith

/-- **Concrete Linear-Field Pulse Instantiation (`app_keep.tex:280–286`):**
    On the actual dropped-quadratic linear-field retained pulse sequence `optionalLinearFieldPulse`
    with `M + 1` observables (`S_0, ..., S_{M-1}` identical, and the `(M + 1)`-st observable
    `S̃_* = √(I - D)` replaced by `P_k(D) = sqrtPolyHerm k D`) on `KeepSpace B (M + 1) T N d_reg`
    (`B ≥ 1`, `r ≥ 0`), the exact counter norm `‖Z_{j,*} + Y_{j-1,*}‖ ≤ 4 √(r N)` yields total
    `T`-pulse state-vector error at most `4 * T * b_* * √(r * N) * 4^{-(k + 1)}`. -/
theorem optional_linear_field_pulse_duhamel_budget {B M T N : ℕ} (hB : 1 ≤ B)
    {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S_base : Fin M → HermitianMat d_reg ℂ)
    (D : HermitianMat d_reg ℂ) (hD0 : 0 ≤ D) (hD4 : D ≤ (1 / 4 : ℝ) • (1 : HermitianMat d_reg ℂ))
    (k : ℕ) {b_star r : ℝ} (hb_nn : 0 ≤ b_star) (hr : 0 ≤ r)
    (β τ : Fin T → ℝ) (hβ : ∀ j : Fin T, |β j| ≤ b_star)
    (hτ0 : ∀ j : Fin T, 0 ≤ τ j) (hτ1 : ∀ j : Fin T, τ j ≤ 1)
    (ψ : EuclideanSpace ℂ (KeepSpace B (M + 1) T N d_reg)) (hψ : ‖ψ‖ ≤ 1) :
    let S_exact : Fin (M + 1) → HermitianMat d_reg ℂ :=
      Fin.snoc S_base (hermitianFunc D (fun x => Real.sqrt (1 - x)))
    let S_poly : Fin (M + 1) → HermitianMat d_reg ℂ :=
      Fin.snoc S_base (sqrtPolyHerm k D)
    let H_exact : Fin T → HermitianMat (KeepSpace B (M + 1) T N d_reg) ℂ :=
      fun j => optionalLinearFieldPulse r j (β j) S_exact
    let H_poly : Fin T → HermitianMat (KeepSpace B (M + 1) T N d_reg) ℂ :=
      fun j => optionalLinearFieldPulse r j (β j) S_poly
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H_poly τ) ψ -
        Matrix.toEuclideanCLM (𝕜 := ℂ) (piecewiseUnitary H_exact τ) ψ‖ ≤
      4 * (T : ℝ) * b_star * Real.sqrt (r * (N : ℝ)) * (1 / 4 : ℝ) ^ (k + 1) := by
  intro S_exact S_poly H_exact H_poly
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have havg_diff : ‖(batchAvgA B S_poly (Fin.last M)).mat - (batchAvgA B S_exact (Fin.last M)).mat‖ ≤
      ‖(sqrtPolyHerm k D).mat - (hermitianFunc D (fun x => Real.sqrt (1 - x))).mat‖ := by
    have hmat : (batchAvgA B S_poly (Fin.last M)).mat - (batchAvgA B S_exact (Fin.last M)).mat =
        (((B : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : Fin B,
          regOp a ((sqrtPolyHerm k D).mat - (hermitianFunc D (fun x => Real.sqrt (1 - x))).mat) := by
      have hsum_mat : ∀ (f : Fin B → HermitianMat (Fin B → d_reg) ℂ),
          (∑ a : Fin B, f a).mat = ∑ a : Fin B, (f a).mat := fun f => by
        exact AddSubmonoidClass.coe_finsetSum f Finset.univ
      simp only [batchAvgA, HermitianMat.mat_smul, hsum_mat, regHerm_mat,
        S_poly, S_exact, Fin.snoc_last, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      ext x y; simp only [Matrix.sub_apply, regOp_apply]; split_ifs <;> simp
    rw [hmat, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hBpos.le)]
    calc (B : ℝ)⁻¹ * ‖∑ a : Fin B,
            regOp a ((sqrtPolyHerm k D).mat - (hermitianFunc D (fun x => Real.sqrt (1 - x))).mat)‖
        ≤ (B : ℝ)⁻¹ * ∑ a : Fin B,
            ‖regOp a ((sqrtPolyHerm k D).mat - (hermitianFunc D (fun x => Real.sqrt (1 - x))).mat)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hBpos.le)
      _ ≤ (B : ℝ)⁻¹ * ∑ _a : Fin B,
            ‖(sqrtPolyHerm k D).mat - (hermitianFunc D (fun x => Real.sqrt (1 - x))).mat‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => regOp_norm_le a _)
            (inv_nonneg.mpr hBpos.le)
      _ = ‖(sqrtPolyHerm k D).mat - (hermitianFunc D (fun x => Real.sqrt (1 - x))).mat‖ := by
          simp [inv_mul_cancel_left₀ hBpos.ne']
  have hdiff : ∀ j : Fin T,
      ‖(H_poly j).mat - (H_exact j).mat‖ ≤
        b_star * (4 * Real.sqrt (r * (N : ℝ))) *
          ‖(sqrtPolyHerm k D).mat - (hermitianFunc D (fun x => Real.sqrt (1 - x))).mat‖ := fun j => by
    let prevY : Fin (M + 1) → Matrix (KeepSpace B (M + 1) T N d_reg)
        (KeepSpace B (M + 1) T N d_reg) ℂ := fun i =>
      if h : 0 < j.val then counterLift ⟨j.val - 1, by omega⟩ i (counterY N r) else 0
    have hsub_mat : (H_poly j).mat - (H_exact j).mat =
        (β j : ℂ) • ((counterLift j (Fin.last M) (counterZ N r) + prevY (Fin.last M)) *
          liftData ((batchAvgA B S_poly (Fin.last M)).mat -
            (batchAvgA B S_exact (Fin.last M)).mat)) := by
      change (β j : ℂ) • (∑ i : Fin (M + 1),
          (counterLift j i (counterZ N r) + prevY i) * liftData (batchAvgA B S_poly i).mat) -
        (β j : ℂ) • (∑ i : Fin (M + 1),
          (counterLift j i (counterZ N r) + prevY i) * liftData (batchAvgA B S_exact i).mat) = _
      rw [← smul_sub, ← Finset.sum_sub_distrib, Fin.sum_univ_castSucc]
      have hzero_pre : ∑ i : Fin M,
          ((counterLift j i.castSucc (counterZ N r) + prevY i.castSucc) *
              liftData (batchAvgA B S_poly i.castSucc).mat -
            (counterLift j i.castSucc (counterZ N r) + prevY i.castSucc) *
              liftData (batchAvgA B S_exact i.castSucc).mat) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hS : S_poly i.castSucc = S_exact i.castSucc := by
            simp [S_poly, S_exact]
          have hA : batchAvgA B S_poly i.castSucc = batchAvgA B S_exact i.castSucc := by
            simp [batchAvgA, hS]
          rw [hA, sub_self]
      rw [hzero_pre, zero_add, ← Matrix.mul_sub]
      congr 2
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [liftData, sub_mul]
    have hcnt_norm : ‖counterLift (B := B) (d_reg := d_reg) j (Fin.last M) (counterZ N r) +
        prevY (Fin.last M)‖ ≤ 4 * Real.sqrt (r * (N : ℝ)) := by
      dsimp only [prevY]
      split_ifs with h
      · exact counterLift_Z_add_Y_norm_le j ⟨j.val - 1, by omega⟩ (Fin.last M) hr
      · rw [add_zero]
        calc ‖counterLift (B := B) (d_reg := d_reg) j (Fin.last M) (counterZ N r)‖
            ≤ ‖counterZ N r‖ := counterLift_norm_le j (Fin.last M) _
          _ ≤ 2 * Real.sqrt (r * (N : ℝ)) := counterZ_norm_le N hr
          _ ≤ 4 * Real.sqrt (r * (N : ℝ)) := by linarith [Real.sqrt_nonneg (r * (N : ℝ))]
    rw [hsub_mat, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |β j| * ‖(counterLift (B := B) (d_reg := d_reg) j (Fin.last M) (counterZ N r) +
            prevY (Fin.last M)) *
            liftData ((batchAvgA B S_poly (Fin.last M)).mat -
              (batchAvgA B S_exact (Fin.last M)).mat)‖
        ≤ |β j| * (‖counterLift (B := B) (d_reg := d_reg) j (Fin.last M) (counterZ N r) +
            prevY (Fin.last M)‖ *
            ‖liftData (M := M + 1) (T := T) (N := N)
              ((batchAvgA B S_poly (Fin.last M)).mat -
                (batchAvgA B S_exact (Fin.last M)).mat)‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _)
      _ ≤ b_star * (4 * Real.sqrt (r * (N : ℝ)) *
            ‖(sqrtPolyHerm k D).mat - (hermitianFunc D (fun x => Real.sqrt (1 - x))).mat‖) := by
          have hdata : ‖liftData (M := M + 1) (T := T) (N := N)
              ((batchAvgA B S_poly (Fin.last M)).mat -
                (batchAvgA B S_exact (Fin.last M)).mat)‖ ≤
              ‖(sqrtPolyHerm k D).mat - (hermitianFunc D (fun x => Real.sqrt (1 - x))).mat‖ :=
            (liftData_norm_le _).trans havg_diff
          exact mul_le_mul (hβ j)
            (mul_le_mul hcnt_norm hdata (norm_nonneg _) (by positivity))
            (by positivity) hb_nn
      _ = b_star * (4 * Real.sqrt (r * (N : ℝ))) *
            ‖(sqrtPolyHerm k D).mat - (hermitianFunc D (fun x => Real.sqrt (1 - x))).mat‖ := by ring
  have hdu := duhamel_piecewise_vec_bound H_poly H_exact τ hτ0 ψ
  have ⟨h1, _⟩ := optional_linear_field_truncation D hD0 hD4 k
  have hstep : ∀ j : Fin T, ‖(H_poly j).mat - (H_exact j).mat‖ ≤
      4 * b_star * Real.sqrt (r * (N : ℝ)) * (1 / 4 : ℝ) ^ (k + 1) := fun j => by
    have hnn : 0 ≤ b_star * (4 * Real.sqrt (r * (N : ℝ))) := mul_nonneg hb_nn (by positivity)
    calc ‖(H_poly j).mat - (H_exact j).mat‖
        ≤ b_star * (4 * Real.sqrt (r * (N : ℝ))) *
            ‖(sqrtPolyHerm k D).mat - (hermitianFunc D (fun x => Real.sqrt (1 - x))).mat‖ := hdiff j
      _ ≤ b_star * (4 * Real.sqrt (r * (N : ℝ))) * (1 / 4 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ = 4 * b_star * Real.sqrt (r * (N : ℝ)) * (1 / 4 : ℝ) ^ (k + 1) := by ring
  have hsum : ∑ j : Fin T, τ j * ‖(H_poly j).mat - (H_exact j).mat‖ ≤
      4 * (T : ℝ) * b_star * Real.sqrt (r * (N : ℝ)) * (1 / 4 : ℝ) ^ (k + 1) := by
    calc ∑ j : Fin T, τ j * ‖(H_poly j).mat - (H_exact j).mat‖
        ≤ ∑ _j : Fin T, (1 : ℝ) * (4 * b_star * Real.sqrt (r * (N : ℝ)) * (1 / 4 : ℝ) ^ (k + 1)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul (hτ1 j) (hstep j) (norm_nonneg _) zero_le_one
      _ = (T : ℝ) * (4 * b_star * Real.sqrt (r * (N : ℝ)) * (1 / 4 : ℝ) ^ (k + 1)) := by
          simp [one_mul]
      _ = 4 * (T : ℝ) * b_star * Real.sqrt (r * (N : ℝ)) * (1 / 4 : ℝ) ^ (k + 1) := by ring
  have hsum_nn : 0 ≤ ∑ j : Fin T, τ j * ‖(H_poly j).mat - (H_exact j).mat‖ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hτ0 j) (norm_nonneg _)
  have hmul1 : (∑ j : Fin T, τ j * ‖(H_poly j).mat - (H_exact j).mat‖) * ‖ψ‖ ≤
      (∑ j : Fin T, τ j * ‖(H_poly j).mat - (H_exact j).mat‖) * 1 :=
    mul_le_mul_of_nonneg_left hψ hsum_nn
  linarith

/-- Explicit logarithmic Catalan truncation order `k = 24 + 4 ⌈log₂ X'⌉ = O(log X)` achieving
    enlarged retained-batch optional-field precision `≤ 1 / (16 (M + 1) X')`. -/
def keepOptionalFieldOrder (X' : ℝ) : ℕ := 24 + 4 * Nat.ceil (Real.logb 2 X')

/-- **Item 23D Precision Check (Enlarged Retained-Batch Parameters, `app_keep.tex:272, 285–286`):**
    At the paper's enlarged parameters `M + 1` tests, `X' = 4 M X`, `r = 4096`, `T = keepSteps X'`,
    `b_* = 2 √4096 (M + 1) X'`, `N = keepCounterCutoff T b_*` (`1 ≤ M ≤ X`, `2 ≤ X`),
    the explicit truncation order `k = keepOptionalFieldOrder X'` satisfies
    `k ≤ 36 + 8 log₂ X` (`O(log X)`) AND
    `4 * T * b_* * √(r * N) * 4^{-(k + 1)} ≤ 1 / (16 * (M + 1) * X')`. -/
theorem item23_optional_field_precision_check {M : ℕ} {X : ℝ} (hM : 1 ≤ M) (hXM : (M : ℝ) ≤ X)
    (hX2 : 2 ≤ X) :
    let r : ℝ := 4096
    let X' : ℝ := 4 * (M : ℝ) * X
    let T : ℕ := keepSteps X'
    let b_star : ℝ := 2 * Real.sqrt r * ((M : ℝ) + 1) * X'
    let N : ℕ := keepCounterCutoff T b_star
    let k : ℕ := keepOptionalFieldOrder X'
    (k : ℝ) ≤ 36 + 8 * Real.logb 2 X ∧
    4 * (T : ℝ) * b_star * Real.sqrt (r * (N : ℝ)) * (1 / 4 : ℝ) ^ (k + 1) ≤
      1 / (16 * ((M : ℝ) + 1) * X') := by
  intro r X' T b_star N k
  have hXpos : 0 < X := by linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hX'pos : 0 < X' := by dsimp only [X']; positivity
  have hX'8 : 8 ≤ X' := by dsimp only [X']; nlinarith
  have hX'2 : 2 ≤ X' := by linarith
  have hr_sqrt : Real.sqrt r = 64 := by
    dsimp only [r]; rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb_eq : b_star = 128 * ((M : ℝ) + 1) * X' := by dsimp only [b_star]; rw [hr_sqrt]; ring
  have hb_nn : 0 ≤ b_star := by rw [hb_eq]; positivity
  have hlogX'_le : Real.logb 2 X' ≤ 2 + 2 * Real.logb 2 X := by
    have hX'_le : X' ≤ 4 * X ^ 2 := by dsimp only [X']; nlinarith
    have hmono : Real.logb 2 X' ≤ Real.logb 2 (4 * X ^ 2) :=
      Real.logb_le_logb_of_le (by norm_num) hX'pos hX'_le
    have hmul : Real.logb 2 (4 * X ^ 2) = Real.logb 2 4 + Real.logb 2 (X ^ 2) :=
      Real.logb_mul (by norm_num) (by positivity)
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    have hpow : Real.logb 2 (X ^ 2) = 2 * Real.logb 2 X := by
      rw [Real.logb_pow]; norm_num
    linarith
  have hlogX'_nn : 0 ≤ Real.logb 2 X' := by
    have h2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hX'2
    linarith
  have hk_log : (k : ℝ) ≤ 36 + 8 * Real.logb 2 X := by
    dsimp only [k, keepOptionalFieldOrder]
    push_cast
    have hceil := Nat.ceil_lt_add_one hlogX'_nn
    linarith
  have hlog_le_2X' : Real.logb 2 X' ≤ 2 * X' := by
    have hlogX' : Real.log X' ≤ X' - 1 := Real.log_le_sub_one_of_pos hX'pos
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
          have := Real.add_one_le_exp (-1 / 2 : ℝ)
          linarith
        have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
          rw [← Real.exp_add]; norm_num
        have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        nlinarith
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
    have hdiv : Real.log X' / Real.log 2 ≤ (X' - 1) / (1 / 2) :=
      (div_le_div_of_nonneg_right hlogX' (by linarith)).trans
        (div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog2)
    have : Real.logb 2 X' = Real.log X' / Real.log 2 := rfl
    linarith
  have ⟨_, hT_log, _⟩ := keepSteps_bounds hX'2
  have hT_le : (T : ℝ) ≤ 12 * X' := by linarith [hT_log, hlog_le_2X', hX'2]
  have hM1_le_X' : (M : ℝ) + 1 ≤ X' := by dsimp only [X']; nlinarith
  have hb_le : b_star ≤ 128 * X' ^ 2 := by
    rw [hb_eq]; nlinarith [hM1_le_X', hX'pos]
  have hN_le : (N : ℝ) ≤ 2 ^ 33 * X' ^ 4 := by
    dsimp only [N, keepCounterCutoff]
    push_cast
    have hceil : (Nat.ceil (64 * 4096 * b_star ^ 2) : ℝ) ≤ 64 * 4096 * b_star ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hb2 : b_star ^ 2 ≤ (128 * X' ^ 2) ^ 2 := pow_le_pow_left₀ hb_nn hb_le 2
    have hX4 : (1 : ℝ) ≤ X' ^ 4 := one_le_pow₀ (by linarith)
    have hX_le_X4 : X' ≤ X' ^ 4 := by
      have hX3 : (1 : ℝ) ≤ X' ^ 3 := one_le_pow₀ (by linarith)
      calc X' = X' * 1 := (mul_one X').symm
        _ ≤ X' * X' ^ 3 := mul_le_mul_of_nonneg_left hX3 hX'pos.le
        _ = X' ^ 4 := by ring
    nlinarith [hceil, hb2, hT_le, hX4, hX_le_X4]
  have hrN_le : Real.sqrt (r * (N : ℝ)) ≤ 2 ^ 23 * X' ^ 2 := by
    have hsq : r * (N : ℝ) ≤ (2 ^ 23 * X' ^ 2) ^ 2 := by
      calc r * (N : ℝ) ≤ 4096 * (2 ^ 33 * X' ^ 4) := mul_le_mul_of_nonneg_left hN_le (by norm_num)
        _ ≤ (2 ^ 23 * X' ^ 2) ^ 2 := by
            have hX4 : 0 ≤ X' ^ 4 := by positivity
            have : (4096 : ℝ) * 2 ^ 33 ≤ (2 ^ 23 : ℝ) ^ 2 := by norm_num
            nlinarith [show (2 ^ 23 * X' ^ 2) ^ 2 = (2 ^ 23 : ℝ) ^ 2 * X' ^ 4 by ring]
    exact (Real.sqrt_le_sqrt hsq).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have h4pow : (2 : ℝ) ^ 48 * X' ^ 8 ≤ (4 : ℝ) ^ (k + 1) := by
    have hceil_ge : Real.logb 2 X' ≤ (Nat.ceil (Real.logb 2 X') : ℝ) := Nat.le_ceil _
    have h2pow_X : X' ^ 8 ≤ (2 : ℝ) ^ (8 * Nat.ceil (Real.logb 2 X')) := by
      have h1 : (2 : ℝ) ^ (8 * Real.logb 2 X') ≤ (2 : ℝ) ^ ((8 * Nat.ceil (Real.logb 2 X') : ℕ) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast; linarith
      rw [Real.rpow_natCast] at h1
      have h2 : (2 : ℝ) ^ (8 * Real.logb 2 X') = X' ^ 8 := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hX'pos, Real.rpow_ofNat]
      rwa [h2] at h1
    have h4_eq : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ 50 * (2 : ℝ) ^ (8 * Nat.ceil (Real.logb 2 X')) := by
      dsimp only [k, keepOptionalFieldOrder]
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
      have hexp : 2 * (24 + 4 * Nat.ceil (Real.logb 2 X') + 1) = 50 + 8 * Nat.ceil (Real.logb 2 X') := by ring
      rw [hexp, pow_add]
    rw [h4_eq]
    have h50 : (2 : ℝ) ^ 48 ≤ (2 : ℝ) ^ 50 := by norm_num
    exact mul_le_mul h50 h2pow_X (by positivity) (by positivity)
  have hprod_le : (4 * (T : ℝ) * b_star * Real.sqrt (r * (N : ℝ))) * (16 * ((M : ℝ) + 1) * X') ≤
      (4 : ℝ) ^ (k + 1) := by
    have hLHS : (4 * (T : ℝ) * b_star * Real.sqrt (r * (N : ℝ))) * (16 * ((M : ℝ) + 1) * X') ≤
        (4 * (12 * X') * (128 * X' ^ 2) * (2 ^ 23 * X' ^ 2)) * (16 * X' * X') := by
      have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg _
      have hrN_nn : 0 ≤ Real.sqrt (r * (N : ℝ)) := Real.sqrt_nonneg _
      gcongr
    have hnum : (4 * (12 * X') * (128 * X' ^ 2) * (2 ^ 23 * X' ^ 2)) * (16 * X' * X') ≤
        (2 : ℝ) ^ 48 * X' ^ 8 := by
      have hX7 : X' ^ 7 ≤ X' ^ 8 := by
        have h1 : (1 : ℝ) ≤ X' := by linarith
        calc X' ^ 7 = X' ^ 7 * 1 := (mul_one _).symm
          _ ≤ X' ^ 7 * X' := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = X' ^ 8 := by ring
      have hc : (4 * 12 * 128 * 2 ^ 23 * 16 : ℝ) ≤ 2 ^ 48 := by norm_num
      calc (4 * (12 * X') * (128 * X' ^ 2) * (2 ^ 23 * X' ^ 2)) * (16 * X' * X')
          = (4 * 12 * 128 * 2 ^ 23 * 16 : ℝ) * X' ^ 7 := by ring
        _ ≤ (2 : ℝ) ^ 48 * X' ^ 8 := mul_le_mul hc hX7 (by positivity) (by positivity)
    exact hLHS.trans (hnum.trans h4pow)
  refine ⟨hk_log, ?_⟩
  rw [_root_.one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hprod_le

end OptionalLinearFieldTruncation

end WUP.WeakMeasurement
