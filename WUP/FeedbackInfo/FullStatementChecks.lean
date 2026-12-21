import WUP.WeakMeasurement.RetainedBatchCore
import WUP.InfoGain

noncomputable section

namespace WUP.FeedbackInfo
open BigOperators Matrix MeasureTheory WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-- The register variance floor of A.1 and B.1 is a minimum, for arbitrary
Hermitian tests on a nonempty finite register. -/
theorem minRegVar_attained {M : ℕ} {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (S : Fin M → HermitianMat d ℂ) :
    ∃ τ : MState d, regVarSum S τ = minRegVar S := by
  have hc (A : HermitianMat d ℂ) : Continuous (fun ρ : MState d => ρ.exp_val A) := by
    have heq : (fun ρ : MState d => ρ.exp_val A) =
        fun ρ => Complex.re (∑ x : d, ∑ y : d, ρ.m x y * A.mat y x) := by
      funext ρ
      change Complex.re (ρ.m * A.mat).trace = _
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [heq]
    apply Complex.continuous_re.comp
    apply continuous_finsetSum
    intro x _
    apply continuous_finsetSum
    intro y _
    have hentry : Continuous (fun ρ : MState d => ρ.m x y) :=
      (continuous_apply y).comp ((continuous_apply x).comp MState.Continuous_Matrix)
    exact hentry.mul continuous_const
  have h : Continuous (regVarSum S) :=
    continuous_finsetSum _ fun i _ => (hc (S i ^ 2)).sub ((hc (S i)).pow 2)
  obtain ⟨x₀⟩ := ‹Nonempty d›
  let φ : Ket d := ⟨fun x => if x = x₀ then 1 else 0, by
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro x _ hx; simp [hx]
    · simp⟩
  obtain ⟨τ, _, hτ⟩ := isCompact_univ.exists_isMinOn
    ⟨MState.pure φ, Set.mem_univ _⟩ h.continuousOn
  exact ⟨τ, le_antisymm (le_csInf ⟨_, τ, rfl⟩ (by
    rintro _ ⟨σ, rfl⟩
    exact hτ (Set.mem_univ σ))) (minRegVar_le S τ)⟩

variable {k : ℕ} {d : Type} [Fintype d] [DecidableEq d]

/-- Expected number of mismatches in a pretty good measurement. -/
def pgmHamming (p : ProbDistribution (SignVec k)) (ρ : SignVec k → MState d) : ℝ :=
  ∑ s, (p s : ℝ) * ∑ t, ((pgmPOVM p ρ).measure (ρ s) t : ℝ) *
    ∑ a : Fin k, if s a = t a then (0 : ℝ) else 1

lemma sum_pgmRisk_signs (p : ProbDistribution (SignVec k)) (ρ : SignVec k → MState d) :
    ∑ a : Fin k, pgmRisk p ρ (signCoord a) = 2 * pgmHamming p ρ := by
  unfold pgmRisk pgmHamming
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro a _
  unfold signCoord signVal
  cases s a <;> cases t a <;> norm_num <;> ring

/-- Expected Hamming distance including the auxiliary record randomness. -/
def replayHamming (p : ProbDistribution (SignVec k)) (ρ : SignVec k → MState d) : ℝ :=
  ∫ h in (0 : ℝ)..1, 3 * h ^ 2 * pgmHamming p (fun s => recState k h s ⊗ᴹ ρ s)

lemma sum_replayRisk_signs (p : ProbDistribution (SignVec k)) (ρ : SignVec k → MState d) :
    ∑ a : Fin k, replayRisk p ρ (signCoord a) = 2 * replayHamming p ρ := by
  unfold replayRisk replayHamming
  rw [← intervalIntegral.integral_finsetSum fun a _ =>
    intervalIntegrable_replayRisk_integrand p ρ (signCoord a),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro h _
  dsimp only
  rw [← Finset.mul_sum, sum_pgmRisk_signs]
  ring

/-- D.2, lines 164–166, at fixed public data, even for a nonuniform prior. -/
theorem replayGain_eq_twice_hamming_drop {b : Type} [Fintype b] [DecidableEq b]
    (p : ProbDistribution (SignVec k)) (ρ : SignVec k → MState d)
    (τ : SignVec k → MState b) :
    ∑ a : Fin k, replayGain p ρ τ (signCoord a) =
      2 * (replayHamming p ρ - replayHamming p (fun s => ρ s ⊗ᴹ τ s)) := by
  unfold replayGain
  rw [Finset.sum_sub_distrib, sum_replayRisk_signs, sum_replayRisk_signs, mul_sub]

/-- D.2 averaged over the public data. The two spaces may differ in dimension
because the new replay is appended only to the second record. -/
theorem replayGain_eq_twice_hamming_drop_public {Ω b : Type} [MeasurableSpace Ω]
    [Fintype b] [DecidableEq b] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ProbDistribution (SignVec k)) (ρ : Ω → SignVec k → MState d)
    (τ : Ω → SignVec k → MState b)
    (hbefore : Integrable (fun ω => replayHamming p (ρ ω)) μ)
    (hafter : Integrable (fun ω => replayHamming p (fun s => ρ ω s ⊗ᴹ τ ω s)) μ) :
    (∫ ω, ∑ a : Fin k, replayGain p (ρ ω) (τ ω) (signCoord a) ∂μ) =
      2 * ((∫ ω, replayHamming p (ρ ω) ∂μ) -
        ∫ ω, replayHamming p (fun s => ρ ω s ⊗ᴹ τ ω s) ∂μ) := by
  simp_rw [replayGain_eq_twice_hamming_drop]
  rw [integral_const_mul, integral_sub hbefore hafter]

/-- B.1 with the same minimizing state in both bounds and the spectral
minimum on the left of the upper bound. -/
theorem spread_floor_attained {B M : ℕ} [Nonempty d] (hB : 2 ≤ B)
    (S : Fin M → HermitianMat d ℂ) :
    ∃ τ : MState d, regVarSum S τ = minRegVar S ∧
      ((1 - 2 / (B : ℝ)) * regVarSum S τ) • (1 : HermitianMat (Fin B → d) ℂ) ≤ spreadOpJ B S ∧
      lambdaMin (spreadOpJ B S) ≤ (1 - 1 / (B : ℝ)) * regVarSum S τ := by
  obtain ⟨τ, hτ⟩ := minRegVar_attained S
  obtain ⟨hl, i, hi⟩ := lem_spread_floor hB S
  refine ⟨τ, hτ, ?_⟩
  rw [hτ]
  exact ⟨hl, (lambdaMin_le_eigenvalues _ i).trans hi⟩

end WUP.FeedbackInfo


