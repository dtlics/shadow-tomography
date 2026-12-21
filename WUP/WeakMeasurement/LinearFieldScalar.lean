import WUP.WeakMeasurement.AnalyticRefinements

/-! Scalar removal in the optional linear field of Appendix KEEP. -/
noncomputable section
namespace WUP.WeakMeasurement
open BigOperators Matrix WUP.Foundations
open scoped Kronecker HermitianMat

private lemma linearField_shift {d : Type} [Fintype d] [DecidableEq d]
    (H L : HermitianMat d ℂ) (c t : ℝ)
    (h : H.mat = L.mat - (c : ℂ) • (1 : Matrix d d ℂ)) :
    Complex.exp (Complex.I * ((-(t*c) : ℝ) : ℂ)) • unitaryEvol H t = unitaryEvol L t := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix d d ℂ)
  have he (z : ℂ) : Complex.exp z • (1 : Matrix d d ℂ) = NormedSpace.exp (z • (1 : Matrix d d ℂ)) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa only [Algebra.algebraMap_eq_smul_one] using
      NormedSpace.map_exp (algebraMap ℂ (Matrix d d ℂ)) (continuous_algebraMap ℂ _) z
  let z := Complex.I * ((-(t*c) : ℝ) : ℂ)
  have hc : Commute (z • (1 : Matrix d d ℂ)) ((-Complex.I * (t : ℂ)) • H.mat) :=
    (Commute.one_left _).smul_left _
  have hz : z = (-Complex.I * (t : ℂ)) * (c : ℂ) := by unfold z; push_cast; ring
  unfold unitaryEvol
  rw [← one_mul (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.mat)), ← Matrix.smul_mul,
    he, ← NormedSpace.exp_add_of_commute hc, hz, h, smul_sub, smul_smul, add_sub_cancel]

lemma sum_batchAvgD_linearField {B M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hB : 1 ≤ B) (S : Fin M → HermitianMat d ℂ) (hsquare : ∑ i, S i ^ 2 = 1) :
    ∑ i, (batchAvgD B S i).mat = 1 := by
  have hk (k : Fin B) : ∑ i, (regHerm k (S i ^ 2)).mat = 1 := by
    rw [← regOp_one k (d := d), ← HermitianMat.mat_one, ← hsquare, HermitianMat.mat_finset_sum]
    ext x y
    simp only [Matrix.sum_apply, regHerm_mat, regOp_apply]
    split_ifs <;> simp_all only [Finset.sum_const_zero]
  simp only [batchAvgD, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

private lemma lifted_linearField {B M T N : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hB : 1 ≤ B) (S : Fin M → HermitianMat d ℂ) (hsquare : ∑ i, S i ^ 2 = 1) :
    ∑ i, liftData (T := T) (M := M) (N := N) (batchAvgD B S i).mat = 1 := by
  have h := congrArg (fun A => liftData (T := T) (M := M) (N := N) A)
    (sum_batchAvgD_linearField hB S hsquare)
  dsimp only [liftData] at h
  rw [Matrix.one_kronecker_one] at h
  rw [← h]
  ext x y
  simp only [liftData, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- The optional field with capped coefficients implements the full retained
evolution up to a single global phase. Inactive pulses have duration zero. -/
theorem keepPrefixUnitary_optionalLinearField_phase {B M T N : ℕ}
    {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg] {b : ℝ}
    (hB : 1 ≤ B) (hT : 1 ≤ T) (hb : 1 ≤ b) (S : Fin (M+1) → HermitianMat d_reg ℂ)
    (hsquare : ∑ i, S i ^ 2 = 1) (u : Fin T → ℝ) (_hu : ∀ j, u j ∈ Set.Ioc (0:ℝ) 1) :
    ∃ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) • keepPrefixUnitary B (N := N) S b u T le_rfl =
      piecewiseUnitary (fun j => optionalLinearFieldPulse 4096 j (min (keepBetaRaw T u j.castSucc) b) S)
        (keepEffTime T b u) := by
  let L : Fin T → HermitianMat (KeepSpace B (M+1) T N d_reg) ℂ := fun j =>
    optionalLinearFieldPulse 4096 j (min (keepBetaRaw T u j.castSucc) b) S
  let τ := keepEffTime T b u
  have step (j : Fin T) : ∃ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) •
      unitaryEvol (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) (τ j) =
        unitaryEvol (L j) (τ j) := by
    by_cases ha : keepActive T b u j
    · refine ⟨_, linearField_shift _ _ ((keepBetaRaw T u j.castSucc)^2) _ ?_⟩
      dsimp only [L]
      rw [min_eq_left (keepActive_lt_bstar hT hb ha).le]
      rw [← lifted_linearField (T := T) (N := N) hB S hsquare]
      rfl
    · exact ⟨0, by simp [τ, keepEffTime, ha]⟩
  have pref (k : ℕ) (hk : k ≤ T) :
      ∃ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) • keepPrefixUnitary B (N := N) S b u k hk =
        piecewiseUnitary (fun j : Fin k => L (j.castLE hk)) (fun j => τ (j.castLE hk)) := by
    induction k with
    | zero => exact ⟨0, by simp [keepPrefixUnitary, piecewiseUnitary]⟩
    | succ k ih =>
      obtain ⟨α, hα⟩ := step ⟨k, hk⟩
      obtain ⟨β, hβ⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨α + β, ?_⟩
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_smul]
      have hm := congrArg₂ (· * ·) hα hβ
      rw [Matrix.smul_mul, Matrix.mul_smul] at hm
      exact hm
  exact pref T le_rfl

end WUP.WeakMeasurement

