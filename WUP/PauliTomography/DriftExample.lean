import WUP.PauliTomography.Core

/-! The product-state illustration from Appendix E. Each local pure state
is the first column of a two-dimensional unitary. Varying that unitary
parametrizes its full single-qubit orbit. -/

noncomputable section
namespace WUP.PauliTomography
open WUP.Foundations Matrix
open scoped ComplexOrder

def orbitMean (U : Matrix Qubit Qubit ℂ) (p : Pauli1) : ℝ :=
  (star (fun j => U j 0) ⬝ᵥ (pauli1Mat p *ᵥ (fun j => U j 0))).re

def orbitVariance (U : Matrix Qubit Qubit ℂ) : ℝ :=
  (1 - orbitMean U .X ^ 2) + (1 - orbitMean U .Z ^ 2)

theorem orbitVariance_min :
    IsLeast {v | ∃ U ∈ Matrix.unitaryGroup Qubit ℂ, v = orbitVariance U} 1 := by
  constructor
  · refine ⟨1, one_mem _, ?_⟩
    norm_num [orbitVariance, orbitMean, pauli1Mat, Qubit.X, Qubit.Z,
      dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.one_apply]
  · rintro v ⟨U,hU,rfl⟩
    have h := congrArg Complex.re (congrFun₂ (Matrix.mem_unitaryGroup_iff'.mp hU) 0 0)
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Matrix.star_eq_conjTranspose] at h
    have hsq := congrArg (fun t : ℝ => t ^ 2) h
    simp [orbitVariance, orbitMean, pauli1Mat, Qubit.X, Qubit.Z, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Complex.mul_re]
    nlinarith only [hsq, sq_nonneg ((U 0 0).re * (U 1 0).im - (U 0 0).im * (U 1 0).re)]

theorem orbitMean_realize {x y z : ℝ} (hz : -1 < z) (hs : x^2 + y^2 + z^2 = 1) :
    ∃ U ∈ Matrix.unitaryGroup Qubit ℂ,
      orbitMean U .X = x ∧ orbitMean U .Y = y ∧ orbitMean U .Z = z := by
  let a := Real.sqrt ((1+z)/2)
  let b := x / (2*a)
  let c := y / (2*a)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hsqa : a^2 = (1+z)/2 := Real.sq_sqrt (by linarith)
  have hb : 2*a*b = x := mul_div_cancel₀ _ (by positivity)
  have hc : 2*a*c = y := mul_div_cancel₀ _ (by positivity)
  have hn : a^2 + b^2 + c^2 = 1 := by
    apply mul_left_cancel₀ (show 4*a^2 ≠ 0 by positivity)
    rw [← hb, ← hc, show z = 2*a^2 - 1 by linarith] at hs
    linarith
  let U : Matrix Qubit Qubit ℂ := !![(a:ℂ), -(b:ℂ)+c*Complex.I; (b:ℂ)+c*Complex.I, (a:ℂ)]
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose]
    ext i j <;> apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.mul_re,
        Complex.mul_im] <;> linarith
  all_goals
    simp [U, orbitMean, pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    linarith

/-- Two local tests per factor. The total variance and the squared mean
norm use the paper's halved observables. -/
theorem productDriftExample {n : ℕ} {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/16)
    (s t : Fin n → ℝ) (hs : ∀ i, |s i| = 1) (ht : ∀ i, |t i| = 1) :
    ∃ U : Fin n → Matrix Qubit Qubit ℂ,
      (∀ i, U i ∈ Matrix.unitaryGroup Qubit ℂ ∧
        orbitMean (U i) .X = s i * (8*a) ∧
        orbitMean (U i) .Y = Real.sqrt (1-128*a^2) ∧
        orbitMean (U i) .Z = t i * (8*a) ∧
        orbitVariance (U i) - 1 = 1-128*a^2 ∧ 1/2 ≤ orbitVariance (U i) - 1) ∧
      (∑ i, ((orbitMean (U i) .X / 2)^2 + (orbitMean (U i) .Z / 2)^2)) =
        16 * (2*(n:ℝ)) * a^2 ∧
      (∑ i, orbitVariance (U i) / 4) = (n:ℝ) * (2-128*a^2)/4 := by
  have h : 128*a^2 ≤ 1/2 := by nlinarith
  have hsq : ∀ u : ℝ, |u| = 1 → (u * (8*a))^2 = 64*a^2 := by
    intro u hu
    rw [mul_pow, ← sq_abs, hu]
    ring
  have hlocal (i : Fin n) := orbitMean_realize
    (x := s i * (8*a)) (y := Real.sqrt (1-128*a^2)) (z := t i * (8*a))
    (by have := abs_le.mp (ht i).le; nlinarith [mul_nonneg (show 0 ≤ t i + 1 by linarith) ha.le])
    (by rw [hsq _ (hs i), hsq _ (ht i), Real.sq_sqrt (by linarith)]; ring)
  choose U hU hX hY hZ using hlocal
  have hv (i : Fin n) : orbitVariance (U i) = 2 - 128*a^2 := by
    rw [orbitVariance, hX, hZ, hsq _ (hs i), hsq _ (ht i)]
    ring
  refine ⟨U, fun i => ⟨hU i,hX i,hY i,hZ i,by rw [hv]; ring,by rw [hv]; linarith⟩,?_,?_⟩
  · have hl (i : Fin n) : (orbitMean (U i) .X / 2)^2 + (orbitMean (U i) .Z / 2)^2 =
        32*a^2 := by
      rw [hX, hZ, div_pow, div_pow, hsq _ (hs i), hsq _ (ht i)]
      ring
    simp_rw [hl]
    simp [Finset.sum_const]
    <;> ring
  · simp_rw [hv]
    simp [Finset.sum_const]
    <;> ring

end WUP.PauliTomography

