import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Exact compression of the noisy-averages pointer on a grid

Use the dimensionless coordinate `x = N y` and support radius `r = N w`.
The grid then has unit spacing. Reflection about the midpoint makes the two
trigonometric components orthogonal on each bin. Multiplying their expansion
coefficients by their L² norms yields a real qubit with the same bin Gram matrix.
-/

open MeasureTheory Set
noncomputable section

namespace WUP.NoisyAverages

/-- Count-conditioned wavefunction in grid units. -/
def pointer (r k : ℕ) (x : ℝ) : ℝ :=
  if |x - (k : ℝ)| ≤ (r : ℝ) then (Real.sqrt r)⁻¹ * Real.cos (Real.pi * (x - k) / (2 * r)) else 0

private theorem boundary_zero {r : ℕ} (hr : 0 < r) {z : ℝ} (hz : |z| = (r : ℝ)) :
    (Real.sqrt r)⁻¹ * Real.cos (Real.pi * z / (2 * r)) = 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h] at hz
    rw [hz, show Real.pi * (r : ℝ) / (2 * r) = Real.pi / 2 by field_simp,
      Real.cos_pi_div_two, mul_zero]
  · rw [abs_of_nonpos h] at hz
    rw [show z = -(r : ℝ) by linarith, mul_neg, neg_div, Real.cos_neg,
      show Real.pi * (r : ℝ) / (2 * r) = Real.pi / 2 by field_simp,
      Real.cos_pi_div_two, mul_zero]

theorem continuous_pointer {r : ℕ} (hr : 0 < r) (k : ℕ) : Continuous (pointer r k) := by
  unfold pointer
  apply continuous_if_le
  all_goals first | fun_prop | exact fun x hx => boundary_zero hr hx

theorem pointer_zero {r : ℕ} (hr : 0 < r) (k : ℕ) {x : ℝ}
    (hx : (r : ℝ) ≤ |x - k|) : pointer r k x = 0 := by
  unfold pointer
  split
  · rename_i h
    exact boundary_zero hr (le_antisymm h hx)
  · rfl

/-- Angle measured from the bin center. -/
def binPhase (r : ℕ) (b : ℤ) (x : ℝ) : ℝ :=
  Real.pi * (x - ((b : ℝ) + 1 / 2)) / (2 * r)

/-- The two real functions on a bin, prior to normalization. -/
def component (r : ℕ) (b : ℤ) (q : Bool) (x : ℝ) : ℝ :=
  if q then Real.sin (binPhase r b x) else Real.cos (binPhase r b x)

/-- Coefficients in the unnormalized orthogonal basis. -/
def amplitude (r k : ℕ) (b : ℤ) (q : Bool) : ℝ :=
  if (k : ℤ) - r ≤ b ∧ b + 1 ≤ (k : ℤ) + r then
    (Real.sqrt r)⁻¹ * component r b q k
  else 0

/-- Finite amplitudes in the bin and qubit registers. -/
def coeff (r k : ℕ) (b : ℤ) (q : Bool) : ℝ :=
  amplitude r k b q * Real.sqrt (∫ x in (b : ℝ)..((b : ℝ) + 1), component r b q x ^ 2)

theorem pointer_on_bin {r : ℕ} (hr : 0 < r) (k : ℕ) (b : ℤ) {x : ℝ}
    (hx : x ∈ Icc (b : ℝ) ((b : ℝ) + 1)) :
    pointer r k x = amplitude r k b false * component r b false x +
      amplitude r k b true * component r b true x := by
  obtain ⟨hl, hu⟩ := hx
  by_cases h : (k : ℤ) - r ≤ b ∧ b + 1 ≤ (k : ℤ) + r
  · have h₁ : (k : ℝ) - r ≤ b := by exact_mod_cast h.1
    have h₂ : (b : ℝ) + 1 ≤ (k : ℝ) + r := by exact_mod_cast h.2
    have he : |x - k| ≤ (r : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hφ : Real.pi * (x - k) / (2 * (r : ℝ)) = binPhase r b x - binPhase r b k := by
      unfold binPhase
      ring
    simp only [pointer, ite_eq_left he, hφ, Real.cos_sub, amplitude, ite_eq_left h, component,
      Bool.false_eq_true, ite_false, ite_true]
    ring
  · have he : (r : ℝ) ≤ |x - k| := by
      rcases show b + 1 ≤ (k : ℤ) - r ∨ (k : ℤ) + r ≤ b by omega with hs | hs
      · have hs' : (b : ℝ) + 1 ≤ (k : ℝ) - r := by exact_mod_cast hs
        linarith [neg_le_abs (x - (k : ℝ))]
      · have hs' : (k : ℝ) + r ≤ b := by exact_mod_cast hs
        linarith [le_abs_self (x - (k : ℝ))]
    simp only [pointer_zero hr k he, amplitude, ite_eq_right h, zero_mul, add_zero]

/-- Reflection about the midpoint negates just the sine factor. -/
theorem component_orthogonal (r : ℕ) (b : ℤ) :
    (∫ x in (b : ℝ)..((b : ℝ) + 1), component r b false x * component r b true x) = 0 := by
  let f := fun x => component r b false x * component r b true x
  have href : (fun x => f (2 * (b : ℝ) + 1 - x)) = fun x => -f x := by
    funext x
    have hp : binPhase r b (2 * (b : ℝ) + 1 - x) = -binPhase r b x := by
      unfold binPhase
      ring
    simp [f, component, hp]
  have h := intervalIntegral.integral_comp_sub_left (a := (b : ℝ)) (b := (b : ℝ) + 1)
    f (2 * (b : ℝ) + 1)
  rw [href, intervalIntegral.integral_neg,
    show 2 * (b : ℝ) + 1 - (b + 1) = (b : ℝ) by ring,
    show 2 * (b : ℝ) + 1 - b = (b : ℝ) + 1 by ring] at h
  change (∫ x in (b : ℝ)..((b : ℝ) + 1), f x) = 0
  linarith

private theorem component_continuous (r : ℕ) (b : ℤ) (q : Bool) :
    Continuous (component r b q) := by
  unfold component binPhase
  cases q <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

/-- Binwise inner products agree for every pair of counts, including
bins meeting a support only at its boundary. -/
theorem bin_inner {r : ℕ} (hr : 0 < r) (k l : ℕ) (b : ℤ) :
    (∫ x in (b : ℝ)..((b : ℝ) + 1), pointer r k x * pointer r l x) =
      ∑ q : Bool, coeff r k b q * coeff r l b q := by
  let c := component r b false
  let s := component r b true
  let A := amplitude r k b false * amplitude r l b false
  let B := amplitude r k b true * amplitude r l b true
  let D := amplitude r k b false * amplitude r l b true +
    amplitude r k b true * amplitude r l b false
  have hc : Continuous c := component_continuous _ _ _
  have hs : Continuous s := component_continuous _ _ _
  have hcc : Continuous (fun x => A * c x ^ 2) := by fun_prop
  have hss : Continuous (fun x => B * s x ^ 2) := by fun_prop
  have hcs : Continuous (fun x => D * (c x * s x)) := by fun_prop
  have hsum : Continuous (fun x => A * c x ^ 2 + B * s x ^ 2) := hcc.add hss
  have hn (q : Bool) : 0 ≤ ∫ x in (b : ℝ)..((b : ℝ) + 1), component r b q x ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hd (q : Bool) : coeff r k b q * coeff r l b q =
      (amplitude r k b q * amplitude r l b q) *
        ∫ x in (b : ℝ)..((b : ℝ) + 1), component r b q x ^ 2 := by
    unfold coeff
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hn q)]
  calc
    _ = ∫ x in (b : ℝ)..((b : ℝ) + 1), A * c x ^ 2 + B * s x ^ 2 + D * (c x * s x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith : (b : ℝ) ≤ (b : ℝ) + 1)] at hx
      dsimp only
      rw [pointer_on_bin hr k b hx, pointer_on_bin hr l b hx]
      dsimp [A, B, D, c, s]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hsum.intervalIntegrable _ _) (hcs.intervalIntegrable _ _),
        intervalIntegral.integral_add (hcc.intervalIntegrable _ _) (hss.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, Fintype.sum_bool, hd, hd]
      dsimp [A, B, c, s]
      rw [component_orthogonal]
      ring

/-- The squared component norms are independent of the bin. The formula
also gives the only two nontrivial normalization constants needed for synthesis. -/
theorem component_integral {r : ℕ} (hr : 0 < r) (b : ℤ) (q : Bool) :
    (∫ x in (b : ℝ)..((b : ℝ) + 1), component r b q x ^ 2) =
      (1 : ℝ) / 2 + (if q then -1 else 1) * (r : ℝ) *
        Real.sin (Real.pi / (2 * (r : ℝ))) / Real.pi := by
  let a := Real.pi / (r : ℝ)
  let d := a * ((b : ℝ) + 1 / 2)
  let u : ℝ := (if q then -1 else 1) / 2
  have ha : a ≠ 0 := by unfold a; positivity
  have hl : a * b - d = -(Real.pi / (2 * (r : ℝ))) := by unfold d a; ring
  have hu : a * ((b : ℝ) + 1) - d = Real.pi / (2 * (r : ℝ)) := by unfold d a; ring
  have hi := intervalIntegral.integral_comp_mul_sub (a := (b : ℝ)) (b := (b : ℝ) + 1)
    Real.cos ha d
  rw [hl, hu, smul_eq_mul, integral_cos, Real.sin_neg] at hi
  have hc : Continuous (fun x : ℝ => u * Real.cos (a * x - d)) := by fun_prop
  calc
    _ = ∫ x in (b : ℝ)..((b : ℝ) + 1), (1 : ℝ) / 2 + u * Real.cos (a * x - d) := by
      apply intervalIntegral.integral_congr
      intro x _
      have hp : a * x - d = 2 * binPhase r b x := by unfold d a binPhase; ring
      dsimp only
      rw [hp, Real.cos_two_mul]
      cases q <;> simp [component, u] <;> linarith [Real.sin_sq_add_cos_sq (binPhase r b x)]
    _ = _ := by
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, hi]
      unfold a u
      rw [inv_div]
      ring


/-- Both trigonometric components have strictly positive norm. -/
theorem component_integral_pos {r : ℕ} (hr : 0 < r) (b : ℤ) (q : Bool) :
    0 < ∫ x in (b : ℝ)..((b : ℝ) + 1), component r b q x ^ 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp := Real.pi_pos
  have ht : 0 < Real.pi / (2 * (r : ℝ)) := by positivity
  have ht' : Real.pi / (2 * (r : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (r : ℝ))]
    nlinarith
  have hs := Real.sin_pos_of_pos_of_lt_pi ht ht'
  have hs' := Real.sin_lt ht
  rw [component_integral hr]
  cases q
  · simp only [Bool.false_eq_true, ite_false]
    positivity
  · simp only [ite_true]
    rw [lt_div_iff₀ (by positivity : 0 < 2 * (r : ℝ))] at hs'
    field_simp
    linarith

/-- The two normalized basis functions, restricted to their bin in all integrals. -/
def binBasis (r : ℕ) (b : ℤ) (q : Bool) (x : ℝ) : ℝ :=
  (Real.sqrt (∫ t in (b : ℝ)..((b : ℝ) + 1), component r b q t ^ 2))⁻¹ * component r b q x

theorem binBasis_orthonormal {r : ℕ} (hr : 0 < r) (b : ℤ) (q p : Bool) :
    (∫ x in (b : ℝ)..((b : ℝ) + 1), binBasis r b q x * binBasis r b p x) =
      if q = p then 1 else 0 := by
  unfold binBasis
  simp_rw [mul_mul_mul_comm (Real.sqrt _)⁻¹ (component r b q _) (Real.sqrt _)⁻¹ (component r b p _)]
  rw [intervalIntegral.integral_const_mul]
  by_cases he : q = p
  · subst p
    have hp := component_integral_pos hr b q
    rw [ite_eq_left rfl, ← mul_inv, Real.mul_self_sqrt hp.le]
    simp_rw [← pow_two]
    exact inv_mul_cancel₀ hp.ne'
  · have ho : (∫ x in (b : ℝ)..((b : ℝ) + 1), component r b q x * component r b p x) = 0 := by
      cases q <;> cases p
      · contradiction
      · exact component_orthogonal _ _
      · simp_rw [mul_comm (component r b true _)]
        exact component_orthogonal _ _
      · contradiction
    rw [ite_eq_right he, ho, mul_zero]

/-- The finite amplitudes reconstruct the full pointer throughout the closed bin. -/
theorem pointer_expansion {r : ℕ} (hr : 0 < r) (k : ℕ) (b : ℤ) {x : ℝ}
    (hx : x ∈ Icc (b : ℝ) ((b : ℝ) + 1)) :
    pointer r k x = ∑ q : Bool, coeff r k b q * binBasis r b q x := by
  have h (q : Bool) : coeff r k b q * binBasis r b q x =
      amplitude r k b q * component r b q x := by
    unfold coeff binBasis
    rw [mul_assoc, ← mul_assoc _ _ (component r b q x),
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (component_integral_pos hr b q)).ne', one_mul]
  rw [pointer_on_bin hr k b hx, Fintype.sum_bool, h, h, add_comm]

/-- The paper's wavefunction, before changing units. -/
def wavefunction (N : ℕ) (w : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  if |y - (k : ℝ) / N| ≤ w then
    (Real.sqrt w)⁻¹ * Real.cos (Real.pi * (y - (k : ℝ) / N) / (2 * w))
  else 0

theorem wavefunction_eq {N r : ℕ} {w : ℝ} (hN : 0 < N) (hw : (N : ℝ) * w = r)
    (k : ℕ) (y : ℝ) :
    wavefunction N w k y = Real.sqrt N * pointer r k (N * y) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he : (N : ℝ) * y - k = (N : ℝ) * (y - (k : ℝ) / N) := by
    rw [mul_sub, mul_div_cancel₀ _ hN'.ne']
  have hi : |(N : ℝ) * y - k| ≤ (r : ℝ) ↔ |y - (k : ℝ) / N| ≤ w := by
    rw [he, abs_mul, abs_of_pos hN', ← hw, mul_le_mul_iff_right₀ hN']
  unfold wavefunction pointer
  simp only [hi]
  split
  · rw [he, ← hw, Real.sqrt_mul hN'.le, mul_inv, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hN').ne', one_mul]
    congr 2
    rw [show Real.pi * ((N : ℝ) * (y - (k : ℝ) / N)) =
        (N : ℝ) * (Real.pi * (y - (k : ℝ) / N)) by ring,
      show 2 * ((N : ℝ) * w) = (N : ℝ) * (2 * w) by ring,
      mul_div_mul_left _ _ hN'.ne']
  · rw [mul_zero]

/-- Exact bin-wise inner product in the original readout coordinate. -/
theorem wavefunction_inner {N r : ℕ} {w : ℝ} (hN : 0 < N) (hw : (N : ℝ) * w = r)
    (hr : 0 < r) (k l : ℕ) (b : ℤ) :
    (∫ y in (b : ℝ) / N..((b : ℝ) + 1) / N, wavefunction N w k y * wavefunction N w l y) =
      ∑ q : Bool, coeff r k b q * coeff r l b q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := (b : ℝ) / N) (b := ((b : ℝ) + 1) / N)
    (fun x => pointer r k x * pointer r l x) (N : ℝ)
  rw [smul_eq_mul, mul_div_cancel₀ _ hN'.ne', mul_div_cancel₀ _ hN'.ne',
    bin_inner hr k l b] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [wavefunction_eq hN hw, wavefunction_eq hN hw, mul_mul_mul_comm,
    Real.mul_self_sqrt hN'.le]

end WUP.NoisyAverages
