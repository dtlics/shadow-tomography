import WUP.Paper.PointerBins

/-!
# Noisy averages: normalization and finite support of the pointer

Work in the variable x = N y. Register index i denotes bin i − r, with r = N w.
-/

noncomputable section
namespace WUP.NoisyAverages

open MeasureTheory

private lemma mass_cover {f : ℝ → ℝ} {r k a b : ℝ} (hr : 0 ≤ r)
    (hf : ∀ x, ¬ |x - k| ≤ r → f x = 0) (ha : a ≤ k - r) (hb : k + r ≤ b) :
    (∫ x in a..b, f x) = ∫ x, f x := by
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ b), ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h : ¬ |x - k| ≤ r := by
    intro h
    obtain ⟨hl, hu⟩ := abs_le.mp h
    exact hx ⟨by linarith, by linarith⟩
  exact hf x h

private lemma cos_square_window {r : ℝ} (hr : 0 < r) :
    (∫ x in -r..r, Real.cos (Real.pi * x / (2 * r)) ^ 2) = r := by
  let c := Real.pi / (2 * r)
  have hc : 0 < c := by unfold c; positivity
  have he : c * r = Real.pi / 2 := by unfold c; field_simp
  have h := intervalIntegral.integral_comp_mul_left (a := -r) (b := r)
    (fun t => Real.cos t ^ 2) hc.ne'
  simp only [smul_eq_mul, mul_neg, he, integral_cos_sq, Real.cos_neg, Real.cos_pi_div_two] at h
  simp_rw [show ∀ x : ℝ, Real.pi * x / (2 * r) = c * x from fun x => by unfold c; ring]
  rw [h]
  unfold c
  have hp := Real.pi_pos
  field_simp
  ring

private lemma cosine_mass {r : ℝ} (hr : 0 < r) (k : ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, f x = if |x - k| ≤ r then
        (Real.sqrt r)⁻¹ * Real.cos (Real.pi * (x - k) / (2 * r)) else 0) :
    (∫ x, f x ^ 2) = 1 := by
  rw [← mass_cover (f := fun x => f x ^ 2) (k := k) hr.le
    (fun x h => by simp [hf, h]) le_rfl le_rfl]
  calc
    _ = ∫ x in k - r..k + r, ((Real.sqrt r)⁻¹)^2 *
        Real.cos (Real.pi * (x - k) / (2 * r)) ^ 2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro x hx
      have h : |x - k| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [hf, ite_eq_left h, mul_pow]
    _ = 1 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right
          (fun t => Real.cos (Real.pi * t / (2 * r)) ^ 2) k,
        show k - r - k = -r by ring, show k + r - k = r by ring, cos_square_window hr,
        inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']

/-- Normalization in the scaled coordinate used by the finite register. -/
theorem pointer_mass {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (∫ x, pointer r k x ^ 2) = 1 :=
  cosine_mass (Nat.cast_pos.mpr hr) k (pointer r k) (fun _ => rfl)

/-- The original wavefunction is normalized for every positive real width,
even before imposing the grid-alignment condition. -/
theorem wavefunction_mass {w : ℝ} (hw : 0 < w) (N k : ℕ) :
    (∫ y, wavefunction N w k y ^ 2) = 1 :=
  cosine_mass hw ((k : ℝ) / N) (wavefunction N w k) (fun _ => rfl)

/-- If a bin's interior misses the support, both qubit amplitudes are zero. -/
theorem coeff_off_window {r k : ℕ} {b : ℤ}
    (hb : b < (k : ℤ) - r ∨ (k : ℤ) + r ≤ b) (q : Bool) : coeff r k b q = 0 := by
  have h : ¬ ((k : ℤ) - r ≤ b ∧ b + 1 ≤ (k : ℤ) + r) := by omega
  simp only [coeff, amplitude, ite_eq_right h, zero_mul]

/-- The same finite register works for every possible accepting count. -/
theorem coeff_outside {N r k : ℕ} (_hr : 0 < r) (hk : k ≤ N) {b : ℤ}
    (hb : b < -(r : ℤ) ∨ (N : ℤ) + r ≤ b) (q : Bool) : coeff r k b q = 0 :=
  coeff_off_window (by omega) q

/-- The finite register preserves overlaps even between distinct count sectors.
One factor already has support in the register, so only its count needs a bound. -/
theorem coeff_gram {N r k : ℕ} (hr : 0 < r) (hk : k ≤ N) (l : ℕ) :
    (∑ i : Fin (N + 2*r), ∑ q : Bool,
      coeff r k ((i.val : ℤ) - (r : ℤ)) q * coeff r l ((i.val : ℤ) - (r : ℤ)) q) =
      ∫ x, pointer r k x * pointer r l x := by
  let a : ℕ → ℝ := fun i => (i : ℝ) - r
  have hcont := (continuous_pointer hr k).mul (continuous_pointer hr l)
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun x => pointer r k x * pointer r l x) (a := a) (n := N + 2*r)
    (fun _ _ => hcont.intervalIntegrable _ _)
  rw [← Fin.sum_univ_eq_sum_range] at hs
  calc
    _ = ∑ i : Fin (N + 2*r), ∫ x in a i.val..a (i.val + 1), pointer r k x * pointer r l x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← bin_inner hr k l]
      simp only [a]
      push_cast
      rw [show (i.val : ℝ) + 1 - r = (i.val : ℝ) - r + 1 by ring]
    _ = ∫ x in a 0..a (N + 2*r), pointer r k x * pointer r l x := hs
    _ = ∫ x, pointer r k x * pointer r l x := by
      apply mass_cover (k := (k : ℝ)) (Nat.cast_nonneg r)
      · intro x hx
        simp [pointer, hx]
      · unfold a
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      · have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
        unfold a
        push_cast
        linarith

/-- Splitting the scaled integral at integer boundaries preserves unit mass. -/
theorem coeff_norm {N r k : ℕ} (hr : 0 < r) (hk : k ≤ N) :
    (∑ i : Fin (N + 2*r), ∑ q : Bool, (coeff r k ((i.val : ℤ) - (r : ℤ)) q)^2) = 1 := by
  simp only [sq]
  rw [coeff_gram hr hk]
  simpa only [sq] using pointer_mass hr k

/-- Amplitude of the finite pointer on a bin and one auxiliary qubit. -/
def pointerState (N r k : ℕ) (z : Fin (N + 2*r) × Bool) : ℝ :=
  coeff r k ((z.1.val : ℤ) - (r : ℤ)) z.2

theorem pointerState_norm {N r k : ℕ} (hr : 0 < r) (hk : k ≤ N) :
    (∑ z, pointerState N r k z ^ 2) = 1 := by
  rw [Fintype.sum_prod_type]
  exact coeff_norm hr hk

/-- For w ≤ 1, the register has at most 3 N bins and two amplitudes per bin. -/
theorem pointerState_size {N r : ℕ} (hw : r ≤ N) :
    N + 2*r ≤ 3*N ∧ Fintype.card (Fin (N + 2*r) × Bool) ≤ 6*N := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

end WUP.NoisyAverages
