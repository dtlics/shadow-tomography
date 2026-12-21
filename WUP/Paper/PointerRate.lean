import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace WUP.NoisyAverages

private theorem dyadicCeil (x : ℝ) (hx : 1 ≤ x) :
    ∃ a : ℕ, x ≤ (2 : ℝ)^a ∧ (2 : ℝ)^a < 2*x := by
  have h : ∃ a : ℕ, x ≤ (2 : ℝ)^a := by
    obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt x (show (1 : ℝ) < 2 by norm_num)
    exact ⟨a, ha.le⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases he : Nat.find h with
  | zero => rw [pow_zero]; linarith
  | succ n =>
    have hn := Nat.find_min h (show n < Nat.find h by omega)
    rw [pow_succ]
    linarith

/-- Parameters for the finite pointer, with radius r in grid units. -/
structure PointerRate (M : ℕ) (ε C t w : ℝ) (N r : ℕ) : Prop where
  dyadic : ∃ a b : ℕ, t = 1 / (2 : ℝ)^a ∧ N = 2^b
  lower : ε / 8 < t
  upper : t ≤ ε / 4
  width : w = t / 4
  batch : C * Real.sqrt M / t^2 ≤ N
  least : (N : ℝ) < 2 * (C * Real.sqrt M / t^2)
  cost : (N : ℝ) < 128 * C * Real.sqrt M / ε^2
  large : 32 < (N : ℝ) * t^2
  grid : (N : ℝ) * w = r
  radius : 0 < r
  radius_le : r ≤ N
  positive : 0 < N
  error : 2 * (t + 1 / (2 * (N : ℝ))) ≤ ε

theorem exists_pointerRate {M : ℕ} {ε C : ℝ} (hM : 1 ≤ M)
    (he : 0 < ε) (he' : ε ≤ 1) (hc : 32 < C) :
    ∃ t w : ℝ, ∃ N r : ℕ, PointerRate M ε C t w N r := by
  have hs : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
  have hC : 32 < C * Real.sqrt M := by nlinarith
  obtain ⟨a, ha, ha'⟩ := dyadicCeil (4/ε) (by rw [le_div_iff₀ he]; linarith)
  obtain ⟨b, hb, hb'⟩ := dyadicCeil (C * Real.sqrt M / 4) (by linarith)
  let t : ℝ := 1 / (2 : ℝ)^a
  let N : ℕ := 2^(a+a+2+b)
  let r : ℕ := 2^(a+b)
  have hp : 0 < (2 : ℝ)^a := by positivity
  have ht : 0 < t := by unfold t; positivity
  have hn : 0 < N := by unfold N; positivity
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hl : ε/8 < t := by
    unfold t
    rw [lt_div_iff₀ hp]
    rw [← mul_div_assoc, lt_div_iff₀ he] at ha'
    linarith
  have hu : t ≤ ε/4 := by
    unfold t
    rw [div_le_iff₀ hp]
    rw [div_le_iff₀ he] at ha
    linarith
  have hid : (N : ℝ) * t^2 = 4 * (2 : ℝ)^b := by
    unfold N t
    push_cast
    simp only [pow_add]
    field_simp
    ring
  have hg : (N : ℝ) * (t/4) = r := by
    unfold N r t
    push_cast
    simp only [pow_add]
    field_simp
    ring
  have hlarge : 32 < (N : ℝ) * t^2 := by linarith
  refine ⟨t, t/4, N, r, ⟨a, a+a+2+b, rfl, rfl⟩, hl, hu, rfl, ?_, ?_, ?_, hlarge,
    hg, by unfold r; positivity, ?_, hn, ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < t^2)]
    linarith
  · rw [← mul_div_assoc, lt_div_iff₀ (by positivity : 0 < t^2)]
    linarith
  · rw [lt_div_iff₀ (by positivity : 0 < ε^2)]
    have hsq : ε^2 < 64*t^2 := by nlinarith
    linarith [mul_lt_mul_of_pos_left hsq hn']
  · have hlr : (r : ℝ) ≤ N := by linarith [mul_le_mul_of_nonneg_left (show t/4 ≤ 1 by linarith) hn'.le]
    exact_mod_cast hlr
  · have hsq : t^2 ≤ t := by nlinarith
    have hh : 1 / (2 * (N : ℝ)) ≤ t := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))]
      linarith [mul_le_mul_of_nonneg_left hsq hn'.le]
    linarith

/-- Bin labels in the same grid units as the finite pointer. -/
def pointerBin (N : ℕ) (y : ℝ) : ℤ := ⌊(N : ℝ) * y⌋

def midpointMean (N : ℕ) (j : ℤ) : ℝ := 2 * (((j : ℝ) + 1/2) / N) - 1

theorem midpointMean_error {N : ℕ} {t ε μ y : ℝ} (hn : 0 < N)
    (he : 2 * (t + 1 / (2 * (N : ℝ))) ≤ ε)
    (hy : |y - (1 + μ)/2| ≤ t) :
    |midpointMean N (pointerBin N y) - μ| ≤ ε := by
  have h : 0 < (N : ℝ) := by exact_mod_cast hn
  let j := pointerBin N y
  have h₁ : (j : ℝ) ≤ (N : ℝ)*y := Int.floor_le _
  have h₂ : (N : ℝ)*y < (j : ℝ)+1 := Int.lt_floor_add_one _
  have ha : ((j : ℝ)+1/2)/N ≤ y + 1/(2*(N : ℝ)) := by
    field_simp
    linarith
  have hb : y - 1/(2*(N : ℝ)) ≤ ((j : ℝ)+1/2)/N := by
    field_simp
    linarith
  change |2 * (((j : ℝ) + 1/2) / N) - 1 - μ| ≤ ε
  rw [abs_le] at hy ⊢
  constructor <;> linarith

/-- P is the continuous transcript law, Q the compiled bin transcript law.
The continuous success bound (COPW26) and the uniform event error are inputs.
For adaptive queries μ may depend on the rounded record. -/
theorem PointerRate.simultaneous {ι : Type*} {M N r : ℕ} {ε C t w : ℝ}
    (rate : PointerRate M ε C t w N r)
    (μ : (ι → ℤ) → ι → ℝ)
    (P : Set (ι → ℝ) → ℝ) (Q : Set (ι → ℤ) → ℝ)
    (mono : Monotone P)
    (copw : 9/10 ≤ P {y | ∀ i, |y i - (1 + μ (pointerBin N ∘ y) i)/2| ≤ t})
    (tv : ∀ A, |P {y | pointerBin N ∘ y ∈ A} - Q A| ≤ 1/30) :
    13/15 ≤ Q {z | ∀ i, |midpointMean N (z i) - μ z i| ≤ ε} ∧
    2/3 < Q {z | ∀ i, |midpointMean N (z i) - μ z i| ≤ ε} := by
  let A : Set (ι → ℤ) := {z | ∀ i, |midpointMean N (z i) - μ z i| ≤ ε}
  have hp : 9/10 ≤ P {y | pointerBin N ∘ y ∈ A} := by
    refine copw.trans (mono ?_)
    intro y hy i
    exact midpointMean_error rate.positive rate.error (hy i)
  change 13/15 ≤ Q A ∧ 2/3 < Q A
  constructor <;> linarith [(abs_le.mp (tv A)).2]

end WUP.NoisyAverages
