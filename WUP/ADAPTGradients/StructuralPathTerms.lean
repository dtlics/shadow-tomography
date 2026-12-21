import WUP.Foundations

/-! Interface for alternative realizations. Concrete constructors must separately
provide finite source descriptions and derive their own tariff bounds. -/
namespace WUP.ADAPTGradients.PathSource
structure TermsCore (M : ℕ) where
  word : ℕ → Fin M → Fin 3 → ℤ
  inputBits : ℕ
  cost : ℕ → ℕ
  length : ℕ
  degree : ℕ
  cost_bound : ∀ p, cost p ≤ inputBits + length * (p+1)^degree

variable {M : ℕ}

structure Represents (t : TermsCore M) (θ r : Fin M → ℝ) (h : ℝ) : Prop where
  cosine : ∀ p i, |(t.word p i 0:ℝ)/2^p - Real.cos (h*θ i)| ≤ 1/(2:ℝ)^p
  sine : ∀ p i, |(t.word p i 1:ℝ)/2^p - Real.sin (h*θ i)| ≤ 1/(2:ℝ)^p
  radius : ∀ p i, |(t.word p i 2:ℝ)/2^p - r i| ≤ 1/(2:ℝ)^p

end WUP.ADAPTGradients.PathSource
