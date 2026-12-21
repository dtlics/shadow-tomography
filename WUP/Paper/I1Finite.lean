import WUP.Paper.I1

/-! Lemma I.1 with a single extended KL premise on measurements of 2B copies. -/
noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open WUP.Foundations Finset Classical MeasureTheory
open scoped ENNReal

variable {d Out ι α : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Out]
    {B : ℕ} [Fintype ι] [Fintype α]

/-- Discrete relative entropy in nats, infinite on support failure. -/
def extendedDiscreteKL (p q : ProbDistribution α) : ℝ≥0∞ :=
  if AbsCont p q then ENNReal.ofReal (klDiv p q) else ⊤

/-- Extended expectation, with zero times infinity equal to zero. -/
def averageDiscreteKL (μ : ProbDistribution ι) (p : ProbDistribution α)
    (q : ι → ProbDistribution α) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (μ i : ℝ) * extendedDiscreteKL p (q i)

lemma support_of_averageDiscreteKL_le {μ : ProbDistribution ι} {p : ProbDistribution α}
    {q : ι → ProbDistribution α} {h : ℝ} (hb : averageDiscreteKL μ p q ≤ ENNReal.ofReal h)
    (i : ι) (hi : (μ i : ℝ) ≠ 0) : AbsCont p (q i) := by
  have ht : ENNReal.ofReal (μ i : ℝ) * extendedDiscreteKL p (q i) < ⊤ :=
    lt_of_le_of_lt ((single_le_sum (f := fun j => ENNReal.ofReal (μ j : ℝ) *
      extendedDiscreteKL p (q j)) (fun _ _ => bot_le) (mem_univ i)).trans hb)
      ENNReal.ofReal_lt_top
  by_contra hn
  have hp := ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (prob_nonneg μ i) (Ne.symm hi))
  rw [extendedDiscreteKL, ite_eq_right hn, ENNReal.mul_top hp.ne'] at ht
  exact lt_irrefl _ ht

lemma real_average_of_averageDiscreteKL_le {μ : ProbDistribution ι} {p : ProbDistribution α}
    {q : ι → ProbDistribution α} {h : ℝ} (hh : 0 ≤ h)
    (hb : averageDiscreteKL μ p q ≤ ENNReal.ofReal h) :
    probExpect μ (fun i => klDiv p (q i)) ≤ h := by
  let f := fun i => (μ i : ℝ) * klDiv p (q i)
  refine le_trans (b := ∑ i, max (f i) 0) (sum_le_sum fun i _ => le_max_left _ _) ?_
  apply (ENNReal.ofReal_le_ofReal_iff hh).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _)]
  refine le_trans (sum_le_sum ?_) hb
  intro i _
  by_cases hi : (μ i : ℝ) = 0
  · simp [f, hi]
  simp [f, extendedDiscreteKL, support_of_averageDiscreteKL_le hb i hi,
    ENNReal.ofReal_mul (prob_nonneg μ i)]

/-- A constant tuple witnesses any support failure after repeat-and-pad. -/
lemma support_of_padded_support (ρ σ : MState d)
    (hs : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → d)),
      AbsCont (Λ.measure (ρ ⊗ᴹ^ (2 * B))) (Λ.measure (σ ⊗ᴹ^ (2 * B))))
    (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)) :
    AbsCont (Λ.measure (ρ ⊗ᴹ^ k)) (Λ.measure (σ ⊗ᴹ^ k)) := by
  by_cases hk0 : k = 0
  · subst k
    rw [show ρ ⊗ᴹ^ 0 = σ ⊗ᴹ^ 0 from Subsingleton.allEq _ _]
    exact absCont_refl _
  have hk1 : 1 ≤ k := by omega
  let r := (B + k - 1) / k
  have hr : 0 < r := Nat.div_pos (by omega) hk1
  let e : Fin (m ^ r) ≃ (Fin r → Fin m) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin r → Fin m) = m ^ r)).symm
  intro y hy
  obtain ⟨z,hz⟩ := e.surjective (fun _ => y)
  have hw (τ : MState d) :
      ((padRepeatPOVM hk1 hk Λ).measure (τ ⊗ᴹ^ (2 * B)) z : ℝ) =
        (Λ.measure (τ ⊗ᴹ^ k) y : ℝ) ^ r := by
    rw [padRepeatPOVM_measure_eq hk1 hk Λ τ z]
    change (probProdPi (fun _ : Fin r => Λ.measure (τ ⊗ᴹ^ k)) (e z) : ℝ) = _
    rw [hz, probProdPi_apply]
    simp
  have ht := hs _ (padRepeatPOVM hk1 hk Λ) z
  rw [hw σ, hw ρ, hy, zero_pow hr.ne'] at ht
  exact eq_zero_of_pow_eq_zero (ht rfl)

/-- Only positive-prior alternatives need terminate. The copy budget is charged
exclusively to the reference. No support assumption is required. -/
theorem adaptive_batch_kl_reduction_finite (P : MeasurableAdaptiveProtocol d Out B)
    (ρ : MState d) (μ : ProbDistribution ι) (alt : ι → MState d)
    (hB : 0 < B)
    (href : P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) ∧
      P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ))
    (halt : ∀ i, (μ i : ℝ) ≠ 0 → P.terminatesAS (AdaptiveBatchProtocol.iidSupply (alt i)))
    {h : ℝ} (hh : 0 ≤ h)
    (h2B : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → d)),
      averageDiscreteKL μ (Λ.measure (ρ ⊗ᴹ^ (2 * B)))
        (fun i => Λ.measure (alt i ⊗ᴹ^ (2 * B))) ≤ ENNReal.ofReal h)
    {N : ℝ} (hN : P.expectedCopies ρ ≤ N) :
    P.withStoppedTranscript.jointOutputKL ρ μ alt ≤ ENNReal.ofReal (N * h / B) := by
  let a := fun i => if (μ i : ℝ) = 0 then ρ else alt i
  have he (f : ι → MState d → ℝ) :
      probExpect μ (fun i => f i (alt i)) = probExpect μ (fun i => f i (a i)) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : (μ i : ℝ) = 0 <;> simp [a, hi]
  have hj : P.withStoppedTranscript.jointOutputKL ρ μ alt =
      P.withStoppedTranscript.jointOutputKL ρ μ a := by
    unfold jointOutputKL
    refine iSup_congr fun m => iSup_congr fun f => iSup_congr fun _ => iSup_congr fun g => ?_
    apply congrArg ENNReal.ofReal
    exact he (fun i σ =>
      (∑ j, P.withStoppedTranscript.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
        (f i ⁻¹' {j}) * (1 + g j)) -
      ∑ j, P.withStoppedTranscript.eventProb (AdaptiveBatchProtocol.iidSupply σ)
        (f i ⁻¹' {j}) * Real.exp (g j))
  rw [hj]
  refine adaptive_batch_kl_reduction_reference P ρ μ a hB href ?_ ?_ hh ?_ hN
  · intro i
    by_cases hi : (μ i : ℝ) = 0
    · simpa [a, hi] using href.1
    · simpa [a, hi] using halt i hi
  · intro i
    apply support_of_padded_support ρ (a i) (B := B)
    intro m Λ
    by_cases hi : (μ i : ℝ) = 0
    · simp only [a, ite_eq_left hi]
      exact absCont_refl _
    · simp only [a, ite_eq_right hi]
      exact support_of_averageDiscreteKL_le (h2B m Λ) i hi
  · intro m Λ
    rw [← he (fun _ σ => klDiv (Λ.measure (ρ ⊗ᴹ^ (2 * B))) (Λ.measure (σ ⊗ᴹ^ (2 * B))))]
    exact real_average_of_averageDiscreteKL_le hh (h2B m Λ)

end WUP.LowerBounds.MeasurableAdaptiveProtocol
