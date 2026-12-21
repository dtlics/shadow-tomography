import WUP.LowerBounds.FullScopeClosuresCore


/-! Appendix I, lines 9–29. Relative entropy on arbitrary measurable stopped transcripts
is taken in its variational form sup_g (1 + E_P g - E_Q exp g) over simple real functions.
The finite hidden label belongs to the transcript in both experiments. -/
noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open WUP.Foundations Finset Classical MeasureTheory
open scoped ENNReal

private lemma dual_finite {α : Type} [Fintype α] (p q : ProbDistribution α)
    (hac : AbsCont p q) (g : α → ℝ) :
    probExpect p (fun x => 1 + g x) - probExpect q (fun x => Real.exp (g x)) ≤
      klDiv p q := by
  unfold probExpect klDiv
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  split_ifs with hp
  · rw [hp, zero_mul]
    exact sub_nonpos.mpr (mul_nonneg (prob_nonneg q x) (Real.exp_pos _).le)
  have hp' := lt_of_le_of_ne (prob_nonneg p x) (Ne.symm hp)
  have hq := lt_of_le_of_ne (prob_nonneg q x) (Ne.symm (fun h => hp (hac x h)))
  have ht := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (g x - Real.log ((p x : ℝ) / (q x : ℝ)))) hp'.le
  rw [Real.exp_sub, Real.exp_log (div_pos hp' hq), div_div_eq_mul_div,
    mul_div_cancel₀ _ hp] at ht
  linarith

private lemma dual_partition {α : Type} [Fintype α] {m : ℕ}
    (p : ProbDistribution α) (f : α → Fin m) (g : Fin m → ℝ) :
    (∑ j, @probEvent _ _ p (fun x => f x = j) (Classical.decPred _) * g j) =
      probExpect p (fun x => g (f x)) := by
  simp_rw [probEvent_eq_expect, probExpect, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (f x)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

variable {d Out ι : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Out] {B : ℕ}
    [Fintype ι]

/-- Variational KL on the joint law of the hidden label and the stopped output.
Each simple test has a common finite range, with arbitrary measurable fibers per label.
Using extended nonnegative reals permits singular laws and infinite divergence. -/
def jointOutputKL (P : MeasurableAdaptiveProtocol d Out B) (ρ : MState d)
    (μ : ProbDistribution ι) (alt : ι → MState d) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (f : ι → Out → Fin m) (_ : ∀ i, Measurable (f i)) (g : Fin m → ℝ),
    ENNReal.ofReal (probExpect μ fun i =>
      (∑ j, P.eventProb (AdaptiveBatchProtocol.iidSupply ρ) (f i ⁻¹' {j}) * (1 + g j)) -
      ∑ j, P.eventProb (AdaptiveBatchProtocol.iidSupply (alt i)) (f i ⁻¹' {j}) * Real.exp (g j))

private lemma test_error {m : ℕ} (a b c : Fin m → ℝ) {η : ℝ}
    (he : ∀ j, |a j - b j| ≤ η) :
    (∑ j, a j * c j) ≤ (∑ j, b j * c j) + η * ∑ j, |c j| := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have ht := (le_abs_self ((a j - b j) * c j)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (he j) (abs_nonneg _) :
      |(a j - b j) * c j| ≤ η * |c j|)
  linarith

section Reduction
variable (P : MeasurableAdaptiveProtocol d Out B) (ρ : MState d)
    (μ : ProbDistribution ι) (alt : ι → MState d)
    (hB : 0 < B)
    (href : P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) ∧
      P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ))
    (halt : ∀ i, P.terminatesAS (AdaptiveBatchProtocol.iidSupply (alt i)) ∧
      P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (alt i)))
    (hac : ∀ (i : ι) (k : ℕ) (_hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      AbsCont (Λ.measure (ρ ⊗ᴹ^ k)) (Λ.measure (alt i ⊗ᴹ^ k)))
    {h : ℝ} (hh : 0 ≤ h)
    (h2B : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → d)),
      probExpect μ (fun i =>
        klDiv (Λ.measure (ρ ⊗ᴹ^ (2 * B))) (Λ.measure (alt i ⊗ᴹ^ (2 * B)))) ≤ h)

include hB href halt hac hh h2B

/-- Exact copy charge for every measurable output, including an atomless readout. -/
theorem jointOutputKL_le :
    P.jointOutputKL ρ μ alt ≤ ENNReal.ofReal ((h / B) * P.expectedCopies ρ) := by
  classical
  refine iSup_le fun m => iSup_le fun f => iSup_le fun hf => iSup_le fun g =>
    ENNReal.ofReal_le_ofReal ?_
  apply le_of_forall_pos_le_add
  intro ε hε
  let r := h / (B : ℝ)
  let A := ∑ j, |1 + g j|
  let D := ∑ j, |Real.exp (g j)|
  have hr : 0 ≤ r := by unfold r; positivity
  have hA : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have hD : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  have hden : 0 < r + A + D + 1 := by linarith
  let η := ε / (r + A + D + 1)
  have hη : 0 < η := div_pos hε hden
  let S : Option (Bool × ι × Fin m) → AdaptiveBatchProtocol.BatchSupply d B :=
    fun z => AdaptiveBatchProtocol.iidSupply (match z with
      | some (true, i, _) => alt i
      | _ => ρ)
  let E : Option (Bool × ι × Fin m) → Set Out := fun z => match z with
    | some (_,i,j) => f i ⁻¹' {j}
    | none => Set.univ
  have hE : ∀ z, MeasurableSet (E z) := by
    rintro (_ | ⟨b,i,j⟩)
    · exact MeasurableSet.univ
    · exact hf i (MeasurableSet.singleton j)
  have hs : ∀ z, P.terminatesAS (S z) ∧ P.hasFiniteCopies (S z) := by
    rintro (_ | ⟨b,i,j⟩)
    · exact href
    · cases b
      · exact href
      · exact halt i
  obtain ⟨Q,hQ⟩ := P.measurable_to_finite_transfer S E hE (fun z => (hs z).1)
    (fun z => (hs z).2) hη
  have hcost : Q.expectedCopies ρ ≤ P.expectedCopies ρ + η := (hQ none).2
  let L := fun σ => Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply σ)
  let K := fun i => klDiv (L ρ) (L (alt i))
  have hk : probExpect μ K ≤ r * Q.expectedCopies ρ :=
    adaptive_batch_kl_reduction hB Q ρ μ alt hac hh h2B
  refine le_trans (b := probExpect μ (fun i => K i + η * (A + D))) (probExpect_mono μ ?_) ?_
  · intro i
    let F := fun τ : Q.Transcript => f i (AdaptiveBatchProtocol.transcriptOut τ)
    let a := fun σ j => @probEvent _ _ (L σ) (fun τ => F τ = j) (Classical.decPred _)
    let b := fun σ j => P.eventProb (AdaptiveBatchProtocol.iidSupply σ) (f i ⁻¹' {j})
    have hp := test_error (b ρ) (a ρ) (fun j => 1 + g j) (η := η)
      (fun j => by rw [abs_sub_comm]; exact (hQ (some (false,i,j))).1)
    have hq := test_error (a (alt i)) (b (alt i)) (fun j => Real.exp (g j)) (η := η)
      (fun j => (hQ (some (true,i,j))).1)
    have ht := dual_finite (L ρ) (L (alt i))
      (Q.transcriptLaw_absCont _ _ (hac i)) (fun τ => g (F τ))
    have hd : (∑ j, a ρ j * (1 + g j)) - (∑ j, a (alt i) j * Real.exp (g j)) ≤ K i := by
      unfold a
      rw [dual_partition (L ρ) F (fun j => 1 + g j),
        dual_partition (L (alt i)) F (fun j => Real.exp (g j))]
      exact ht
    change (∑ j, b ρ j * (1 + g j)) - (∑ j, b (alt i) j * Real.exp (g j)) ≤ K i + η * (A + D)
    unfold A D
    linarith only [hp,hq,hd]
  · rw [probExpect_add, probExpect_const]
    have he : η * (r + A + D + 1) = ε := div_mul_cancel₀ ε hden.ne'
    change _ ≤ r * P.expectedCopies ρ + ε
    linarith only [hk, mul_le_mul_of_nonneg_left hcost hr, he, hη]

/-- Appendix I comparison with all classical outcomes and the hidden label exposed.
The premise only tests finite-outcome POVMs. The cost is the reference expectation. -/
theorem adaptive_batch_kl_reduction_measurable :
    P.withStoppedTranscript.jointOutputKL ρ μ alt ≤
      ENNReal.ofReal ((h / B) * P.expectedCopies ρ) :=
  jointOutputKL_le P.withStoppedTranscript ρ μ alt hB href halt hac hh h2B

end Reduction
end WUP.LowerBounds.MeasurableAdaptiveProtocol
