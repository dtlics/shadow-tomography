import WUP.LowerBounds.MeasurableTranscriptKL

/-! # Lemma I.1. From one batch to an adaptive transcript

Only the reference needs finite expected cost. Almost sure termination
suffices for event approximation under each alternative. -/

noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open WUP.Foundations Finset Classical MeasureTheory
open scoped ENNReal

section Transfer
variable {d Out : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Out] {B : ℕ}

/-- Approximate events for all inputs. Control cost on those inputs where it is finite. -/
theorem measurable_to_finite_transfer_if_finite (P : MeasurableAdaptiveProtocol d Out B)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : ι → AdaptiveBatchProtocol.BatchSupply d B)
    (E : ι → Set Out) (hE : ∀ i, MeasurableSet (E i))
    (hterm : ∀ i, P.terminatesAS (S i))
    {η : ℝ} (hη : 0 < η) :
    ∃ P_fin : AdaptiveBatchProtocol d Out B,
      ∀ i : ι,
        |@probEvent _ _ (P_fin.transcriptLaw (S i))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) -
          P.eventProb (S i) (E i)| ≤ η ∧
        (P.hasFiniteCopies (S i) →
          P_fin.expectedCopiesSupply (S i) ≤ P.expectedCopiesSupply (S i) + η) := by
  classical
  -- Choose a common horizon `T` so `Pr_{S i}[τ > T] ≤ η / 2` for every `i : ι`.
  have hT_each : ∀ i : ι, ∃ T : ℕ,
      (P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal ≤ η / 2 := by
    intro i
    have hsup : ⨆ T : ℕ, P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)} = 1 := by
      have hmono : Monotone (fun T : ℕ => ({ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞)} : Set (Path P.Ω))) :=
        fun _ _ hT _ h => Set.mem_ofPred.mpr (le_trans (Set.mem_ofPred.mp h) (Nat.cast_le.mpr hT))
      rw [← hmono.measure_iUnion, ← P.haltSet_eq_iUnion]
      exact hterm i
    have hlt : ENNReal.ofReal (1 - η / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)
    rw [← hsup, lt_iSup_iff] at hlt
    rcases hlt with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    have hcompl :
        P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))} +
          P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)} = 1 := by
      have := measure_add_measure_compl (P.measurableSet_halt_le T) (μ := P.pathMeasure (S i))
      rw [measure_univ] at this
      rwa [add_comm] at this
    have hsum :
        (P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal +
          (P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)}).toReal = 1 := by
      have := congrArg ENNReal.toReal hcompl
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
      exact this
    have hge : 1 - η / 2 ≤ (P.pathMeasure (S i) {ω | P.stoppingTime ω ≤ (T : ℕ∞)}).toReal := by
      by_cases h1 : 1 - η / 2 ≤ 0
      · exact h1.trans ENNReal.toReal_nonneg
      · push Not at h1
        have := ENNReal.toReal_mono (measure_ne_top _ _) hT.le
        rwa [ENNReal.toReal_ofReal h1.le] at this
    linarith
  choose T_i hT_i using hT_each
  let T : ℕ := Finset.univ.sup T_i
  have hT_all : ∀ i : ι,
      (P.pathMeasure (S i) {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal ≤ η / 2 := by
    intro i
    have hle : T_i i ≤ T := Finset.le_sup (f := T_i) (Finset.mem_univ i)
    have hsub : {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))} ⊆
        {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ (T_i i : ℕ∞))} :=
      fun ω h h1 => h (h1.trans (Nat.cast_le.mpr hle))
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans (hT_i i)
  -- Apply backward-induction catalog approximation with `δ_step = η / (2 * (T + 1))`.
  let δ_step : ℝ := η / (2 * ((T : ℝ) + 1))
  have hδ : 0 < δ_step := by positivity
  rcases P.finite_catalog_approx S E hE hδ T 0 with ⟨N, hN, Q, idx, _, _, hQ⟩
  refine ⟨Q (idx (rootHist P.Ω)), fun i => ?_⟩
  rcases hQ (rootHist P.Ω) i with ⟨hp, hc⟩
  have hTδ : (T : ℝ) * δ_step ≤ η / 2 := by
    dsimp only [δ_step]
    have hpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have htail := P.remEventProb_zero_sub_le (S i) (hE i) (hterm i) T
  constructor
  · have htri := abs_sub_le
      (@probEvent _ _ ((Q (idx (rootHist P.Ω))).transcriptLaw (S i))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _))
      (P.remEventProb (S i) (E i) T 0 (rootHist P.Ω)).toReal
      (P.eventProb (S i) (E i))
    linarith [htri, hp, htail, hT_all i, hTδ]
  · intro hfin
    have hcop := P.remExpectedCopies_zero_le (S i) hfin T
    linarith [hc, hcop, hTδ]

end Transfer

private lemma reference_dual_finite {α : Type} [Fintype α] (p q : ProbDistribution α)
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

private lemma reference_dual_partition {α : Type} [Fintype α] {m : ℕ}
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

private lemma reference_test_error {m : ℕ} (a b c : Fin m → ℝ) {η : ℝ}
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
    (halt : ∀ i, P.terminatesAS (AdaptiveBatchProtocol.iidSupply (alt i)))
    (hac : ∀ (i : ι) (k : ℕ) (_hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)),
      AbsCont (Λ.measure (ρ ⊗ᴹ^ k)) (Λ.measure (alt i ⊗ᴹ^ k)))
    {h : ℝ} (hh : 0 ≤ h)
    (h2B : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → d)),
      probExpect μ (fun i =>
        klDiv (Λ.measure (ρ ⊗ᴹ^ (2 * B))) (Λ.measure (alt i ⊗ᴹ^ (2 * B)))) ≤ h)

include hB href halt hac hh h2B

/-- Exact copy charge for every measurable output, including an atomless readout. -/
theorem jointOutputKL_le_reference :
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
  have hs : ∀ z, P.terminatesAS (S z) := by
    rintro (_ | ⟨b,i,j⟩)
    · exact href.1
    · cases b
      · exact href.1
      · exact halt i
  obtain ⟨Q,hQ⟩ := P.measurable_to_finite_transfer_if_finite S E hE hs hη
  have hcost : Q.expectedCopies ρ ≤ P.expectedCopies ρ + η := (hQ none).2 href.2
  let L := fun σ => Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply σ)
  let K := fun i => klDiv (L ρ) (L (alt i))
  have hk : probExpect μ K ≤ r * Q.expectedCopies ρ :=
    adaptive_batch_kl_reduction hB Q ρ μ alt hac hh h2B
  refine le_trans (b := probExpect μ (fun i => K i + η * (A + D))) (probExpect_mono μ ?_) ?_
  · intro i
    let F := fun τ : Q.Transcript => f i (AdaptiveBatchProtocol.transcriptOut τ)
    let a := fun σ j => @probEvent _ _ (L σ) (fun τ => F τ = j) (Classical.decPred _)
    let b := fun σ j => P.eventProb (AdaptiveBatchProtocol.iidSupply σ) (f i ⁻¹' {j})
    have hp := reference_test_error (b ρ) (a ρ) (fun j => 1 + g j) (η := η)
      (fun j => by rw [abs_sub_comm]; exact (hQ (some (false,i,j))).1)
    have hq := reference_test_error (a (alt i)) (b (alt i)) (fun j => Real.exp (g j)) (η := η)
      (fun j => (hQ (some (true,i,j))).1)
    have ht := reference_dual_finite (L ρ) (L (alt i))
      (Q.transcriptLaw_absCont _ _ (hac i)) (fun τ => g (F τ))
    have hd : (∑ j, a ρ j * (1 + g j)) - (∑ j, a (alt i) j * Real.exp (g j)) ≤ K i := by
      unfold a
      rw [reference_dual_partition (L ρ) F (fun j => 1 + g j),
        reference_dual_partition (L (alt i)) F (fun j => Real.exp (g j))]
      exact ht
    change (∑ j, b ρ j * (1 + g j)) - (∑ j, b (alt i) j * Real.exp (g j)) ≤ K i + η * (A + D)
    unfold A D
    linarith only [hp,hq,hd]
  · rw [probExpect_add, probExpect_const]
    have he : η * (r + A + D + 1) = ε := div_mul_cancel₀ ε hden.ne'
    change _ ≤ r * P.expectedCopies ρ + ε
    linarith only [hk, mul_le_mul_of_nonneg_left hcost hr, he, hη]

/-- Lemma I.1 with the full stopped transcript and a reference-only sample budget. -/
theorem adaptive_batch_kl_reduction_reference {N : ℝ} (hN : P.expectedCopies ρ ≤ N) :
    P.withStoppedTranscript.jointOutputKL ρ μ alt ≤ ENNReal.ofReal (N * h / B) := by
  refine le_trans (jointOutputKL_le_reference P.withStoppedTranscript ρ μ alt hB href halt hac hh h2B) ?_
  apply ENNReal.ofReal_le_ofReal
  change (h / (B : ℝ)) * P.expectedCopies ρ ≤ N * h / (B : ℝ)
  rw [mul_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN hh) (Nat.cast_nonneg B)

end Reduction
end WUP.LowerBounds.MeasurableAdaptiveProtocol
