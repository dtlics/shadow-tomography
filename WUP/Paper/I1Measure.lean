import WUP.Paper.I1Tree
import WUP.Paper.I1Stop
import WUP.Paper.I1Cap
import WUP.Paper.I1Approx
import WUP.Paper.I1Dense
import WUP.Paper.I1Sup

/-! # Arbitrary priors in Lemma I.1

Take the pointwise variational relative entropy first, then integrate.
The finite horizon is essential to the separability argument. -/
noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open WUP.Foundations Finset Classical MeasureTheory Filter
open scoped ENNReal Topology

variable {d Out X : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    [MeasurableSpace Out] [MeasurableSpace X]

/-- Finite-range simple functions for the variational formula. -/
structure EntropyTest (Out : Type) [MeasurableSpace Out] where
  m : ℕ
  f : Out → Fin m
  hf : Measurable f
  g : Fin m → ℝ

def EntropyTest.cell (t : EntropyTest Out) (j : Fin t.m) := t.f ⁻¹' {j}

lemma EntropyTest.measurable_cell (t : EntropyTest Out) (j : Fin t.m) :
    MeasurableSet (t.cell j) := t.hf (MeasurableSet.singleton j)

def EntropyTest.score (t : EntropyTest Out) (A : Set Out → MState d → ℝ)
    (ρ σ : MState d) : ℝ :=
  (∑ j, A (t.cell j) ρ * (1 + t.g j)) - ∑ j, A (t.cell j) σ * Real.exp (t.g j)

def outputKL (P : MeasurableAdaptiveProtocol d Out B) (ρ σ : MState d) : ℝ≥0∞ :=
  ⨆ t : EntropyTest Out, ENNReal.ofReal (t.score
    (fun E τ => P.eventProb (AdaptiveBatchProtocol.iidSupply τ) E) ρ σ)

private def freq (Q : AdaptiveBatchProtocol d Out B) (E : Set Out) (σ : MState d) :=
  @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply σ))
    (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _)

private def trunc (P : MeasurableAdaptiveProtocol d Out B) (T : ℕ) (E : Set Out)
    (σ : MState d) :=
  (P.remEventProb (AdaptiveBatchProtocol.iidSupply σ) E T 0 (rootHist P.Ω)).toReal

private lemma score_limit (t : EntropyTest Out) (A : ℕ → Set Out → MState d → ℝ)
    (a : Set Out → MState d → ℝ) (ρ σ : MState d)
    (hρ : ∀ j, Tendsto (fun n => A n (t.cell j) ρ) atTop (𝓝 (a (t.cell j) ρ)))
    (hσ : ∀ j, Tendsto (fun n => A n (t.cell j) σ) atTop (𝓝 (a (t.cell j) σ))) :
    Tendsto (fun n => ENNReal.ofReal (t.score (A n) ρ σ)) atTop
      (𝓝 (ENNReal.ofReal (t.score a ρ σ))) := by
  apply ENNReal.tendsto_ofReal
  unfold EntropyTest.score
  exact (tendsto_finsetSum _ (fun j _ => (hρ j).mul_const _)).sub
    (tendsto_finsetSum _ (fun j _ => (hσ j).mul_const _))

private lemma score_meas (t : EntropyTest Out) (A : Set Out → MState d → ℝ)
    (ρ : MState d) (alt : X → MState d)
    (ha : ∀ j, Measurable (fun x => A (t.cell j) (alt x))) :
    Measurable (fun x => ENNReal.ofReal (t.score A ρ (alt x))) := by
  unfold EntropyTest.score
  exact (measurable_const.sub (Finset.measurable_sum _ fun j _ =>
    (ha j).mul_const _)).ennreal_ofReal

private lemma score_span (A : Set Out → MState d → ℝ) (ρ : MState d)
    (ha : ∃ V : Submodule ℝ (MState d → ℝ), FiniteDimensional ℝ V ∧
      ∀ E, MeasurableSet E → A E ∈ V) :
    ∃ W : Submodule ℝ (MState d → ℝ), FiniteDimensional ℝ W ∧
      ∀ t : EntropyTest Out, t.score A ρ ∈ W := by
  obtain ⟨V, hv, he⟩ := ha
  let u : MState d → ℝ := fun _ => 1
  let W := V ⊔ Submodule.span ℝ {u}
  refine ⟨W, inferInstance, fun t => ?_⟩
  let c := ∑ j, A (t.cell j) ρ * (1 + t.g j)
  have eq : t.score A ρ = c • u - ∑ j, Real.exp (t.g j) • A (t.cell j) := by
    funext σ
    simp [EntropyTest.score, c, u, Finset.sum_apply, mul_comm]
  rw [eq]
  refine W.sub_mem (W.smul_mem _ ?_) (W.sum_mem fun j _ => W.smul_mem _ ?_)
  · exact (show Submodule.span ℝ {u} ≤ W from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton u))
  · exact (show V ≤ W from le_sup_left) (he _ (t.measurable_cell j))

private lemma fatou_tests {J : Type} (μ : Measure X) (A : ℕ → J → X → ℝ≥0∞)
    (a : J → X → ℝ≥0∞)
    (hm : ∀ n, Measurable (fun x => ⨆ j, A n j x))
    (ht : ∀ᵐ x ∂μ, ∀ j, Tendsto (fun n => A n j x) atTop (𝓝 (a j x)))
    {C : ℝ≥0∞} (hb : ∀ n, (∫⁻ x, ⨆ j, A n j x ∂μ) ≤ C) :
    (∫⁻ x, ⨆ j, a j x ∂μ) ≤ C := by
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (u := atTop) hm).trans
    (liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall hb))))
  filter_upwards [ht] with x hx
  refine iSup_le fun j => ?_
  rw [← (hx j).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => le_iSup (fun k => A n k x) j)

private lemma prior_dual_finite {α : Type} [Fintype α] (p q : ProbDistribution α)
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

private lemma prior_dual_partition {α : Type} [Fintype α] {m : ℕ}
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


private lemma finite_score_le (Q : AdaptiveBatchProtocol d Out B) (ρ σ : MState d)
    (t : EntropyTest Out) :
    ENNReal.ofReal (t.score (freq Q) ρ σ) ≤
      extendedDiscreteKL (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply σ)) := by
  unfold extendedDiscreteKL
  split_ifs with h
  · apply ENNReal.ofReal_le_ofReal
    unfold EntropyTest.score freq EntropyTest.cell
    let F := fun τ : Q.Transcript => t.f (AdaptiveBatchProtocol.transcriptOut τ)
    have hd := prior_dual_finite _ _ h (fun τ => t.g (F τ))
    rw [← prior_dual_partition _ F (fun j => 1 + t.g j),
      ← prior_dual_partition _ F (fun j => Real.exp (t.g j))] at hd
    exact hd
  · exact le_top

section General
variable (P : MeasurableAdaptiveProtocol d Out B) (ρ : MState d) (μ : Measure X)
    (alt : X → MState d)
    (hf : P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ))
    (hm : ∀ (k m : ℕ) (Λ : POVM (Fin m) (Fin k → d)) (y : Fin m),
      Measurable (fun i => (Λ.measure (alt i ⊗ᴹ^ k) y : ℝ)))
    {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ Q : AdaptiveBatchProtocol d Out B,
      (∫⁻ i, extendedDiscreteKL (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (alt i))) ∂μ) ≤
          ENNReal.ofReal (r * Q.expectedCopies ρ))

include hf hm hr hb in
private lemma trunc_bound (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun i => ⨆ t : EntropyTest Out,
      ENNReal.ofReal (t.score (trunc P T) ρ (alt i))) ∧
    (∫⁻ i, ⨆ t : EntropyTest Out, ENNReal.ofReal (t.score (trunc P T) ρ (alt i)) ∂μ) ≤
      ENNReal.ofReal (r * (P.expectedCopies ρ + ε)) := by
  have hmq (Q : AdaptiveBatchProtocol d Out B) (t : EntropyTest Out) :
      Measurable (fun x => ENNReal.ofReal (t.score (freq Q) ρ (alt x))) :=
    score_meas t _ ρ alt fun _ => measurable_finite_event alt (fun k _ => hm k) Q _
  apply lintegral_iSup_bound μ (fun t : EntropyTest Out => fun i =>
    ENNReal.ofReal (t.score (trunc P T) ρ (alt i)))
  · intro t
    obtain ⟨Q, _, ht⟩ := P.finite_tree_tendsto ρ hf t.cell t.measurable_cell T hε
    refine measurable_of_tendsto_metrizable (fun n => hmq (Q n) t)
      (tendsto_pi_nhds.mpr fun x => ?_)
    exact score_limit t (fun n => freq (Q n)) (trunc P T) ρ (alt x) (ht ρ) (ht (alt x))
  · obtain ⟨V, hv, hs⟩ := score_span (trunc P T) ρ (P.rem_event_span ρ hf T)
    obtain ⟨s, hc, he⟩ := countable_subfamily_sup V _ hs
    exact ⟨s, hc, fun x => he (alt x)⟩
  intro s
  let E : (Σ t : s, Fin t.val.m) → Set Out := fun z => z.1.val.cell z.2
  obtain ⟨Q, hc, ht⟩ := P.finite_tree_tendsto ρ hf E
    (fun z => z.1.val.measurable_cell z.2) T hε
  refine fatou_tests μ (fun n (t : s) x => ENNReal.ofReal (t.val.score (freq (Q n)) ρ (alt x)))
    (fun t x => ENNReal.ofReal (t.val.score (trunc P T) ρ (alt x)))
    (fun n => Measurable.iSup fun t => hmq (Q n) t.val) ?_ ?_
  · exact Eventually.of_forall fun x t => score_limit t.val (fun n => freq (Q n)) (trunc P T)
      ρ (alt x) (fun j => ht ρ ⟨t, j⟩) (fun j => ht (alt x) ⟨t, j⟩)
  · intro n
    refine le_trans (lintegral_mono fun x => iSup_le fun t => finite_score_le (Q n) ρ (alt x) t.val)
      ((hb (Q n)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hc n) hr)))

include hf hm hr hb in
private lemma integral_bound
    (ht : P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ))
    (ha : ∀ᵐ x ∂μ, P.terminatesAS (AdaptiveBatchProtocol.iidSupply (alt x))) :
    (∫⁻ x, P.outputKL ρ (alt x) ∂μ) ≤ ENNReal.ofReal (r * P.expectedCopies ρ) := by
  have he (ε : ℝ) (hε : 0 < ε) :
      (∫⁻ x, P.outputKL ρ (alt x) ∂μ) ≤ ENNReal.ofReal (r * (P.expectedCopies ρ + ε)) := by
    have h := fun T => trunc_bound P ρ μ alt hf hm hr hb T hε
    let A := fun (E : Set Out) (σ : MState d) => P.eventProb (AdaptiveBatchProtocol.iidSupply σ) E
    refine fatou_tests μ (fun n (t : EntropyTest Out) x =>
      ENNReal.ofReal (t.score (trunc P n) ρ (alt x)))
      (fun t x => ENNReal.ofReal (t.score A ρ (alt x))) (fun n => (h n).1) ?_ (fun n => (h n).2)
    filter_upwards [ha] with x hx
    intro t
    exact score_limit t (trunc P) A ρ (alt x)
      (fun j => P.tendsto_remEventProb _ (t.measurable_cell j) ht)
      (fun j => P.tendsto_remEventProb _ (t.measurable_cell j) hx)
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (r * (P.expectedCopies ρ + ε))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (r * P.expectedCopies ρ))) := by
    have ht0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := P.expectedCopies ρ) |>.add ht0).const_mul r)
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => he ε hε)


include hf hm hr hb in
private lemma ae_measurable_kl
    (ht : P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ))
    (ha : ∀ᵐ x ∂μ, P.terminatesAS (AdaptiveBatchProtocol.iidSupply (alt x)))
    (hp : ∀ T : ℕ, ∃ F : Out → Out, Measurable F ∧
      ∀ E : Set Out, MeasurableSet E →
        ∀ S : AdaptiveBatchProtocol.BatchSupply d B, P.terminatesAS S →
          P.eventProb S (F ⁻¹' E) = (P.remEventProb S E T 0 (rootHist P.Ω)).toReal) :
    AEMeasurable (fun x => P.outputKL ρ (alt x)) μ := by
  let L := fun (T : ℕ) (σ : MState d) =>
    ⨆ t : EntropyTest Out, ENNReal.ofReal (t.score (trunc P T) ρ σ)
  let A := fun (E : Set Out) (σ : MState d) => P.eventProb (AdaptiveBatchProtocol.iidSupply σ) E
  refine ⟨fun x => ⨆ T, L T (alt x),
    Measurable.iSup fun T => (trunc_bound P ρ μ alt hf hm hr hb T zero_lt_one).1, ?_⟩
  filter_upwards [ha] with x hx
  apply le_antisymm
  · refine iSup_le fun t => le_of_tendsto (score_limit t (trunc P) A ρ (alt x)
      (fun j => P.tendsto_remEventProb _ (t.measurable_cell j) ht)
      (fun j => P.tendsto_remEventProb _ (t.measurable_cell j) hx)) ?_
    exact Eventually.of_forall fun n => le_trans
      (le_iSup (fun u : EntropyTest Out => ENNReal.ofReal (u.score (trunc P n) ρ (alt x))) t)
      (le_iSup (fun T => L T (alt x)) n)
  · refine iSup_le fun T => iSup_le fun t => ?_
    obtain ⟨F, hF, he⟩ := hp T
    let u : EntropyTest Out := ⟨t.m, t.f ∘ F, t.hf.comp hF, t.g⟩
    have hu (σ : MState d) (hs : P.terminatesAS (AdaptiveBatchProtocol.iidSupply σ))
        (j : Fin t.m) : A (u.cell j) σ = trunc P T (t.cell j) σ :=
      he (t.cell j) (t.measurable_cell j) _ hs
    refine le_trans (le_of_eq ?_) (le_iSup
      (fun v : EntropyTest Out => ENNReal.ofReal (v.score A ρ (alt x))) u)
    apply congrArg ENNReal.ofReal
    unfold EntropyTest.score
    apply congrArg₂ (· - ·)
    · exact sum_congr rfl fun j _ => congrArg (· * (1 + t.g j)) (hu ρ ht j).symm
    · exact sum_congr rfl fun j _ => congrArg (· * Real.exp (t.g j)) (hu (alt x) hx j).symm

end General

/-- Lemma I.1 for an arbitrary probability space of alternatives. Measurability
is required only for finite POVM probabilities. Almost sure termination is
required under the reference and under almost every alternative. The only
copy budget is under the reference. -/
theorem adaptive_batch_kl_reduction_measure (P : MeasurableAdaptiveProtocol d Out B)
    (ρ : MState d) (μ : Measure X) [IsProbabilityMeasure μ] (alt : X → MState d)
    (hB : 0 < B)
    (href : P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) ∧
      P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ))
    (halt : ∀ᵐ x ∂μ, P.terminatesAS (AdaptiveBatchProtocol.iidSupply (alt x)))
    (hm : ∀ (k m : ℕ) (Λ : POVM (Fin m) (Fin k → d)) (y : Fin m),
      Measurable (fun i => (Λ.measure (alt i ⊗ᴹ^ k) y : ℝ)))
    {h : ℝ} (hh : 0 ≤ h)
    (h2B : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → d)),
      (∫⁻ i, extendedDiscreteKL (Λ.measure (ρ ⊗ᴹ^ (2 * B)))
        (Λ.measure (alt i ⊗ᴹ^ (2 * B))) ∂μ) ≤ ENNReal.ofReal h)
    {N : ℝ} (hN : P.expectedCopies ρ ≤ N) :
    AEMeasurable (fun x => P.withStoppedTranscript.outputKL ρ (alt x)) μ ∧
    (∫⁻ x, P.withStoppedTranscript.outputKL ρ (alt x) ∂μ) ≤ ENNReal.ofReal (N * h / B) := by
  let _ := measurableSpaceStoppedTranscript P.Ω P.instMeas
  have hr : 0 ≤ h / (B : ℝ) := by positivity
  have hb := fun Q : AdaptiveBatchProtocol d (StoppedTranscript P.Ω) B =>
    tree_average_kl Q ρ μ alt hB hm hh h2B
  refine ⟨ae_measurable_kl P.withStoppedTranscript ρ μ alt href.2 hm hr hb href.1 halt
      (stopped_truncation P),
    (integral_bound P.withStoppedTranscript ρ μ alt href.2 hm hr hb href.1 halt).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  change h / (B : ℝ) * P.expectedCopies ρ ≤ N * h / (B : ℝ)
  rw [mul_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN hh) (Nat.cast_nonneg B)

end WUP.LowerBounds.MeasurableAdaptiveProtocol
