import WUP.Paper.I1Variational
import WUP.Paper.I1Discrete
import WUP.Paper.I1Measure
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Lemma I.1 in terms of Mathlib relative entropy

The law of the reported value is the pushforward by the stopped output.
The default value on nonterminating paths is immaterial under almost sure
termination. -/
noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open WUP.Foundations Finset Classical MeasureTheory Filter
open scoped ENNReal

variable {d Out X : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    [MeasurableSpace Out] [MeasurableSpace X]

lemma measurable_stoppedOut (P : MeasurableAdaptiveProtocol d Out B) :
    Measurable P.stoppedOut := by
  intro E hE
  have he : P.stoppedOut ⁻¹' E =
      {ω | P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ E} ∪
        ({ω | P.stoppingTime ω < ⊤}ᶜ ∩ (fun _ : Path P.Ω => P.defaultOut) ⁻¹' E) := by
    ext ω
    by_cases h : P.stoppingTime ω = ⊤
    · simp [stoppedOut, h]
      rfl
    · simp [lt_top_iff_ne_top.mpr h]
  rw [he]
  exact (P.measurableSet_event hE).union
    (P.measurableSet_halt.compl.inter (measurable_const hE))

/-- Output law for i.i.d. input copies. For `P.withStoppedTranscript` this is
the law of the complete stopped transcript, including the stopping time. -/
def stoppedLaw (P : MeasurableAdaptiveProtocol d Out B) (ρ : MState d) : Measure Out :=
  (P.pathMeasure (AdaptiveBatchProtocol.iidSupply ρ)).map P.stoppedOut

instance stoppedLaw_isProbabilityMeasure (P : MeasurableAdaptiveProtocol d Out B)
    (ρ : MState d) : IsProbabilityMeasure (P.stoppedLaw ρ) :=
  ⟨by rw [stoppedLaw, Measure.map_apply P.measurable_stoppedOut MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

lemma eventProb_eq_stoppedLaw (P : MeasurableAdaptiveProtocol d Out B) (ρ : MState d)
    (ht : P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ)) {E : Set Out}
    (hE : MeasurableSet E) :
    P.eventProb (AdaptiveBatchProtocol.iidSupply ρ) E = (P.stoppedLaw ρ E).toReal := by
  let S := AdaptiveBatchProtocol.iidSupply (B := B) ρ
  have hae : ∀ᵐ ω ∂P.pathMeasure S, P.stoppingTime ω < ⊤ := by
    rw [ae_iff]
    change P.pathMeasure S {ω | P.stoppingTime ω < ⊤}ᶜ = 0
    have h : P.pathMeasure S {ω | P.stoppingTime ω < ⊤} = 1 := ht
    rw [measure_compl P.measurableSet_halt (measure_ne_top _ _), measure_univ, h, tsub_self]
  rw [stoppedLaw, Measure.map_apply P.measurable_stoppedOut hE, eventProb]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hae] with ω hω
  simp [hω]

/-- The variational quantity is Mathlib relative entropy for the actual laws,
including the case of infinite divergence. -/
theorem outputKL_eq_klDiv (P : MeasurableAdaptiveProtocol d Out B) (ρ σ : MState d)
    (hρ : P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ))
    (hσ : P.terminatesAS (AdaptiveBatchProtocol.iidSupply σ)) :
    P.outputKL ρ σ = InformationTheory.klDiv (P.stoppedLaw ρ) (P.stoppedLaw σ) := by
  rw [klDiv_eq_iSup_entropyTest, outputKL]
  refine iSup_congr fun t => congrArg ENNReal.ofReal ?_
  unfold EntropyTest.score
  exact congrArg₂ (· - ·)
    (sum_congr rfl fun j _ => congrArg (· * (1 + t.g j))
      (P.eventProb_eq_stoppedLaw ρ hρ (t.measurable_cell j)))
    (sum_congr rfl fun j _ => congrArg (· * Real.exp (t.g j))
      (P.eventProb_eq_stoppedLaw σ hσ (t.measurable_cell j)))

/-- The single-measurement integrand in Lemma I.1 is measurable, even at
parameters where the divergence is infinite. -/
lemma measurable_klDiv_discreteLaw {m : ℕ} (p : ProbDistribution (Fin m))
    (q : X → ProbDistribution (Fin m)) (hm : ∀ y, Measurable (fun i => (q i y : ℝ))) :
    Measurable (fun i => InformationTheory.klDiv (discreteLaw p) (discreteLaw (q i))) := by
  simp_rw [← extendedDiscreteKL_eq_klDiv]
  exact measurable_extendedDiscreteKL p q hm

/-- Lemma I.1 for the full stopped transcript, expressed on both sides using
Mathlib relative entropy. The expected copy bound applies only to the reference. -/
theorem adaptive_batch_kl_reduction_mathlib (P : MeasurableAdaptiveProtocol d Out B)
    (ρ : MState d) (μ : Measure X) [IsProbabilityMeasure μ] (alt : X → MState d)
    (hB : 0 < B)
    (href : P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) ∧
      P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ))
    (halt : ∀ᵐ x ∂μ, P.terminatesAS (AdaptiveBatchProtocol.iidSupply (alt x)))
    (hm : ∀ (k m : ℕ) (Λ : POVM (Fin m) (Fin k → d)) (y : Fin m),
      Measurable (fun i => (Λ.measure (alt i ⊗ᴹ^ k) y : ℝ)))
    {h : ℝ} (hh : 0 ≤ h)
    (h2B : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → d)),
      (∫⁻ i, InformationTheory.klDiv (discreteLaw (Λ.measure (ρ ⊗ᴹ^ (2 * B))))
        (discreteLaw (Λ.measure (alt i ⊗ᴹ^ (2 * B)))) ∂μ) ≤ ENNReal.ofReal h)
    {N : ℝ} (hN : P.expectedCopies ρ ≤ N) :
    AEMeasurable (fun x => InformationTheory.klDiv
      (P.withStoppedTranscript.stoppedLaw ρ) (P.withStoppedTranscript.stoppedLaw (alt x))) μ ∧
    (∫⁻ x, InformationTheory.klDiv
      (P.withStoppedTranscript.stoppedLaw ρ) (P.withStoppedTranscript.stoppedLaw (alt x)) ∂μ) ≤ ENNReal.ofReal (N * h / B) := by
  have hstep (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → d)) :
      (∫⁻ i, extendedDiscreteKL (Λ.measure (ρ ⊗ᴹ^ (2 * B)))
        (Λ.measure (alt i ⊗ᴹ^ (2 * B))) ∂μ) ≤ ENNReal.ofReal h := by
    simp_rw [extendedDiscreteKL_eq_klDiv]
    exact h2B m Λ
  obtain ⟨hmem, hbound⟩ := P.adaptive_batch_kl_reduction_measure ρ μ alt hB href halt hm hh hstep hN
  have heq : (fun x => P.withStoppedTranscript.outputKL ρ (alt x)) =ᵐ[μ]
      (fun x => InformationTheory.klDiv (P.withStoppedTranscript.stoppedLaw ρ)
        (P.withStoppedTranscript.stoppedLaw (alt x))) := by
    filter_upwards [halt] with x hx
    exact P.withStoppedTranscript.outputKL_eq_klDiv ρ (alt x) href.1 hx
  exact ⟨hmem.congr heq, (lintegral_congr_ae heq).symm.le.trans hbound⟩

end WUP.LowerBounds.MeasurableAdaptiveProtocol
