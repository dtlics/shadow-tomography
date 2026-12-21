import WUP.LowerBounds.MeasurableTranscriptKL

noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open WUP.Foundations MeasureTheory
open scoped ENNReal
variable {d Out : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Out] {B : ℕ}

private lemma truncation_event (P : MeasurableAdaptiveProtocol d Out B) (T : ℕ)
    (F : Out → Out) (hF : Measurable F)
    (hc : ∀ t h, F (P.haltOut t h) = if t ≤ T then P.haltOut t h else P.defaultOut)
    (E : Set Out) (hE : MeasurableSet E) (S : AdaptiveBatchProtocol.BatchSupply d B)
    (ht : P.terminatesAS S) :
    P.eventProb S (F ⁻¹' E) = (P.remEventProb S E T 0 (rootHist P.Ω)).toReal := by
  classical
  have hae : ∀ᵐ ω ∂P.pathMeasure S, P.stoppingTime ω < ⊤ := by
    rw [ae_iff]
    change P.pathMeasure S {ω | P.stoppingTime ω < ⊤}ᶜ = 0
    unfold terminatesAS at ht
    rw [measure_compl P.measurableSet_halt (measure_ne_top _ _), measure_univ, ht, tsub_self]
  unfold eventProb
  congr 1
  rw [P.remEventProb_eq_lintegral_partialTraj S hE T T 0 (Nat.zero_add T) (rootHist P.Ω),
      ← P.lintegral_pathMeasure_frestrictLe S T (P.measurable_histEventInd hE T T 0 (Nat.zero_add T)),
      ← lintegral_indicator_one (P.measurableSet_event (hF hE))]
  apply lintegral_congr_ae
  filter_upwards [hae] with ω hw
  rw [P.histEventInd_of_unhalted E T T 0 (Nat.zero_add T) ω (fun _ hs => absurd hs (Nat.not_lt_zero _))]
  obtain ⟨t, htω⟩ := ENat.ne_top_iff_exists.mp hw.ne
  have heq : P.stoppingTime ω = (t : ℕ∞) := htω.symm
  have hout := P.stoppedOut_of_haltsAt ((P.stoppingTime_eq_coe_iff t ω).mp heq)
  by_cases hle : t ≤ T <;> simp [Set.indicator, hout,
    hc, heq, hle]


/-- A common measurable truncation realizes the finite horizon event law
simultaneously for all almost surely terminating supplies. -/
theorem stopped_truncation (P : MeasurableAdaptiveProtocol d Out B) (T : ℕ) :
    letI := measurableSpaceStoppedTranscript P.Ω P.instMeas
    ∃ F : StoppedTranscript P.Ω → StoppedTranscript P.Ω, Measurable F ∧
      ∀ (E : Set (StoppedTranscript P.Ω)), MeasurableSet E →
      ∀ (S : AdaptiveBatchProtocol.BatchSupply d B), P.withStoppedTranscript.terminatesAS S →
      P.withStoppedTranscript.eventProb S (F ⁻¹' E) =
        (P.withStoppedTranscript.remEventProb S E T 0 (rootHist P.withStoppedTranscript.Ω)).toReal := by
  let := measurableSpaceStoppedTranscript P.Ω P.instMeas
  let F := fun a : StoppedTranscript P.Ω => if a.1 ≤ T then a else P.withStoppedTranscript.defaultOut
  have hm : Measurable F :=
    Measurable.ite (measurable_sigmaFst_stoppedTranscript P {t | t ≤ T}) measurable_id measurable_const
  exact ⟨F, hm, truncation_event P.withStoppedTranscript T F hm (fun _ _ => rfl)⟩

end WUP.LowerBounds.MeasurableAdaptiveProtocol
