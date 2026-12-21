import WUP.Paper.I1Finite

/-! Fixed-horizon limits and measurable finite transcript laws for Lemma I.1. -/
noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open WUP.Foundations Finset Classical MeasureTheory Filter
open scoped ENNReal Topology

variable {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}

theorem tendsto_remEventProb [MeasurableSpace Out] (P : MeasurableAdaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) {E : Set Out} (hE : MeasurableSet E)
    (ht : P.terminatesAS S) :
    Tendsto (fun T : ℕ => (P.remEventProb S E T 0 (rootHist P.Ω)).toReal)
      atTop (𝓝 (P.eventProb S E)) := by
  classical
  refine Metric.tendsto_atTop.mpr fun η hη => ?_
  have htail : ∃ T : ℕ,
      (P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal ≤ η / 2 := by
    have hsup : ⨆ T : ℕ, P.pathMeasure S {ω | P.stoppingTime ω ≤ (T : ℕ∞)} = 1 := by
      have hmono : Monotone (fun T : ℕ => ({ω : Path P.Ω | P.stoppingTime ω ≤ (T : ℕ∞)} : Set (Path P.Ω))) :=
        fun _ _ hT _ h => Set.mem_ofPred.mpr (le_trans (Set.mem_ofPred.mp h) (Nat.cast_le.mpr hT))
      rw [← hmono.measure_iUnion, ← P.haltSet_eq_iUnion]
      exact ht
    have hlt : ENNReal.ofReal (1 - η / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)
    rw [← hsup, lt_iSup_iff] at hlt
    rcases hlt with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    have hcompl :
        P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))} +
          P.pathMeasure S {ω | P.stoppingTime ω ≤ (T : ℕ∞)} = 1 := by
      have := measure_add_measure_compl (P.measurableSet_halt_le T) (μ := P.pathMeasure S)
      rw [measure_univ] at this
      rwa [add_comm] at this
    have hsum :
        (P.pathMeasure S {ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))}).toReal +
          (P.pathMeasure S {ω | P.stoppingTime ω ≤ (T : ℕ∞)}).toReal = 1 := by
      have := congrArg ENNReal.toReal hcompl
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
      exact this
    have hge : 1 - η / 2 ≤ (P.pathMeasure S {ω | P.stoppingTime ω ≤ (T : ℕ∞)}).toReal := by
      by_cases h1 : 1 - η / 2 ≤ 0
      · exact h1.trans ENNReal.toReal_nonneg
      · push Not at h1
        have := ENNReal.toReal_mono (measure_ne_top _ _) hT.le
        rwa [ENNReal.toReal_ofReal h1.le] at this
    linarith
  obtain ⟨T, hT⟩ := htail
  refine ⟨T, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hsub : {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ (n : ℕ∞))} ⊆
      {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ (T : ℕ∞))} :=
    fun _ h h1 => h (h1.trans (Nat.cast_le.mpr hn))
  exact lt_of_le_of_lt ((P.remEventProb_zero_sub_le S hE ht n).trans
    ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans hT)) (by linarith)

variable {X : Type} [MeasurableSpace X] (alt : X → MState d)
    (hm : ∀ (k : ℕ), k ≤ B → ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin k → d)) (j : Fin m),
      Measurable (fun x => (Λ.measure (alt x ⊗ᴹ^ k) j : ℝ)))

include hm in
lemma measurable_finite_transcript (Q : AdaptiveBatchProtocol d Out B)
    (τ : Q.Transcript) :
    Measurable (fun x => (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (alt x)) τ : ℝ)) := by
  induction Q with
  | halt y => simp only [AdaptiveBatchProtocol.transcriptLaw]; exact measurable_const
  | step k hk m hpos Λ next ih =>
    obtain ⟨j, t⟩ := τ
    simp only [AdaptiveBatchProtocol.transcriptLaw]
    exact (hm k hk m Λ j).mul (ih j t)

include hm in
lemma measurable_finite_event (Q : AdaptiveBatchProtocol d Out B) (E : Set Out) :
    Measurable (fun x => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (alt x)))
      (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _)) := by
  unfold probEvent
  exact Finset.measurable_sum _ fun τ _ => measurable_finite_transcript alt hm Q τ

end WUP.LowerBounds.MeasurableAdaptiveProtocol
