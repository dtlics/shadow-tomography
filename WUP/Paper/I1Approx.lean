import WUP.Paper.I1Span
import WUP.LowerBounds.MeasurableProtocol

/-! Finite tree approximation of a truncated protocol, simultaneously on all iid inputs. -/

noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open WUP.Foundations Finset Filter Topology

/-- Approximation on finite sets gives a net. Since its values belong to a finite
product of finite-dimensional spaces, a sequence suffices for the same limit. -/
private lemma finite_tests_sequence {A : Type*} {X ι : Type} [Fintype ι]
    (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V]
    (F : A → ι → X → ℝ) (hV : ∀ a i, F a i ∈ V) (f : ι → X → ℝ)
    (h : ∀ (s : Finset (X × ι)) (δ : ℝ), 0 < δ →
      ∃ a, ∀ p ∈ s, |F a p.2 p.1 - f p.2 p.1| ≤ δ) :
    ∃ q : ℕ → A, ∀ x i, Tendsto (fun n => F (q n) i x) atTop (𝓝 (f i x)) := by
  classical
  let J := Finset (X × ι) × ℕ
  let l : Filter J := atTop ×ˢ atTop
  have : l.NeBot := by unfold l; infer_instance
  choose a ha using fun j : J => h j.1 (1 / ((j.2 : ℝ) + 1)) (by positivity)
  have ht (i : ι) : Tendsto (fun j => F (a j) i) l (𝓝 (f i)) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := fun j : J => 1 / ((j.2 : ℝ) + 1)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)
    have hs : ∀ᶠ j : J in l, ({(x, i)} : Finset (X × ι)) ≤ j.1 :=
      tendsto_fst.eventually (eventually_ge_atTop _)
    filter_upwards [hs] with j hj
    rw [Real.dist_eq]
    exact ha j (x, i) (hj (mem_singleton_self _))
  have hmem (i : ι) : f i ∈ V :=
    V.closed_of_finiteDimensional.mem_of_tendsto (ht i) (Eventually.of_forall fun j => hV (a j) i)
  let G : A → ι → V := fun b i => ⟨F b i, hV b i⟩
  let g : ι → V := fun i => ⟨f i, hmem i⟩
  have hg : Tendsto (fun j => G (a j)) l (𝓝 g) :=
    tendsto_pi_nhds.mpr fun i => tendsto_subtype_rng.mpr (ht i)
  have hc : g ∈ closure (Set.range G) :=
    mem_closure_of_tendsto hg (Eventually.of_forall fun j => ⟨a j, rfl⟩)
  have : FirstCountableTopology V :=
    (Module.finBasis ℝ V).equivFunL.toHomeomorph.isInducing.firstCountableTopology
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hc
  choose q hq using hu
  have he : (fun n => G (q n)) = u := funext hq
  rw [← he] at hlim
  exact ⟨q, fun x i => tendsto_pi_nhds.mp
    (tendsto_subtype_rng.mp (tendsto_pi_nhds.mp hlim i)) x⟩

variable {d Out : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Out] {B : ℕ}

/-- At each fixed horizon, one sequence of finite adaptive trees approximates
all the prescribed events under every iid input. Cost is controlled only at ρ. -/
private theorem finite_tree_tendsto_cap (P : MeasurableAdaptiveProtocol d Out B) (ρ : MState d)
    (hf : P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ))
    {ι : Type} [Fintype ι] (E : ι → Set Out) (hE : ∀ i, MeasurableSet (E i))
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ → AdaptiveBatchProtocol d Out B,
      (∀ n, (Q n).expectedCopies ρ ≤ P.expectedCopies ρ + ε) ∧
      (∀ n τ, AdaptiveBatchProtocol.transcriptCopies (P := Q n) τ ≤ T * B) ∧
      ∀ (σ : MState d) (i : ι), Tendsto (fun n => @probEvent _ _
        ((Q n).transcriptLaw (AdaptiveBatchProtocol.iidSupply σ))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _))
        atTop (𝓝 (P.remEventProb (AdaptiveBatchProtocol.iidSupply σ) (E i)
          T 0 (rootHist P.Ω)).toReal) := by
  classical
  obtain ⟨V, hdim, hspan⟩ := finite_event_span d Out B (T * B)
  let A := {Q : AdaptiveBatchProtocol d Out B //
    (∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := Q) τ ≤ T * B) ∧
      Q.expectedCopies ρ ≤ P.expectedCopies ρ + ε}
  let F := fun (a : A) (i : ι) (σ : MState d) => @probEvent _ _
    (a.val.transcriptLaw (AdaptiveBatchProtocol.iidSupply σ))
    (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _)
  let f := fun (i : ι) (σ : MState d) =>
    (P.remEventProb (AdaptiveBatchProtocol.iidSupply σ) (E i) T 0 (rootHist P.Ω)).toReal
  suffices ∃ q : ℕ → A, ∀ σ i, Tendsto (fun n => F (q n) i σ) atTop (𝓝 (f i σ)) by
    obtain ⟨q, hq⟩ := this
    exact ⟨fun n => (q n).val, fun n => (q n).property.2, fun n => (q n).property.1, hq⟩
  refine finite_tests_sequence (A := A) V F (fun (a : A) i => hspan a.val a.property.1 (E i)) f ?_
  intro s δ hδ
  let S : Option ↥s → AdaptiveBatchProtocol.BatchSupply d B := fun j =>
    AdaptiveBatchProtocol.iidSupply (Option.elim j ρ (fun p => p.val.1))
  let D : Option ↥s → Set Out := fun j => Option.elim j ∅ (fun p => E p.val.2)
  have hD : ∀ j, MeasurableSet (D j)
    | none => MeasurableSet.empty
    | some p => hE p.val.2
  let η := min δ ε / ((T : ℝ) + 1)
  have hη : 0 < η := by unfold η; positivity
  have hT : (T : ℝ) * η ≤ min δ ε := by
    unfold η
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [lt_min hδ hε]
  obtain ⟨N, _, Q, idx, _, hcap, hQ⟩ := P.finite_catalog_approx S D hD hη T 0
  let r := rootHist P.Ω
  have hc : (Q (idx r)).expectedCopies ρ ≤ P.expectedCopies ρ + ε :=
    (hQ r none).2.trans (add_le_add (P.remExpectedCopies_zero_le _ hf T)
      (hT.trans (min_le_right _ _)))
  refine ⟨⟨Q (idx r), hcap _, hc⟩, fun p hp => ?_⟩
  exact (hQ r (some ⟨p, hp⟩)).1.trans (hT.trans (min_le_left _ _))

/-- At each fixed horizon, one sequence of finite adaptive trees approximates
all the prescribed events under every iid input. Cost is controlled only at ρ. -/
theorem finite_tree_tendsto (P : MeasurableAdaptiveProtocol d Out B) (ρ : MState d)
    (hf : P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ))
    {ι : Type} [Fintype ι] (E : ι → Set Out) (hE : ∀ i, MeasurableSet (E i))
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ → AdaptiveBatchProtocol d Out B,
      (∀ n, (Q n).expectedCopies ρ ≤ P.expectedCopies ρ + ε) ∧
      ∀ (σ : MState d) (i : ι), Tendsto (fun n => @probEvent _ _
        ((Q n).transcriptLaw (AdaptiveBatchProtocol.iidSupply σ))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _))
        atTop (𝓝 (P.remEventProb (AdaptiveBatchProtocol.iidSupply σ) (E i)
          T 0 (rootHist P.Ω)).toReal) := by
  obtain ⟨Q, hcost, _, ht⟩ := P.finite_tree_tendsto_cap ρ hf E hE T hε
  exact ⟨Q, hcost, ht⟩

/-- Even when the event varies, all truncated probabilities lie in one space. -/
lemma rem_event_span (P : MeasurableAdaptiveProtocol d Out B) (ρ : MState d)
    (hf : P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ)) (T : ℕ) :
    ∃ V : Submodule ℝ (MState d → ℝ), FiniteDimensional ℝ V ∧
      ∀ E : Set Out, MeasurableSet E → (fun σ =>
        (P.remEventProb (AdaptiveBatchProtocol.iidSupply σ) E T 0 (rootHist P.Ω)).toReal) ∈ V := by
  obtain ⟨V, hdim, hspan⟩ := finite_event_span d Out B (T * B)
  refine ⟨V, hdim, fun E hE => ?_⟩
  obtain ⟨Q, _, hcap, ht⟩ := P.finite_tree_tendsto_cap ρ hf
    (fun _ : Unit => E) (fun _ => hE) T zero_lt_one
  let F := fun n (σ : MState d) => @probEvent _ _
    ((Q n).transcriptLaw (AdaptiveBatchProtocol.iidSupply σ))
    (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _)
  exact V.closed_of_finiteDimensional.mem_of_tendsto (f := F)
    (tendsto_pi_nhds.mpr fun σ => ht σ ()) (Eventually.of_forall fun n => hspan (Q n) (hcap n) E)

end WUP.LowerBounds.MeasurableAdaptiveProtocol
