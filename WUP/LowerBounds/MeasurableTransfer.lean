/-
Copyright (c) 2026 WUP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import WUP.LowerBounds.MeasurableProtocol
import WUP.LowerBounds.Core
import WUP.LowerBounds.PauliSigns
import WUP.LowerBounds.GeneralWeyl
import WUP.ADAPTGradients.Interior
import WUP.FermionicPool.LowerMoments
import WUP.FermionicPool.LowerBatches
import WUP.FermionicPool.Upper

/-!
# Measurable Transfer of All 10 Lower Bounds & Private-Randomized Nonadaptive Schedules (Item 12)

This module lifts ALL 10 lower bounds of the paper from finite-alphabet, finite-horizon
`AdaptiveBatchProtocol` to general `MeasurableAdaptiveProtocol` (arbitrary measurable / continuous
per-round outcome spaces, generalized POVMs, Ionescu–Tulcea trajectory measures, measurable
almost-surely terminating stopping times with finite expected copies, and private randomized
mixtures `MixAdaptiveProtocol`) AND lifts the nonadaptive-pair lower bounds to arbitrary
**private-randomized nonadaptive schedules** (`MixNonadaptiveSchedule`) over arbitrary seed
probability spaces `(Ξ, ℱ_Ξ, ν)`.

## Structure
- **Section 1:** Embedding finite `AdaptiveBatchProtocol` into `MeasurableAdaptiveProtocol`,
  `MixAdaptiveProtocol` integral bridge, measurable-event helpers, and 3-run finite-family lift
  templates (`lift_finite_vector_lb`, `lift_finite_unique_lb`).
- **Section 2:** Private-randomized nonadaptive schedule engine (`binaryKLTangent`, σ-algebra
  finite-partition approximation `isApproxMeasSet_of_measurableSet` on `MeasurableSpace.pi`,
  nonadaptive prefix product formula, `anticomm_mix_nonadaptive_pairs_lb`) plus Regression Test 2
  (`mixNonadaptive_seed_regression`: every individual seed has worst-case success `0`, while the
  uniform mixture achieves `2/3` on every state).
- **Section 3:** Lifted Pauli-Sign & Commuting Lower Bounds (#1, #2, #3, #10).
- **Section 4:** Lifted Symmetric Transfer, Fixed-Accuracy Weyl, Prop. I.4, & Cor. J.1 (#4, #5, #6, #7).
- **Section 5:** Lifted Fermionic Pool & Qubit Pool Lower Bounds (#8, #9).
-/

open scoped Matrix ComplexOrder BigOperators Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory WUP.Foundations WUP.ADAPTGradients WUP.FermionicPool

noncomputable section

namespace WUP.LowerBounds

/-! ## Section 1: Finite-Protocol Embedding, `MixAdaptiveProtocol` Bridge, & Lift Templates -/

section TransferHelpers

variable {d Out : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Out] {B : ℕ}

/-- Depth (maximum number of measurement rounds) of a finite `AdaptiveBatchProtocol`. -/
def finiteProtocolDepth : AdaptiveBatchProtocol d Out B → ℕ
  | .halt _ => 0
  | .step _ _ _ _ _ next => 1 + Finset.univ.sup (fun y => finiteProtocolDepth (next y))

/-- Follow a finite sequence of integer outcome indices through a finite `AdaptiveBatchProtocol`. -/
def finiteSubtreeAt (defaultOut : Out) :
    AdaptiveBatchProtocol d Out B → List ℕ → AdaptiveBatchProtocol d Out B
  | .halt y, _ => .halt y
  | .step k hk m hm Λ next, [] => .step k hk m hm Λ next
  | .step _ _ m _ _ next, a :: rest =>
      if ha : a < m then finiteSubtreeAt defaultOut (next ⟨a, ha⟩) rest else .halt defaultOut

/-- Extract the list of round outcomes `[h 1, ..., h t]` from a `Hist (fun _ => ℕ) t`. -/
def natHistToList : (t : ℕ) → Hist (fun _ => ℕ) t → List ℕ
  | 0, _ => []
  | t + 1, h =>
      natHistToList t (restrictHist (Nat.le_succ t) h) ++
        [h ⟨t + 1, Finset.mem_Iic.mpr (le_refl _)⟩]

lemma natHistToList_extendHist (t : ℕ) (h : Hist (fun _ => ℕ) t) (a : ℕ) :
    natHistToList (t + 1) (extendHist t h a) = natHistToList t h ++ [a] := by
  simp only [natHistToList]
  congr 1
  · rw [restrictHist_extendHist (le_refl t) h a, restrictHist_self]
  · congr 1
    unfold extendHist
    simp only [IicProdIoc_def]
    have hnot : ¬ (t + 1 ≤ t) := by omega
    simp only [hnot, ↓reduceDIte]
    rfl

omit [MeasurableSpace Out] in
lemma finiteSubtreeAt_append (defaultOut : Out) :
    ∀ (P : AdaptiveBatchProtocol d Out B) (l₁ l₂ : List ℕ),
      finiteSubtreeAt defaultOut P (l₁ ++ l₂) =
        finiteSubtreeAt defaultOut (finiteSubtreeAt defaultOut P l₁) l₂
  | .halt y, [], _ => rfl
  | .halt y, _ :: _, _ => rfl
  | .step _ _ _ _ _ _, [], _ => rfl
  | .step _ _ m _ _ next, a :: rest, l₂ => by
      simp only [List.cons_append, finiteSubtreeAt]
      split_ifs with ha
      · exact finiteSubtreeAt_append defaultOut (next ⟨a, ha⟩) rest l₂
      · simp [finiteSubtreeAt]

/-- Embed ANY finite `POVM X α` (`[Fintype X]`) into `MeasurablePOVM X α` (discrete σ-algebra). -/
def MeasurablePOVM.ofFintype {X α : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (Λ : POVM X α) : MeasurablePOVM X α where
  effect := fun A =>
    letI := Classical.decPred (· ∈ A)
    ∑ y : X, if y ∈ A then Λ.mats y else 0
  effect_nonneg := fun A _ => by
    classical
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact Λ.nonneg y
    · exact le_refl 0
  effect_empty := by classical simp
  effect_univ := by classical simpa using Λ.normalized
  effect_iUnion := fun σ s _ hdisj => by
    classical
    have hpt : ∀ A : Set X,
        σ.exp_val (∑ y : X, if y ∈ A then Λ.mats y else 0) =
          ∑ y : X, if y ∈ A then (Λ.measure σ y : ℝ) else 0 := by
      intro A
      rw [MState.exp_val, inner_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · exact real_inner_comm _ _
      · simp
    simp_rw [hpt]
    have hswap : ∀ (f : X → ℕ → ℝ), (∀ y, Summable (f y)) →
        ∑' n, ∑ y : X, f y n = ∑ y : X, ∑' n, f y n := by
      intro f hf
      have hgen : ∀ (S : Finset X), ∑' n, ∑ y ∈ S, f y n = ∑ y ∈ S, ∑' n, f y n := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
            simp_rw [Finset.sum_insert ha]
            rw [Summable.tsum_add (hf a) (summable_sum fun y _ => hf y), ih]
      exact hgen Finset.univ
    have hsumm : ∀ y : X, Summable (fun n : ℕ => if y ∈ s n then (Λ.measure σ y : ℝ) else 0) := by
      intro y
      by_cases hex : ∃ n, y ∈ s n
      · rcases hex with ⟨n₀, hn₀⟩
        refine summable_of_ne_finset_zero (s := {n₀}) fun n hn => ?_
        have hne : n ≠ n₀ := by simpa using hn
        have hnot : y ∉ s n := fun hmem => Set.disjoint_left.mp (hdisj hne) hmem hn₀
        simp [hnot]
      · push Not at hex
        have : (fun n : ℕ => if y ∈ s n then (Λ.measure σ y : ℝ) else 0) = fun _ => 0 := by
          funext n; simp [hex n]
        rw [this]; exact summable_zero
    have htsum_eq : ∑' n, ∑ y : X, (if y ∈ s n then (Λ.measure σ y : ℝ) else 0) =
        ∑ y : X, if y ∈ ⋃ n, s n then (Λ.measure σ y : ℝ) else 0 := by
      rw [hswap _ hsumm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hex : ∃ n, y ∈ s n
      · rcases hex with ⟨n₀, hn₀⟩
        have hmem : y ∈ ⋃ n, s n := Set.mem_iUnion.mpr ⟨n₀, hn₀⟩
        rw [tsum_eq_single n₀]
        · simp [hn₀, hmem]
        · intro n hne
          have hnot : y ∉ s n := fun hmem' => Set.disjoint_left.mp (hdisj hne) hmem' hn₀
          simp [hnot]
      · push Not at hex
        have hnot : y ∉ ⋃ n, s n := by simpa [Set.mem_iUnion] using hex
        simp [hex, hnot]
    rw [← htsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun n => Finset.sum_nonneg fun y _ => by split_ifs; exact prob_nonneg _ _; exact le_rfl)
      (summable_sum fun y _ => hsumm y)

/-- Embed a finite `POVM (Fin m) α` into `MeasurablePOVM ℕ α` via `Fin.val : Fin m → ℕ`. -/
def MeasurablePOVM.ofPOVMNat {m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (Λ : POVM (Fin m) α) : MeasurablePOVM ℕ α where
  effect := fun A =>
    letI := Classical.decPred (· ∈ A)
    ∑ y : Fin m, if (y.val : ℕ) ∈ A then Λ.mats y else 0
  effect_nonneg := fun A _ => by
    classical
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact Λ.nonneg y
    · exact le_refl 0
  effect_empty := by classical simp
  effect_univ := by classical simpa using Λ.normalized
  effect_iUnion := fun σ s _ hdisj => by
    classical
    have hpt : ∀ A : Set ℕ,
        σ.exp_val (∑ y : Fin m, if (y.val : ℕ) ∈ A then Λ.mats y else 0) =
          ∑ y : Fin m, if (y.val : ℕ) ∈ A then (Λ.measure σ y : ℝ) else 0 := by
      intro A
      rw [MState.exp_val, inner_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · exact real_inner_comm _ _
      · simp
    simp_rw [hpt]
    have hswap : ∀ (f : Fin m → ℕ → ℝ), (∀ y, Summable (f y)) →
        ∑' n, ∑ y : Fin m, f y n = ∑ y : Fin m, ∑' n, f y n := by
      intro f hf
      have hgen : ∀ (S : Finset (Fin m)),
          ∑' n, ∑ y ∈ S, f y n = ∑ y ∈ S, ∑' n, f y n := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
            simp_rw [Finset.sum_insert ha]
            rw [Summable.tsum_add (hf a) (summable_sum fun y _ => hf y), ih]
      exact hgen Finset.univ
    have hsumm : ∀ y : Fin m, Summable (fun n : ℕ => if (y.val : ℕ) ∈ s n then (Λ.measure σ y : ℝ) else 0) := by
      intro y
      by_cases hex : ∃ n, (y.val : ℕ) ∈ s n
      · rcases hex with ⟨n₀, hn₀⟩
        refine summable_of_ne_finset_zero (s := {n₀}) fun n hn => ?_
        have hne : n ≠ n₀ := by simpa using hn
        have hnot : (y.val : ℕ) ∉ s n := fun hmem =>
          Set.disjoint_left.mp (hdisj hne) hmem hn₀
        simp [hnot]
      · push Not at hex
        have : (fun n : ℕ => if (y.val : ℕ) ∈ s n then (Λ.measure σ y : ℝ) else 0) = fun _ => 0 := by
          funext n; simp [hex n]
        rw [this]; exact summable_zero
    have htsum_eq : ∑' n, ∑ y : Fin m, (if (y.val : ℕ) ∈ s n then (Λ.measure σ y : ℝ) else 0) =
        ∑ y : Fin m, if (y.val : ℕ) ∈ ⋃ n, s n then (Λ.measure σ y : ℝ) else 0 := by
      rw [hswap _ hsumm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hex : ∃ n, (y.val : ℕ) ∈ s n
      · rcases hex with ⟨n₀, hn₀⟩
        have hmem : (y.val : ℕ) ∈ ⋃ n, s n := Set.mem_iUnion.mpr ⟨n₀, hn₀⟩
        rw [tsum_eq_single n₀]
        · simp [hn₀, hmem]
        · intro n hne
          have hnot : (y.val : ℕ) ∉ s n := fun hmem' =>
            Set.disjoint_left.mp (hdisj hne) hmem' hn₀
          simp [hnot]
      · push Not at hex
        have hnot : (y.val : ℕ) ∉ ⋃ n, s n := by simpa [Set.mem_iUnion] using hex
        simp [hex, hnot]
    rw [← htsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun n => Finset.sum_nonneg fun y _ => by split_ifs; exact prob_nonneg _ _; exact le_rfl)
      (summable_sum fun y _ => hsumm y)

lemma MeasurablePOVM.ofPOVMNat_bornMeasure_singleton {m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (Λ : POVM (Fin m) α) (σ : MState α) (a : ℕ) :
    (MeasurablePOVM.ofPOVMNat Λ).bornMeasure σ {a} =
      if ha : a < m then ENNReal.ofReal (Λ.measure σ ⟨a, ha⟩ : ℝ) else 0 := by
  rw [MeasurablePOVM.bornMeasure_apply _ σ (MeasurableSet.singleton a)]
  unfold MeasurablePOVM.ofPOVMNat
  dsimp only
  by_cases ha : a < m
  · simp only [ha, ↓reduceDIte]
    have hsum : (∑ y : Fin m, @ite _ (y.val ∈ ({a} : Set ℕ)) (Classical.decPred (· ∈ ({a} : Set ℕ)) y.val)
        (Λ.mats y) 0) = Λ.mats ⟨a, ha⟩ := by
      rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro y _ hy
        have hne : y.val ≠ a := fun h => hy (Fin.ext h)
        simp [hne]
      · simp
    rw [hsum, MState.exp_val, real_inner_comm]; rfl
  · simp only [ha, ↓reduceDIte]
    have hsum : (∑ y : Fin m, @ite _ (y.val ∈ ({a} : Set ℕ)) (Classical.decPred (· ∈ ({a} : Set ℕ)) y.val)
        (Λ.mats y) 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : y.val ≠ a := fun h => ha (h ▸ y.isLt)
      simp [hne]
    rw [hsum, MState.exp_val, inner_zero_right, ENNReal.ofReal_zero]

private lemma instDiscreteStepSpace (α : Type) [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (s : ℕ) : DiscreteMeasurableSpace (StepSpace (fun _ => α) s) := by
  cases s with
  | zero => infer_instance
  | succ _ => infer_instance

private lemma instDiscreteHist (α : Type) [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (t : ℕ) : DiscreteMeasurableSpace (Hist (fun _ => α) t) := by
  have hstep : ∀ i : Finset.Iic t, Countable (StepSpace (fun _ => α) i.1) := fun ⟨s, _⟩ => by
    cases s with
    | zero => infer_instance
    | succ _ => infer_instance
  have hcnt : Countable (Hist (fun _ => α) t) := inferInstance
  have hsing : ∀ i : Finset.Iic t, MeasurableSingletonClass (StepSpace (fun _ => α) i.1) := fun ⟨s, _⟩ => by
    have := instDiscreteStepSpace α s
    infer_instance
  have hsing_hist : MeasurableSingletonClass (Hist (fun _ => α) t) := inferInstance
  exact ⟨fun s => s.to_countable.measurableSet⟩

lemma MeasurablePOVM.ofPOVMNat_lintegral {m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (Λ : POVM (Fin m) α) (σ : MState α) (f : ℕ → ENNReal) :
    ∫⁻ a, f a ∂((MeasurablePOVM.ofPOVMNat Λ).bornMeasure σ) =
      ∑ y : Fin m, ENNReal.ofReal (Λ.measure σ y : ℝ) * f y.val := by
  rw [lintegral_countable']
  have hterm : ∀ a : ℕ,
      f a * (MeasurablePOVM.ofPOVMNat Λ).bornMeasure σ {a} =
        if ha : a < m then ENNReal.ofReal (Λ.measure σ ⟨a, ha⟩ : ℝ) * f a else 0 := by
    intro a
    rw [MeasurablePOVM.ofPOVMNat_bornMeasure_singleton]
    split_ifs <;> simp [mul_comm]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range m) fun a ha => by
    have hnot : ¬ (a < m) := by simpa [Finset.mem_range] using ha
    simp [hnot]]
  rw [← Fin.sum_univ_eq_sum_range (fun a => if ha : a < m then ENNReal.ofReal (Λ.measure σ ⟨a, ha⟩ : ℝ) * f a else 0) m]
  refine Finset.sum_congr rfl fun y _ => by simp [y.isLt]

private def finiteSubtreeBatchSize (P : AdaptiveBatchProtocol d Out B) : ℕ :=
  match P with
  | .halt _ => 0
  | .step k _ _ _ _ _ => k

omit [MeasurableSpace Out] in
private lemma finiteSubtreeBatchSize_le (P : AdaptiveBatchProtocol d Out B) :
    finiteSubtreeBatchSize P ≤ B := by
  cases P with
  | halt _ => exact Nat.zero_le B
  | step _ hk _ _ _ _ => exact hk

private def finiteSubtreePOVM (P : AdaptiveBatchProtocol d Out B) :
    MeasurablePOVM ℕ (Fin (finiteSubtreeBatchSize P) → d) :=
  match P with
  | .halt _ => MeasurablePOVM.ofProbMeasure (Measure.dirac 0)
  | .step _ _ _ _ Λ _ => MeasurablePOVM.ofPOVMNat Λ

/-- Embed ANY finite `AdaptiveBatchProtocol d Out B` into `MeasurableAdaptiveProtocol d Out B`
    (with discrete outcome space `Ω t = ℕ`), preserving `eventProb`, `expectedCopies`, and
    deterministic termination by round `finiteProtocolDepth P`. -/
def finiteToMeasurable (defaultOut : Out) (P : AdaptiveBatchProtocol d Out B) :
    MeasurableAdaptiveProtocol d Out B where
  Ω := fun _ => ℕ
  instMeas := fun _ => inferInstance
  defaultOut := defaultOut
  shouldHalt := fun t h =>
    match finiteSubtreeAt defaultOut P (natHistToList t h) with
    | .halt _ => true
    | .step _ _ _ _ _ _ => false
  measurable_shouldHalt := fun t => by
    have := instDiscreteHist ℕ t; exact Measurable.of_discrete
  haltOut := fun t h =>
    match finiteSubtreeAt defaultOut P (natHistToList t h) with
    | .halt y => y
    | .step _ _ _ _ _ _ => defaultOut
  measurable_haltOut := fun t => by
    have := instDiscreteHist ℕ t; exact Measurable.of_discrete
  batchSize := fun t h => finiteSubtreeBatchSize (finiteSubtreeAt defaultOut P (natHistToList t h))
  batchSize_le := fun t h => finiteSubtreeBatchSize_le (finiteSubtreeAt defaultOut P (natHistToList t h))
  measurable_batchSize := fun t => by
    have := instDiscreteHist ℕ t; exact Measurable.of_discrete
  povm := fun t h => finiteSubtreePOVM (finiteSubtreeAt defaultOut P (natHistToList t h))
  measurable_povm := fun t _ _ _ _ _ => by
    have := instDiscreteHist ℕ t; exact Measurable.of_discrete

private lemma finiteToMeasurable_stepKernel_eq (defaultOut : Out)
    (P : AdaptiveBatchProtocol d Out B) (S : AdaptiveBatchProtocol.BatchSupply d B)
    (t : ℕ) (h : Hist (fun _ => ℕ) t) {k : ℕ} {hk : k ≤ B} {m : ℕ} {hm : 0 < m}
    {Λ : POVM (Fin m) (Fin k → d)} {next : Fin m → AdaptiveBatchProtocol d Out B}
    (hsub : finiteSubtreeAt defaultOut P (natHistToList t h) = .step k hk m hm Λ next) :
    (finiteToMeasurable defaultOut P).stepKernel S t h =
      (MeasurablePOVM.ofPOVMNat Λ).bornMeasure (S k hk) := by
  ext A hA
  change (finiteSubtreePOVM (finiteSubtreeAt defaultOut P (natHistToList t h))).bornMeasure
    (S (finiteSubtreeBatchSize (finiteSubtreeAt defaultOut P (natHistToList t h)))
      (finiteSubtreeBatchSize_le (finiteSubtreeAt defaultOut P (natHistToList t h)))) A = _
  rw [hsub]
  rfl

private lemma finiteToMeasurable_rem_eq (defaultOut : Out)
    (P : AdaptiveBatchProtocol d Out B) (S : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Set Out) :
    ∀ (rem t : ℕ) (h : Hist (fun _ => ℕ) t),
      let sub := finiteSubtreeAt defaultOut P (natHistToList t h)
      finiteProtocolDepth sub ≤ rem →
      (finiteToMeasurable defaultOut P).remEventProb S E rem t h =
        ENNReal.ofReal (@probEvent _ _ (sub.transcriptLaw S)
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _)) ∧
      (finiteToMeasurable defaultOut P).remExpectedCopies S rem t h =
        ENNReal.ofReal (sub.expectedCopiesSupply S) := by
  classical
  intro rem
  induction rem with
  | zero =>
      intro t h sub hdep
      cases hsub : sub with
      | halt y =>
          have hsh : (finiteToMeasurable defaultOut P).shouldHalt t h = true := by
            simp [finiteToMeasurable, hsub, sub]
          have ho : (finiteToMeasurable defaultOut P).haltOut t h = y := by
            simp [finiteToMeasurable, hsub, sub]
          have hp : @probEvent _ _ ((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S)
              (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _) =
              if y ∈ E then 1 else 0 := by
            rw [probEvent_eq_expect, probExpect]
            change ∑ u : PUnit,
              (((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S) u : ℝ) *
                (if y ∈ E then (1 : ℝ) else 0) = _
            rw [Fintype.sum_unique]
            have hnorm := ((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S).normalized
            have h1 : (((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S)
                (PUnit.unit : AdaptiveBatchProtocol.Transcript (AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B)) : ℝ) = 1 := by
              change ∑ u : PUnit, (((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S) u : ℝ) = 1 at hnorm
              rw [Fintype.sum_unique] at hnorm; exact hnorm
            change (((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S)
                (PUnit.unit : AdaptiveBatchProtocol.Transcript (AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B)) : ℝ) * _ = _
            rw [h1, one_mul]
          have hc : (AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).expectedCopiesSupply S = 0 := by
            unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
            refine Finset.sum_eq_zero fun τ _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
          constructor
          · simp only [MeasurableAdaptiveProtocol.remEventProb, hsh, ho, ↓reduceIte, hp]
            by_cases hy : y ∈ E <;> simp [hy]
          · simp only [MeasurableAdaptiveProtocol.remExpectedCopies, hc, ENNReal.ofReal_zero]
      | step k hk m hm Λ next =>
          exfalso
          simp [hsub, finiteProtocolDepth] at hdep
  | succ r ih =>
      intro t h sub hdep
      cases hsub : sub with
      | halt y =>
          have hsh : (finiteToMeasurable defaultOut P).shouldHalt t h = true := by
            simp [finiteToMeasurable, hsub, sub]
          have ho : (finiteToMeasurable defaultOut P).haltOut t h = y := by
            simp [finiteToMeasurable, hsub, sub]
          have hp : @probEvent _ _ ((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S)
              (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _) =
              if y ∈ E then 1 else 0 := by
            rw [probEvent_eq_expect, probExpect]
            change ∑ u : PUnit,
              (((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S) u : ℝ) *
                (if y ∈ E then (1 : ℝ) else 0) = _
            rw [Fintype.sum_unique]
            have hnorm := ((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S).normalized
            have h1 : (((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S)
                (PUnit.unit : AdaptiveBatchProtocol.Transcript (AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B)) : ℝ) = 1 := by
              change ∑ u : PUnit, (((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S) u : ℝ) = 1 at hnorm
              rw [Fintype.sum_unique] at hnorm; exact hnorm
            change (((AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).transcriptLaw S)
                (PUnit.unit : AdaptiveBatchProtocol.Transcript (AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B)) : ℝ) * _ = _
            rw [h1, one_mul]
          have hc : (AdaptiveBatchProtocol.halt y : AdaptiveBatchProtocol d Out B).expectedCopiesSupply S = 0 := by
            unfold AdaptiveBatchProtocol.expectedCopiesSupply probExpect
            refine Finset.sum_eq_zero fun τ _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
          constructor
          · simp only [MeasurableAdaptiveProtocol.remEventProb, hsh, ho, ↓reduceIte, hp]
            by_cases hy : y ∈ E <;> simp [hy]
          · simp only [MeasurableAdaptiveProtocol.remExpectedCopies, hsh, ↓reduceIte, hc, ENNReal.ofReal_zero]
      | step k hk m hm Λ next =>
          have hsh : (finiteToMeasurable defaultOut P).shouldHalt t h = false := by
            simp [finiteToMeasurable, hsub, sub]
          have hdep_next : ∀ y : Fin m, finiteProtocolDepth (next y) ≤ r := by
            intro y
            have hle : finiteProtocolDepth (next y) ≤ Finset.univ.sup (fun z => finiteProtocolDepth (next z)) :=
              Finset.le_sup (f := fun z => finiteProtocolDepth (next z)) (Finset.mem_univ y)
            rw [hsub] at hdep
            simp only [finiteProtocolDepth] at hdep
            omega
          have hnext_sub : ∀ y : Fin m,
              finiteSubtreeAt defaultOut P (natHistToList (t + 1) (extendHist t h y.val)) = next y := by
            intro y
            rw [natHistToList_extendHist, finiteSubtreeAt_append]
            change finiteSubtreeAt defaultOut sub [y.val] = next y
            rw [hsub]
            simp only [finiteSubtreeAt, y.isLt, ↓reduceDIte]
            cases next y <;> rfl
          have hker : (finiteToMeasurable defaultOut P).stepKernel S t h =
              (MeasurablePOVM.ofPOVMNat Λ).bornMeasure (S k hk) :=
            finiteToMeasurable_stepKernel_eq defaultOut P S t h hsub
          constructor
          · simp only [MeasurableAdaptiveProtocol.remEventProb, hsh, Bool.false_eq_true, ↓reduceIte]
            rw [hker]
            change ∫⁻ a : ℕ, (finiteToMeasurable defaultOut P).remEventProb S E r (t + 1)
                (extendHist (Ω := fun _ => ℕ) t h a) ∂((MeasurablePOVM.ofPOVMNat Λ).bornMeasure (S k hk)) = _
            rw [MeasurablePOVM.ofPOVMNat_lintegral]
            have hstep_ev :
                @probEvent _ _ ((AdaptiveBatchProtocol.step k hk m hm Λ next : AdaptiveBatchProtocol d Out B).transcriptLaw S)
                  (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _) =
                ∑ y : Fin m, (Λ.measure (S k hk) y : ℝ) *
                  @probEvent _ _ ((next y).transcriptLaw S)
                    (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _) := by
              rw [probEvent_eq_expect, probExpect, AdaptiveBatchProtocol.sum_transcript_step]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
              refine Finset.sum_congr rfl fun τ' _ => by
                change ((Λ.measure (S k hk) y : ℝ) * ((next y).transcriptLaw S τ' : ℝ)) *
                  (if AdaptiveBatchProtocol.transcriptOut τ' ∈ E then (1 : ℝ) else 0) = _
                ring
            rw [hstep_ev, ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (prob_nonneg _ _) (probEvent_nonneg _ _))]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hih := (ih (t + 1) (extendHist t h y.val) (by rw [hnext_sub y]; exact hdep_next y)).1
            rw [hnext_sub y] at hih
            rw [hih, ENNReal.ofReal_mul (prob_nonneg _ _)]
          · simp only [MeasurableAdaptiveProtocol.remExpectedCopies, hsh, Bool.false_eq_true, ↓reduceIte]
            rw [hker]
            have hbatch : (finiteToMeasurable defaultOut P).batchSize t h = k := by
              change finiteSubtreeBatchSize sub = k; rw [hsub]; rfl
            rw [hbatch]
            change (k : ENNReal) + ∫⁻ a : ℕ, (finiteToMeasurable defaultOut P).remExpectedCopies S r (t + 1)
                (extendHist (Ω := fun _ => ℕ) t h a) ∂((MeasurablePOVM.ofPOVMNat Λ).bornMeasure (S k hk)) = _
            rw [MeasurablePOVM.ofPOVMNat_lintegral]
            have hnn_exp : 0 ≤ probExpect (Λ.measure (S k hk)) (fun y => (next y).expectedCopiesSupply S) :=
              probExpect_nonneg _ fun y => probExpect_nonneg _ fun _ => Nat.cast_nonneg _
            rw [AdaptiveBatchProtocol.expectedCopiesSupply_step,
              ENNReal.ofReal_add (Nat.cast_nonneg k) hnn_exp,
              ENNReal.ofReal_natCast]
            congr 1
            unfold probExpect
            dsimp only
            have hterm_nn : ∀ y : Fin m, 0 ≤ (Λ.measure (S k hk) y : ℝ) * (next y).expectedCopiesSupply S :=
              fun y => mul_nonneg (prob_nonneg _ _) (probExpect_nonneg _ fun _ => Nat.cast_nonneg _)
            rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => hterm_nn y)]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hih := (ih (t + 1) (extendHist t h y.val) (by rw [hnext_sub y]; exact hdep_next y)).2
            rw [hnext_sub y] at hih
            change ENNReal.ofReal ((Λ.measure (S k hk) y : ℝ)) *
                (finiteToMeasurable defaultOut P).remExpectedCopies S r (t + 1) (extendHist (Ω := fun _ => ℕ) t h y.val) = _
            rw [hih, ENNReal.ofReal_mul (prob_nonneg _ _)]

/-- `finiteToMeasurable` terminates deterministically by `finiteProtocolDepth P`, preserves
    `eventProb` on EVERY measurable set `E`, and preserves `expectedCopiesSupply` identically! -/
theorem finiteToMeasurable_props (defaultOut : Out) (P : AdaptiveBatchProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) :
    (finiteToMeasurable defaultOut P).terminatesAS S ∧
    (finiteToMeasurable defaultOut P).hasFiniteCopies S ∧
    (finiteToMeasurable defaultOut P).expectedCopiesSupply S = P.expectedCopiesSupply S ∧
    ∀ {E : Set Out}, MeasurableSet E →
      (finiteToMeasurable defaultOut P).eventProb S E =
        @probEvent _ _ (P.transcriptLaw S)
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _) := by
  let Q := finiteToMeasurable defaultOut P
  let T := finiteProtocolDepth P
  have hsub_halt : ∀ (P' : AdaptiveBatchProtocol d Out B) (l : List ℕ),
      finiteProtocolDepth P' ≤ l.length →
      ∃ y, finiteSubtreeAt defaultOut P' l = .halt y := by
    intro P'
    induction P' with
    | halt y => intro l _; exact ⟨y, by cases l <;> rfl⟩
    | step k hk m hm Λ next ih =>
        intro l hl
        cases l with
        | nil => simp [finiteProtocolDepth] at hl
        | cons a rest =>
            simp only [finiteSubtreeAt]
            split_ifs with ha
            · refine ih ⟨a, ha⟩ rest ?_
              have hle : finiteProtocolDepth (next ⟨a, ha⟩) ≤ Finset.univ.sup (fun z => finiteProtocolDepth (next z)) :=
                Finset.le_sup (f := fun z => finiteProtocolDepth (next z)) (Finset.mem_univ _)
              simp only [finiteProtocolDepth, List.length_cons] at hl
              omega
            · exact ⟨defaultOut, rfl⟩
  have hlen : ∀ (t : ℕ) (h : Hist (fun _ => ℕ) t), (natHistToList t h).length = t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih => intro h; simp [natHistToList, ih]
  have hstop_all : ∀ ω : Path Q.Ω, Q.stoppingTime ω ≤ (T : ℕ∞) := by
    intro ω
    have hshT : Q.shouldHalt T (Preorder.frestrictLe T ω) = true := by
      rcases hsub_halt P (natHistToList T (Preorder.frestrictLe T ω)) (by rw [hlen]) with ⟨y, hy⟩
      simp [Q, finiteToMeasurable, hy]
    exact iInf₂_le T hshT
  have hroot : finiteSubtreeAt defaultOut P (natHistToList 0 (rootHist _)) = P := by
    cases P <;> rfl
  have hterm : Q.terminatesAS S := by
    unfold MeasurableAdaptiveProtocol.terminatesAS
    have huniv : {ω : Path Q.Ω | Q.stoppingTime ω < ⊤} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_le_of_lt (hstop_all ω) (ENat.natCast_lt_top T)
    rw [huniv, measure_univ]
  have hcopies_eq : Q.expectedCopiesENN S = ENNReal.ofReal (P.expectedCopiesSupply S) := by
    have hrem := (finiteToMeasurable_rem_eq defaultOut P S Set.univ T 0 (rootHist _)
      (by rw [hroot])).2
    rw [hroot] at hrem
    have hcb : ∀ ω : Path Q.Ω, Q.totalCopies ω = (Q.copiesBefore T ω : ENNReal) := by
      intro ω
      rw [Q.totalCopies_eq_iSup_copiesBefore]
      apply le_antisymm
      · refine iSup_le fun T' => ?_
        by_cases hle : T' ≤ T
        · exact Nat.cast_le.mpr (Finset.sum_le_sum_of_subset (Finset.range_mono hle))
        · have hsub : Finset.range T ⊆ Finset.range T' := Finset.range_mono (by omega)
          have hzero : ∀ s ∈ Finset.range T', s ∉ Finset.range T → Q.stepCopies s ω = 0 := by
            intro s _ hs
            have hge : T ≤ s := by simpa [Finset.mem_range] using hs
            have hshT : Q.shouldHalt T (Preorder.frestrictLe T ω) = true := by
              rcases hsub_halt P (natHistToList T (Preorder.frestrictLe T ω)) (by rw [hlen]) with ⟨y, hy⟩
              simp [Q, finiteToMeasurable, hy]
            unfold MeasurableAdaptiveProtocol.stepCopies
            have hnot : ¬ (∀ u ∈ Finset.range (s + 1), Q.shouldHalt u (Preorder.frestrictLe u ω) = false) := by
              intro hall
              have := hall T (Finset.mem_range.mpr (by omega))
              rw [hshT] at this; exact Bool.false_ne_true this.symm
            simp only [hnot, ↓reduceIte]
          have hsum_eq : Q.copiesBefore T' ω = Q.copiesBefore T ω :=
            (Finset.sum_subset hsub hzero).symm
          rw [hsum_eq]
      · exact le_iSup (fun T' : ℕ => (Q.copiesBefore T' ω : ENNReal)) T
    unfold MeasurableAdaptiveProtocol.expectedCopiesENN
    simp_rw [hcb]
    have h0 := Q.remExpectedCopies_eq_lintegral_partialTraj S T T 0 (Nat.zero_add T) (rootHist Q.Ω)
    have h1 := Q.lintegral_pathMeasure_frestrictLe S T (Q.measurable_histCopies T T 0 (Nat.zero_add T))
    change Q.remExpectedCopies S T 0 (rootHist Q.Ω) = ENNReal.ofReal (P.expectedCopiesSupply S) at hrem
    rw [← hrem, h0, ← h1]
    refine lintegral_congr fun ω => ?_
    have hc := Q.histCopies_of_unhalted T T 0 (Nat.zero_add T) ω (fun _ hs => absurd hs (Nat.not_lt_zero _))
    unfold MeasurableAdaptiveProtocol.copiesBefore
    rw [← Nat.Ico_zero_eq_range]
    exact hc.symm
  refine ⟨hterm, ?_, ?_, ?_⟩
  · unfold MeasurableAdaptiveProtocol.hasFiniteCopies; rw [hcopies_eq]; exact ENNReal.ofReal_ne_top
  · unfold MeasurableAdaptiveProtocol.expectedCopiesSupply
    rw [hcopies_eq]
    unfold AdaptiveBatchProtocol.expectedCopiesSupply
    rw [ENNReal.toReal_ofReal (probExpect_nonneg _ fun _ => Nat.cast_nonneg _)]
  · intro E hE
    have hrem := (finiteToMeasurable_rem_eq defaultOut P S E T 0 (rootHist _) (by rw [hroot])).1
    rw [hroot] at hrem
    change Q.remEventProb S E T 0 (rootHist Q.Ω) =
      ENNReal.ofReal (@probEvent _ _ (P.transcriptLaw S)
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _)) at hrem
    have hdiff := Q.remEventProb_zero_sub_le S hE hterm T
    have htail0 : {ω : Path Q.Ω | ¬ (Q.stoppingTime ω ≤ (T : ℕ∞))} = ∅ := by
      ext ω; simp [hstop_all ω]
    rw [htail0, measure_empty, ENNReal.toReal_zero, hrem,
      ENNReal.toReal_ofReal (@probEvent_nonneg _ _ _ _ (Classical.decPred _))] at hdiff
    have h0 : |@probEvent _ _ (P.transcriptLaw S)
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E) (Classical.decPred _) -
        Q.eventProb S E| = 0 := le_antisymm hdiff (abs_nonneg _)
    exact (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm

/-- Measurability of the simultaneous Pauli estimation success set `{v | ∀ i, |v i - μ i| ≤ ε}`. -/
lemma measurableSet_finAbsBound {M : ℕ} (μ : Fin M → ℝ) (ε : ℝ) :
    MeasurableSet {v : Fin M → ℝ | ∀ i : Fin M, |v i - μ i| ≤ ε} := by
  have heq : {v : Fin M → ℝ | ∀ i : Fin M, |v i - μ i| ≤ ε} =
      ⋂ i : Fin M, (fun v : Fin M → ℝ => v i) ⁻¹' Set.Icc (μ i - ε) (μ i + ε) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc, abs_le]
    refine forall_congr' fun i => ?_
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [heq]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Icc

lemma measurableSet_pauliEstSuccess {n M : ℕ} (P : Fin M → PauliString n) (ε : ℝ)
    (ρ : MState (QubitVec n)) :
    MeasurableSet {v : Fin M → ℝ | pauliEstSuccess P ε ρ v} :=
  measurableSet_finAbsBound (fun i => ρ.exp_val (pauliHerm (P i))) ε

/-- **Universal Finite-Family Vector Lift (`lift_finite_vector_lb`):**
    Given a `MeasurableAdaptiveProtocol d (Fin M → ℝ) B` that estimates a vector of means
    `μ : ι → Fin M → ℝ` to error `ε` with probability `≥ 1 - δ` (`0 < δ < 1/2`) on a FINITE
    family of states `ρ : ι → MState d`, for ANY slack `η > 0` there is a FINITE
    `P_fin : AdaptiveBatchProtocol d (Fin M → ℝ) B` achieving the EXACT `1 - δ` confidence on
    every `i : ι` (via `measurable_to_finite_transfer` + 3-run coordinatewise `median3Real`) and
    `P_fin.expectedCopies (ρ i) ≤ 3 * (P.expectedCopies (ρ i) + η)`! -/
theorem lift_finite_vector_lb {d : Type} [Fintype d] [DecidableEq d] {B M : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : MeasurableAdaptiveProtocol d (Fin M → ℝ) B)
    (ρ : ι → MState d) (μ : ι → Fin M → ℝ) {ε δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hterm : ∀ i, P.terminatesAS (AdaptiveBatchProtocol.iidSupply (ρ i)))
    (hfin : ∀ i, P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (ρ i)))
    (hsucc : ∀ i, 1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (ρ i))
      {v : Fin M → ℝ | ∀ j : Fin M, |v j - μ i j| ≤ ε})
    {η : ℝ} (hη : 0 < η) :
    ∃ P_fin : AdaptiveBatchProtocol d (Fin M → ℝ) B,
      (∀ i, 1 - δ ≤ @probEvent _ _ (P_fin.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => ∀ j : Fin M, |AdaptiveBatchProtocol.transcriptOut τ j - μ i j| ≤ ε)
        (Classical.decPred _)) ∧
      (∀ i, P_fin.expectedCopies (ρ i) ≤ 3 * (P.expectedCopies (ρ i) + η)) := by
  classical
  rcases threeRun_boost_exists_eta hδ0 hδ1 with ⟨η₀, hη₀, hboost⟩
  let η' : ℝ := min η η₀
  have hη' : 0 < η' := lt_min hη hη₀
  let E : ι → Set (Fin M → ℝ) := fun i => {v | ∀ j : Fin M, |v j - μ i j| ≤ ε}
  have hE : ∀ i, MeasurableSet (E i) := fun i => measurableSet_finAbsBound (μ i) ε
  rcases P.measurable_to_finite_transfer (fun i => AdaptiveBatchProtocol.iidSupply (ρ i))
      E hE hterm hfin hη' with ⟨Q, hQ⟩
  let comb : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ) :=
    fun v₁ v₂ v₃ j => median3Real (v₁ j) (v₂ j) (v₃ j)
  refine ⟨repeatThreeProtocol Q comb, ?_, ?_⟩
  · intro i
    rcases hQ i with ⟨hp, _⟩
    have hp_ge : 1 - δ - η₀ ≤ @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) := by
      have h1 := (abs_le.mp hp).1
      have h2 := hsucc i
      have h3 : η' ≤ η₀ := min_le_right _ _
      linarith
    have hp_le1 : @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) ≤ 1 :=
      @probEvent_le_one _ _ _ _ (Classical.decPred _)
    have hmaj : ∀ v₁ v₂ v₃ : Fin M → ℝ,
        ((v₁ ∈ E i ∧ v₂ ∈ E i) ∨ (v₁ ∈ E i ∧ v₃ ∈ E i) ∨ (v₂ ∈ E i ∧ v₃ ∈ E i)) →
        comb v₁ v₂ v₃ ∈ E i := by
      intro v₁ v₂ v₃ h j
      apply median3Real_mem_interval
      rcases h with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl ⟨h1 j, h2 j⟩
      · exact Or.inr (Or.inl ⟨h1 j, h3 j⟩)
      · exact Or.inr (Or.inr ⟨h2 j, h3 j⟩)
    have hrep := repeatThreeProtocol_event_ge Q comb
      (AdaptiveBatchProtocol.iidSupply (ρ i)) (fun v => v ∈ E i) hmaj
    dsimp only at hrep
    have hcongr1 : @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) =
      probEvent (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) := by
      unfold probEvent; congr 1; ext τ; simp
    have hcongr2 : probEvent ((repeatThreeProtocol Q comb).transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) =
      @probEvent _ _ ((repeatThreeProtocol Q comb).transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => ∀ j : Fin M, |AdaptiveBatchProtocol.transcriptOut τ j - μ i j| ≤ ε)
        (Classical.decPred _) := by
      unfold probEvent; congr 1; ext τ; simp [E]
    rw [hcongr1] at hp_ge hp_le1
    have hboost_i := hboost _ hp_ge hp_le1
    have hle : 1 - δ ≤ probEvent ((repeatThreeProtocol Q comb).transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) := by
      exact hboost_i.trans (by convert hrep)
    exact hle.trans_eq hcongr2
  · intro i
    rcases hQ i with ⟨_, hc⟩
    change (repeatThreeProtocol Q comb).expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply (ρ i)) ≤
      3 * (P.expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply (ρ i)) + η)
    rw [repeatThreeProtocol_expectedCopies]
    have hη_le : η' ≤ η := min_le_left _ _
    linarith

/-- **Universal Finite-Family Unique-Selection Lift (`lift_finite_unique_lb`):**
    Same zero-slack 3-run lift (via `plurality3`) for any discrete selection / identification task
    with unique target `target : ι → α` (`[DecidableEq α]`, `[MeasurableSpace α]`). -/
theorem lift_finite_unique_lb {d α : Type} [Fintype d] [DecidableEq d]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {B : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : MeasurableAdaptiveProtocol d α B)
    (ρ : ι → MState d) (target : ι → α) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hterm : ∀ i, P.terminatesAS (AdaptiveBatchProtocol.iidSupply (ρ i)))
    (hfin : ∀ i, P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (ρ i)))
    (hsucc : ∀ i, 1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (ρ i)) {target i})
    {η : ℝ} (hη : 0 < η) :
    ∃ P_fin : AdaptiveBatchProtocol d α B,
      (∀ i, 1 - δ ≤ @probEvent _ _ (P_fin.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ = target i) (Classical.decPred _)) ∧
      (∀ i, P_fin.expectedCopies (ρ i) ≤ 3 * (P.expectedCopies (ρ i) + η)) := by
  classical
  rcases threeRun_boost_exists_eta hδ0 hδ1 with ⟨η₀, hη₀, hboost⟩
  let η' : ℝ := min η η₀
  have hη' : 0 < η' := lt_min hη hη₀
  let E : ι → Set α := fun i => {target i}
  have hE : ∀ i, MeasurableSet (E i) := fun i => MeasurableSet.singleton (target i)
  rcases P.measurable_to_finite_transfer (fun i => AdaptiveBatchProtocol.iidSupply (ρ i))
      E hE hterm hfin hη' with ⟨Q, hQ⟩
  refine ⟨repeatThreeProtocol Q plurality3, ?_, ?_⟩
  · intro i
    rcases hQ i with ⟨hp, _⟩
    have hp_ge : 1 - δ - η₀ ≤ @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) := by
      have h1 := (abs_le.mp hp).1
      have h2 := hsucc i
      have h3 : η' ≤ η₀ := min_le_right _ _
      linarith
    have hp_le1 : @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) ≤ 1 :=
      @probEvent_le_one _ _ _ _ (Classical.decPred _)
    have hmaj : ∀ y₁ y₂ y₃ : α,
        ((y₁ ∈ E i ∧ y₂ ∈ E i) ∨ (y₁ ∈ E i ∧ y₃ ∈ E i) ∨ (y₂ ∈ E i ∧ y₃ ∈ E i)) →
        plurality3 y₁ y₂ y₃ ∈ E i := fun y₁ y₂ y₃ h => plurality3_eq h
    have hrep := repeatThreeProtocol_event_ge Q plurality3
      (AdaptiveBatchProtocol.iidSupply (ρ i)) (fun y => y ∈ E i) hmaj
    dsimp only at hrep
    have hcongr1 : @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) =
      probEvent (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) := by
      unfold probEvent; congr 1; ext τ; simp
    have hcongr2 : probEvent ((repeatThreeProtocol Q plurality3).transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) =
      @probEvent _ _ ((repeatThreeProtocol Q plurality3).transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ = target i)
        (Classical.decPred _) := by
      unfold probEvent; congr 1; ext τ; simp [E]
    rw [hcongr1] at hp_ge hp_le1
    have hboost_i := hboost _ hp_ge hp_le1
    have hle : 1 - δ ≤ probEvent ((repeatThreeProtocol Q plurality3).transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) := by
      exact hboost_i.trans (by convert hrep)
    exact hle.trans_eq hcongr2
  · intro i
    rcases hQ i with ⟨_, hc⟩
    change (repeatThreeProtocol Q plurality3).expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply (ρ i)) ≤
      3 * (P.expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply (ρ i)) + η)
    rw [repeatThreeProtocol_expectedCopies]
    have hη_le : η' ≤ η := min_le_left _ _
    linarith

/-- Contradiction elimination for finite-index worst-case lower bounds with arbitrary slack `η > 0`:
    if for every `η > 0` there is `i : ι` with `LB ≤ 3 * (f i + η)`, then `∃ i : ι, LB / 3 ≤ f i`. -/
lemma exists_ge_div_three_of_forall_eta {ι : Type} [Fintype ι]
    (f : ι → ℝ) (LB : ℝ)
    (h : ∀ η : ℝ, 0 < η → ∃ i : ι, LB ≤ 3 * (f i + η)) :
    ∃ i : ι, LB / 3 ≤ f i := by
  by_contra hnone
  push Not at hnone
  by_cases hne : Nonempty ι
  · have : Nonempty ι := hne
    have hpos : ∀ i : ι, 0 < LB / 3 - f i := fun i => by linarith [hnone i]
    rcases Finset.exists_min_image Finset.univ (fun i => LB / 3 - f i)
      ⟨Classical.arbitrary ι, Finset.mem_univ _⟩ with ⟨i₀, _, hi₀⟩
    let η : ℝ := (LB / 3 - f i₀) / 2
    have hη : 0 < η := by dsimp only [η]; linarith [hpos i₀]
    rcases h η hη with ⟨i, hi⟩
    have hle : LB / 3 - f i₀ ≤ LB / 3 - f i := hi₀ i (Finset.mem_univ i)
    dsimp only [η] at hi
    linarith [hnone i₀]
  · rcases h 1 one_pos with ⟨i, _⟩
    exact hne ⟨i⟩

end TransferHelpers

/-! ## Section 2: Private-Randomized Nonadaptive Schedule Engine + Regression Test 2 -/

section MixNonadaptiveEngine

/-- **Variational Linear Supporting Hyperplane to `binaryKL`:**
    For any fixed interior reference `(p₀, q₀) ∈ (0, 1)²` with `q₀ < p₀`, `binaryKLTangent p₀ q₀ p q`
    is an AFFINE function of `(p, q)` that:
    1. equals `binaryKL p₀ q₀` at `(p₀, q₀)`,
    2. is monotone INCREASING in `p` and monotone DECREASING in `q`, and
    3. globally minorizes `binaryKL p q` for ALL `p, q ∈ [0, 1]` satisfying `(q = 0 → p = 0)`
       and `(q = 1 → p = 1)` (with ZERO singularities at `q = 0` or `q = 1`!). -/
def binaryKLTangent (p₀ q₀ p q : ℝ) : ℝ :=
  p * Real.log (p₀ / q₀) + (1 - p) * Real.log ((1 - p₀) / (1 - q₀)) -
    (p₀ / q₀) * q - ((1 - p₀) / (1 - q₀)) * (1 - q) + 1

lemma binaryKLTangent_self {p₀ q₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    (hq₀ : 0 < q₀) (hq₁ : q₀ < 1) :
    binaryKLTangent p₀ q₀ p₀ q₀ = binaryKL p₀ q₀ := by
  unfold binaryKLTangent binaryKL
  have h1 : p₀ ≠ 0 := hp₀.ne'
  have h2 : 1 - p₀ ≠ 0 := by linarith
  have h3 : q₀ ≠ 0 := hq₀.ne'
  have h4 : 1 - q₀ ≠ 0 := by linarith
  simp only [h1, h2, ↓reduceIte]
  field_simp [h3, h4]
  ring

lemma binaryKLTangent_mono {p₀ q₀ p₁ p₂ q₁ q₂ : ℝ}
    (_hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hq₀ : 0 < q₀) (_hq₁ : q₀ < 1) (hqp : q₀ < p₀)
    (hp : p₁ ≤ p₂) (hq : q₂ ≤ q₁) :
    binaryKLTangent p₀ q₀ p₁ q₁ ≤ binaryKLTangent p₀ q₀ p₂ q₂ := by
  unfold binaryKLTangent
  have hlog1 : 0 < Real.log (p₀ / q₀) := Real.log_pos ((one_lt_div hq₀).mpr hqp)
  have hlog2 : Real.log ((1 - p₀) / (1 - q₀)) < 0 :=
    Real.log_neg (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
  have hratio1 : 1 < p₀ / q₀ := (one_lt_div hq₀).mpr hqp
  have hratio2 : (1 - p₀) / (1 - q₀) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hdiff :
      (p₂ * Real.log (p₀ / q₀) + (1 - p₂) * Real.log ((1 - p₀) / (1 - q₀)) -
        (p₀ / q₀) * q₂ - ((1 - p₀) / (1 - q₀)) * (1 - q₂) + 1) -
      (p₁ * Real.log (p₀ / q₀) + (1 - p₁) * Real.log ((1 - p₀) / (1 - q₀)) -
        (p₀ / q₀) * q₁ - ((1 - p₀) / (1 - q₀)) * (1 - q₁) + 1) =
      (p₂ - p₁) * (Real.log (p₀ / q₀) - Real.log ((1 - p₀) / (1 - q₀))) +
      (q₁ - q₂) * (p₀ / q₀ - (1 - p₀) / (1 - q₀)) := by ring
  nlinarith

lemma binaryKLTangent_le_binaryKL {p₀ q₀ p q : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hq₀ : 0 < q₀) (hq₁ : q₀ < 1)
    (hp_lo : 0 ≤ p) (hp_hi : p ≤ 1) (hq_lo : 0 ≤ q) (hq_hi : q ≤ 1)
    (hac0 : q = 0 → p = 0) (hac1 : q = 1 → p = 1) :
    binaryKLTangent p₀ q₀ p q ≤ binaryKL p q := by
  unfold binaryKLTangent binaryKL
  have h1p₀ : 0 < 1 - p₀ := by linarith
  have h1q₀ : 0 < 1 - q₀ := by linarith
  -- Term 1: `p * log(p₀/q₀) - (p₀/q₀)*q ≤ (if p = 0 then 0 else p * log(p/q)) - p`
  have ht1 : p * Real.log (p₀ / q₀) - (p₀ / q₀) * q ≤
      (if p = 0 then 0 else p * Real.log (p / q)) - p := by
    by_cases hpz : p = 0
    · subst hpz; simp only [↓reduceIte, zero_mul, zero_sub, sub_zero]
      have : 0 ≤ (p₀ / q₀) * q := mul_nonneg (div_nonneg hp₀.le hq₀.le) hq_lo
      linarith
    · have hp_pos : 0 < p := lt_of_le_of_ne hp_lo (Ne.symm hpz)
      have hq_pos : 0 < q := lt_of_le_of_ne hq_lo (fun h => hpz (hac0 h.symm))
      simp only [hpz, ↓reduceIte]
      have hx : 0 < (p₀ * q) / (q₀ * p) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hx
      have hsplit : Real.log ((p₀ * q) / (q₀ * p)) = Real.log (p₀ / q₀) - Real.log (p / q) := by
        rw [show (p₀ * q) / (q₀ * p) = (p₀ / q₀) / (p / q) by field_simp [hq₀.ne', hp_pos.ne', hq_pos.ne'],
          Real.log_div (div_pos hp₀ hq₀).ne' (div_pos hp_pos hq_pos).ne']
      rw [hsplit] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hsimp : p * ((p₀ * q) / (q₀ * p) - 1) = (p₀ / q₀) * q - p := by
        field_simp [hq₀.ne', hp_pos.ne']
      linarith
  -- Term 2: `(1-p) * log((1-p₀)/(1-q₀)) - ((1-p₀)/(1-q₀))*(1-q) ≤ (if 1-p = 0 then 0 else (1-p)*log((1-p)/(1-q))) - (1-p)`
  have ht2 : (1 - p) * Real.log ((1 - p₀) / (1 - q₀)) - ((1 - p₀) / (1 - q₀)) * (1 - q) ≤
      (if 1 - p = 0 then 0 else (1 - p) * Real.log ((1 - p) / (1 - q))) - (1 - p) := by
    by_cases hp1z : 1 - p = 0
    · simp only [hp1z, ↓reduceIte, zero_mul, zero_sub, sub_zero]
      have : 0 ≤ ((1 - p₀) / (1 - q₀)) * (1 - q) :=
        mul_nonneg (div_nonneg h1p₀.le h1q₀.le) (by linarith)
      linarith
    · have h1p_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith) (Ne.symm hp1z)
      have h1q_pos : 0 < 1 - q := lt_of_le_of_ne (by linarith) (fun h => hp1z (by linarith [hac1 (by linarith)]))
      simp only [hp1z, ↓reduceIte]
      have hx : 0 < ((1 - p₀) * (1 - q)) / ((1 - q₀) * (1 - p)) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hx
      have hsplit : Real.log (((1 - p₀) * (1 - q)) / ((1 - q₀) * (1 - p))) =
          Real.log ((1 - p₀) / (1 - q₀)) - Real.log ((1 - p) / (1 - q)) := by
        rw [show ((1 - p₀) * (1 - q)) / ((1 - q₀) * (1 - p)) =
              ((1 - p₀) / (1 - q₀)) / ((1 - p) / (1 - q)) by
            field_simp [h1q₀.ne', h1p_pos.ne', h1q_pos.ne'],
          Real.log_div (div_pos h1p₀ h1q₀).ne' (div_pos h1p_pos h1q_pos).ne']
      rw [hsplit] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog h1p_pos.le
      have hsimp : (1 - p) * (((1 - p₀) * (1 - q)) / ((1 - q₀) * (1 - p)) - 1) =
          ((1 - p₀) / (1 - q₀)) * (1 - q) - (1 - p) := by
        field_simp [h1q₀.ne', h1p_pos.ne']
      linarith
  linarith

/-- Global Lipschitz bound for `binaryKLTangent p₀ q₀` in `(p, q)`. -/
lemma binaryKLTangent_sub_le (p₀ q₀ p₁ q₁ p₂ q₂ : ℝ) :
    binaryKLTangent p₀ q₀ p₁ q₁ - binaryKLTangent p₀ q₀ p₂ q₂ ≤
      (|Real.log (p₀ / q₀)| + |Real.log ((1 - p₀) / (1 - q₀))|) * |p₁ - p₂| +
      (|p₀ / q₀| + |(1 - p₀) / (1 - q₀)|) * |q₁ - q₂| := by
  unfold binaryKLTangent
  have h1 : (p₁ - p₂) * Real.log (p₀ / q₀) ≤ |Real.log (p₀ / q₀)| * |p₁ - p₂| := by
    calc (p₁ - p₂) * Real.log (p₀ / q₀)
        ≤ |(p₁ - p₂) * Real.log (p₀ / q₀)| := le_abs_self _
      _ = |Real.log (p₀ / q₀)| * |p₁ - p₂| := by rw [abs_mul, mul_comm]
  have h2 : (p₂ - p₁) * Real.log ((1 - p₀) / (1 - q₀)) ≤ |Real.log ((1 - p₀) / (1 - q₀))| * |p₁ - p₂| := by
    calc (p₂ - p₁) * Real.log ((1 - p₀) / (1 - q₀))
        ≤ |(p₂ - p₁) * Real.log ((1 - p₀) / (1 - q₀))| := le_abs_self _
      _ = |Real.log ((1 - p₀) / (1 - q₀))| * |p₁ - p₂| := by rw [abs_mul, abs_sub_comm, mul_comm]
  have h3 : (p₀ / q₀) * (q₂ - q₁) ≤ |p₀ / q₀| * |q₁ - q₂| := by
    calc (p₀ / q₀) * (q₂ - q₁) ≤ |(p₀ / q₀) * (q₂ - q₁)| := le_abs_self _
      _ = |p₀ / q₀| * |q₁ - q₂| := by rw [abs_mul, abs_sub_comm]
  have h4 : ((1 - p₀) / (1 - q₀)) * (q₁ - q₂) ≤ |(1 - p₀) / (1 - q₀)| * |q₁ - q₂| := by
    calc ((1 - p₀) / (1 - q₀)) * (q₁ - q₂) ≤ |((1 - p₀) / (1 - q₀)) * (q₁ - q₂)| := le_abs_self _
      _ = |(1 - p₀) / (1 - q₀)| * |q₁ - q₂| := by rw [abs_mul]
  linarith

/-- Measurable sets on a finite product space `∀ j : Fin T, α j` approximable in `symmDiff`
    measure by finite measurable coordinatewise partitions (`f j : α j → Fin N`). -/
def IsApproxMeasSet {T : ℕ} {α : Fin T → Type} [∀ j, MeasurableSpace (α j)]
    (μ : Measure (∀ j, α j)) (A : Set (∀ j, α j)) : Prop :=
  MeasurableSet A ∧
  ∀ ε : ENNReal, 0 < ε →
    ∃ (N : ℕ) (_ : 0 < N) (f : ∀ j : Fin T, α j → Fin N)
      (_ : ∀ j, Measurable (f j)) (S : Set (Fin T → Fin N)),
      μ (symmDiff A {x | (fun j => f j (x j)) ∈ S}) < ε

/-- **Finite-Partition Approximation Theorem on `MeasurableSpace.pi`:**
    For ANY finite measure `μ` on a finite product `∀ j : Fin T, α j` of ARBITRARY measurable
    spaces `(α j, ℳ_j)`, EVERY measurable set `A` can be approximated in symmetric-difference
    measure within any `ε > 0` by a union of cells of a finite measurable coordinatewise partition!
    Proof: `IsApproxMeasSet μ` is a σ-algebra containing all coordinate cylinders. -/
theorem isApproxMeasSet_of_measurableSet {T : ℕ} {α : Fin T → Type} [∀ j, MeasurableSpace (α j)]
    (μ : Measure (∀ j, α j)) [IsFiniteMeasure μ]
    {A : Set (∀ j, α j)} (hA : MeasurableSet A) :
    IsApproxMeasSet μ A := by
  -- Package `IsApproxMeasSet μ` as a `MeasurableSpace` and show `MeasurableSpace.pi ≤ 𝒞`.
  let 𝒞 : MeasurableSpace (∀ j : Fin T, α j) :=
    { MeasurableSet' := IsApproxMeasSet μ
      measurableSet_empty := ⟨MeasurableSet.empty, fun ε hε =>
        ⟨1, Nat.zero_lt_one, fun _ _ => 0, fun _ => measurable_const, ∅, by simpa using hε⟩⟩
      measurableSet_compl := fun s ⟨hs, happrox⟩ => ⟨hs.compl, fun ε hε => by
        rcases happrox ε hε with ⟨N, hN, f, hf, S, hlt⟩
        refine ⟨N, hN, f, hf, Sᶜ, ?_⟩
        have hsd : symmDiff sᶜ {x | (fun j => f j (x j)) ∈ Sᶜ} =
            symmDiff s {x | (fun j => f j (x j)) ∈ S} := by
          ext x; simp [Set.mem_symmDiff]; tauto
        rwa [hsd]⟩
      measurableSet_iUnion := fun s hs => ⟨MeasurableSet.iUnion fun n => (hs n).1, fun ε hε => by
        let U := ⋃ n : ℕ, s n
        let B : ℕ → Set (∀ j, α j) := fun K => ⋃ n ∈ Finset.range K, s n
        have hB_meas : ∀ K, MeasurableSet (B K) := fun K =>
          MeasurableSet.biUnion (Finset.countable_toSet _) fun n _ => (hs n).1
        have hU_eq : U = ⋃ K : ℕ, B K := by
          ext x; simp only [U, B, Set.mem_iUnion, Finset.mem_range]
          exact ⟨fun ⟨n, hn⟩ => ⟨n + 1, n, Nat.lt_succ_self n, hn⟩, fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩⟩
        have hmono : Monotone B := fun K₁ K₂ hK x hx => by
          simp only [B, Set.mem_iUnion, Finset.mem_range] at hx ⊢
          rcases hx with ⟨n, hn, hxn⟩; exact ⟨n, lt_of_lt_of_le hn hK, hxn⟩
        have hsup : ⨆ K : ℕ, μ (B K) = μ U := by rw [← hmono.measure_iUnion, ← hU_eq]
        -- Choose `ε₁ > 0` finite with `ε₁ + ε₁ ≤ ε`.
        let ε₁ : ENNReal := min (ε / 2) 1
        have hε₁_pos : 0 < ε₁ := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) one_pos
        have hε₁_ne_top : ε₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
        have hε₁_half : ε₁ ≤ ε / 2 := min_le_left _ _
        have htail : ∃ K : ℕ, μ (U \ B K) < ε₁ := by
          by_cases hU0 : μ U = 0
          · refine ⟨0, ?_⟩
            have hle : μ (U \ B 0) ≤ μ U := measure_mono Set.sdiff_subset
            rw [hU0] at hle; exact lt_of_le_of_lt hle hε₁_pos
          · have hU_ne_top : μ U ≠ ⊤ := measure_ne_top μ U
            have hsub_lt : μ U - ε₁ < μ U := ENNReal.sub_lt_self hU_ne_top hU0 hε₁_pos.ne'
            rw [← hsup, lt_iSup_iff] at hsub_lt
            rcases hsub_lt with ⟨K, hK⟩
            rw [hsup] at hK
            refine ⟨K, ?_⟩
            have hB_sub : B K ⊆ U := fun x hx => by
              simp only [B, U, Set.mem_iUnion, Finset.mem_range] at hx ⊢
              rcases hx with ⟨n, _, hxn⟩; exact ⟨n, hxn⟩
            rw [measure_sdiff hB_sub (hB_meas K).nullMeasurableSet (measure_ne_top μ _)]
            exact ENNReal.sub_lt_of_lt_add (measure_mono hB_sub)
              (ENNReal.lt_add_of_sub_lt_left (Or.inr hε₁_ne_top) hK)
        rcases htail with ⟨K, hK_tail⟩
        -- Approximate each `s n` (`n < K`) within `ε₁ / (K + 1)`.
        let δ : ENNReal := ε₁ / ((K + 1 : ℕ) : ENNReal)
        have hδ_pos : 0 < δ := ENNReal.div_pos hε₁_pos.ne' (ENNReal.natCast_ne_top _)
        have hchoose : ∀ n : Fin K,
            ∃ (N : ℕ) (_ : 0 < N) (f : ∀ j : Fin T, α j → Fin N)
              (_ : ∀ j, Measurable (f j)) (S : Set (Fin T → Fin N)),
              μ (symmDiff (s n.val) {x | (fun j => f j (x j)) ∈ S}) < δ :=
          fun n => (hs n.val).2 δ hδ_pos
        choose N_n hN_n f_n hf_n S_n hS_n using hchoose
        -- Common refinement across all `n : Fin K` on every coordinate `j : Fin T`.
        let G := ∀ n : Fin K, Fin (N_n n)
        let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
        have hcard : 0 < Fintype.card G :=
          Fintype.card_pos_iff.mpr ⟨fun n => ⟨0, hN_n n⟩⟩
        let f_ref : ∀ j : Fin T, α j → Fin (Fintype.card G) :=
          fun j a => eG (fun n => f_n n j a)
        have hf_ref : ∀ j : Fin T, Measurable (f_ref j) := fun j =>
          Measurable.of_discrete.comp (measurable_pi_iff.mpr fun n => hf_n n j)
        let S_ref : Set (Fin T → Fin (Fintype.card G)) :=
          {z | ∃ n : Fin K, (fun j => (eG.symm (z j)) n) ∈ S_n n}
        refine ⟨Fintype.card G, hcard, f_ref, hf_ref, S_ref, ?_⟩
        have hR_eq : {x : ∀ j : Fin T, α j | (fun j => f_ref j (x j)) ∈ S_ref} =
            ⋃ n : Fin K, {x | (fun j => f_n n j (x j)) ∈ S_n n} := by
          ext x
          simp only [Set.mem_ofPred_eq, S_ref, Set.mem_iUnion, f_ref, eG.symm_apply_apply]
        have hsd_sub :
            symmDiff U {x | (fun j => f_ref j (x j)) ∈ S_ref} ⊆
              (U \ B K) ∪ ⋃ n : Fin K, symmDiff (s n.val) {x | (fun j => f_n n j (x j)) ∈ S_n n} := by
          rw [hR_eq]
          intro x hx
          rcases hx with ⟨hxU, hxR⟩ | ⟨hxR, hxU⟩
          · by_cases hxB : x ∈ B K
            · right
              simp only [B, Set.mem_iUnion, Finset.mem_range] at hxB
              rcases hxB with ⟨n, hnK, hxn⟩
              refine Set.mem_iUnion.mpr ⟨⟨n, hnK⟩, Or.inl ⟨hxn, fun hmem => hxR (Set.mem_iUnion.mpr ⟨⟨n, hnK⟩, hmem⟩)⟩⟩
            · exact Or.inl ⟨hxU, hxB⟩
          · right
            rcases Set.mem_iUnion.mp hxR with ⟨n, hxn⟩
            refine Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hxn, fun hsx => hxU (Set.mem_iUnion.mpr ⟨n.val, hsx⟩)⟩⟩
        have hsum_le :
            μ (⋃ n : Fin K, symmDiff (s n.val) {x | (fun j => f_n n j (x j)) ∈ S_n n}) ≤
              ∑ n : Fin K, μ (symmDiff (s n.val) {x | (fun j => f_n n j (x j)) ∈ S_n n}) := by
          have := measure_biUnion_finset_le (μ := μ) Finset.univ
            (fun n : Fin K => symmDiff (s n.val) {x | (fun j => f_n n j (x j)) ∈ S_n n})
          simpa only [Finset.mem_univ, Set.iUnion_true] using this
        have hsum_lt :
            ∑ n : Fin K, μ (symmDiff (s n.val) {x | (fun j => f_n n j (x j)) ∈ S_n n}) ≤
              (K : ENNReal) * δ := by
          calc ∑ n : Fin K, μ (symmDiff (s n.val) {x | (fun j => f_n n j (x j)) ∈ S_n n})
              ≤ ∑ _n : Fin K, δ := Finset.sum_le_sum fun n _ => (hS_n n).le
            _ = (K : ENNReal) * δ := by simp
        have hKδ_le : (K : ENNReal) * δ ≤ ε₁ := by
          dsimp only [δ]
          rw [mul_div_assoc', ENNReal.div_le_iff (by norm_num) (ENNReal.natCast_ne_top _)]
          have hK_le : (K : ENNReal) ≤ ((K + 1 : ℕ) : ENNReal) := Nat.cast_le.mpr (Nat.le_succ K)
          exact (mul_le_mul_of_nonneg_right hK_le (bot_le : (0 : ENNReal) ≤ ε₁)).trans_eq (mul_comm _ _)
        have htwo : ε₁ + ε₁ ≤ ε := by
          calc ε₁ + ε₁ ≤ ε / 2 + ε / 2 := add_le_add hε₁_half hε₁_half
            _ = ε := ENNReal.add_halves ε
        calc μ (symmDiff U {x | (fun j => f_ref j (x j)) ∈ S_ref})
            ≤ μ ((U \ B K) ∪ ⋃ n : Fin K, symmDiff (s n.val) {x | (fun j => f_n n j (x j)) ∈ S_n n}) :=
              measure_mono hsd_sub
          _ ≤ μ (U \ B K) + μ (⋃ n : Fin K, symmDiff (s n.val) {x | (fun j => f_n n j (x j)) ∈ S_n n}) :=
              measure_union_le _ _
          _ ≤ μ (U \ B K) + (K : ENNReal) * δ := add_le_add le_rfl (hsum_le.trans hsum_lt)
          _ ≤ μ (U \ B K) + ε₁ := add_le_add le_rfl hKδ_le
          _ < ε₁ + ε₁ := ENNReal.add_lt_add_right hε₁_ne_top hK_tail
          _ ≤ ε := htwo⟩ }
  -- Show `MeasurableSpace.pi ≤ 𝒞` by checking every coordinate cylinder!
  have hle : (MeasurableSpace.pi : MeasurableSpace (∀ j : Fin T, α j)) ≤ 𝒞 := by
    refine iSup_le fun j => ?_
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨(measurable_pi_apply j) hB, fun ε hε => ?_⟩
    classical
    let f : ∀ j' : Fin T, α j' → Fin 2 := fun j' a =>
      if hEq : j' = j then (if hEq ▸ a ∈ B then 1 else 0) else 0
    have hf : ∀ j' : Fin T, Measurable (f j') := fun j' => by
      dsimp only [f]
      by_cases hEq : j' = j
      · subst hEq
        simp only [↓reduceDIte]
        exact Measurable.ite hB measurable_const measurable_const
      · simp only [hEq, ↓reduceDIte]
        exact measurable_const
    let S : Set (Fin T → Fin 2) := {z | z j = 1}
    refine ⟨2, by norm_num, f, hf, S, ?_⟩
    have hset : {x : ∀ j' : Fin T, α j' | (fun j' => f j' (x j')) ∈ S} = (fun x => x j) ⁻¹' B := by
      ext x
      simp only [Set.mem_ofPred_eq, S, f, ↓reduceDIte, Set.mem_preimage]
      by_cases hx : x j ∈ B <;> simp [hx]
    simpa [hset] using hε
  exact hle A hA

/-- Finite-prefix projection `projPrefix T : Path Ω → (∀ j : Fin T, Ω j.val)`. -/
def projPrefix {Ω : ℕ → Type} (T : ℕ) (ω : Path Ω) : ∀ j : Fin T, Ω j.val :=
  fun j => ω (j.val + 1)

lemma measurable_projPrefix {Ω : ℕ → Type} [∀ t, MeasurableSpace (Ω t)] (T : ℕ) :
    Measurable (projPrefix (Ω := Ω) T) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (j.val + 1)

/-- For ANY `MeasurableNonadaptiveProtocol`, pushing `pathMeasure S` forward along `projPrefix T`
    and evaluating on a finite measurable coordinatewise partition `f j : Q.Ω j.val → Fin N` yields
    the EXACT finite product distribution `probProdPi` of `MeasurablePOVM.pushforward`! -/
lemma nonadaptive_prefix_pushforward_eq {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B : ℕ}
    (Q : MeasurableNonadaptiveProtocol d Out B)
    (S : AdaptiveBatchProtocol.BatchSupply d B)
    (T : ℕ) {N : ℕ} (_hN : 0 < N)
    (f : ∀ j : Fin T, Q.Ω j.val → Fin N)
    (hf : ∀ j, Measurable (f j))
    (z : Fin T → Fin N) :
    let Λ : ∀ j : Fin T, POVM (Fin N) (Fin (Q.batchSize j.val) → d) :=
      fun j => (Q.povm j.val).pushforward (f j) (hf j)
    (Measure.map (projPrefix T) (Q.toAdaptive.pathMeasure S)) {x | (fun j => f j (x j)) = z} =
      ENNReal.ofReal (probProdPi (fun j : Fin T =>
        (Λ j).measure (S (Q.batchSize j.val) (Q.batchSize_le j.val))) z : ℝ) := by
  intro Λ
  have hmeas_eq : MeasurableSet {x : ∀ j : Fin T, Q.Ω j.val | (fun j => f j (x j)) = z} := by
    have hfun : Measurable (fun x : ∀ j : Fin T, Q.Ω j.val => fun j => f j (x j)) :=
      measurable_pi_iff.mpr fun j => (hf j).comp (measurable_pi_apply j)
    exact hfun (MeasurableSet.singleton z)
  have hmap_eq : (Measure.map (projPrefix (Ω := Q.toAdaptive.Ω) T) (Q.toAdaptive.pathMeasure S))
      {x | (fun j => f j (x j)) = z} =
      Q.toAdaptive.pathMeasure S (projPrefix (Ω := Q.toAdaptive.Ω) T ⁻¹' {x | (fun j => f j (x j)) = z}) :=
    Measure.map_apply (measurable_projPrefix (Ω := Q.toAdaptive.Ω) T) hmeas_eq
  rw [hmap_eq]
  -- Prove the general prefix indicator formula by induction on `T`.
  have hgen : ∀ (t : ℕ) (f' : ∀ j : Fin t, Q.toAdaptive.Ω j.val → Fin N) (hf' : ∀ j, Measurable (f' j))
      (z' : Fin t → Fin N),
      Q.toAdaptive.pathMeasure S {ω : Path Q.toAdaptive.Ω | ∀ j : Fin t, f' j (ω (j.val + 1)) = z' j} =
        ∏ j : Fin t, (Q.povm j.val).bornMeasure (S (Q.batchSize j.val) (Q.batchSize_le j.val))
          (f' j ⁻¹' {z' j}) := by
    intro t
    induction t with
    | zero =>
        intro f' hf' z'
        have huniv : {ω : Path Q.toAdaptive.Ω | ∀ j : Fin 0, f' j (ω (j.val + 1)) = z' j} = Set.univ := by
          ext ω; simp
        rw [huniv, measure_univ]
        simp
    | succ t ih =>
        intro f' hf' z'
        let g : Hist Q.toAdaptive.Ω (t + 1) → ENNReal := fun h =>
          ({h' : Hist Q.toAdaptive.Ω (t + 1) |
            ∀ j : Fin (t + 1), f' j (h' ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩) = z' j}).indicator 1 h
        have hg_meas : Measurable g := by
          refine measurable_one.indicator ?_
          have heq : {h' : Hist Q.toAdaptive.Ω (t + 1) |
              ∀ j : Fin (t + 1), f' j (h' ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩) = z' j} =
              ⋂ j : Fin (t + 1),
                (fun h' : Hist Q.toAdaptive.Ω (t + 1) => f' j (h' ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩)) ⁻¹' {z' j} := by
            ext h'; simp
          rw [heq]
          exact MeasurableSet.iInter fun j =>
            ((hf' j).comp (measurable_pi_apply (⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩ : Finset.Iic (t + 1))))
              (MeasurableSet.singleton _)
        have hset_meas : MeasurableSet {ω : Path Q.toAdaptive.Ω | ∀ j : Fin (t + 1), f' j (ω (j.val + 1)) = z' j} := by
          have heq : {ω : Path Q.toAdaptive.Ω | ∀ j : Fin (t + 1), f' j (ω (j.val + 1)) = z' j} =
              ⋂ j : Fin (t + 1), (fun ω : Path Q.toAdaptive.Ω => f' j (ω (j.val + 1))) ⁻¹' {z' j} := by
            ext ω; simp
          rw [heq]
          exact MeasurableSet.iInter fun j =>
            ((hf' j).comp (measurable_pi_apply (j.val + 1))) (MeasurableSet.singleton _)
        rw [← lintegral_indicator_one hset_meas]
        have hcongr : ∫⁻ ω, {ω : Path Q.toAdaptive.Ω | ∀ j : Fin (t + 1), f' j (ω (j.val + 1)) = z' j}.indicator 1 ω
              ∂(Q.toAdaptive.pathMeasure S) =
            ∫⁻ ω, g (Preorder.frestrictLe (t + 1) ω) ∂(Q.toAdaptive.pathMeasure S) := by
          refine lintegral_congr fun ω => ?_
          dsimp only [g]
          by_cases h : ∀ j : Fin (t + 1), f' j (ω (j.val + 1)) = z' j
          · simp [h, Preorder.frestrictLe]
          · simp [h, Preorder.frestrictLe]
        rw [hcongr, Q.toAdaptive.lintegral_pathMeasure_frestrictLe S (t + 1) hg_meas]
        -- Peel off step `t` via `partialTraj_comp_partialTraj`!
        have hcomp := Kernel.partialTraj_comp_partialTraj (κ := Q.toAdaptive.stepKernel S)
          (a := 0) (b := t) (c := t + 1) (Nat.zero_le t) (Nat.le_succ t)
        rw [← hcomp, Kernel.lintegral_comp _ _ (rootHist Q.toAdaptive.Ω) hg_meas]
        have hstep_inner : ∀ h : Hist Q.toAdaptive.Ω t,
            ∫⁻ y, g y ∂(Kernel.partialTraj (Q.toAdaptive.stepKernel S) t (t + 1) h) =
              ({h' : Hist Q.toAdaptive.Ω t | ∀ j : Fin t,
                  f' j.castSucc (h' ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩) = z' j.castSucc}).indicator 1 h *
              (Q.povm t).bornMeasure (S (Q.batchSize t) (Q.batchSize_le t))
                (f' (Fin.last t) ⁻¹' {z' (Fin.last t)}) := by
          intro h
          have h1 := Q.toAdaptive.lintegral_partialTraj_step S (t := t) (T := t + 1) (Nat.lt_succ_self t) h hg_meas
          rw [h1]
          simp_rw [Kernel.partialTraj_self, Kernel.id_apply, lintegral_dirac' _ hg_meas]
          have hpt : ∀ ω : Q.toAdaptive.Ω t,
              g (extendHist t h ω) =
                ({h' : Hist Q.toAdaptive.Ω t | ∀ j : Fin t,
                    f' j.castSucc (h' ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩) = z' j.castSucc}).indicator 1 h *
                (f' (Fin.last t) ⁻¹' {z' (Fin.last t)}).indicator 1 ω := by
            intro ω
            have heval_lt : ∀ j : Fin t,
                (extendHist (Ω := Q.toAdaptive.Ω) t h ω) ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩ =
                  h ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩ := by
              intro j; unfold extendHist; simp only [IicProdIoc_def]
              have hle : j.val + 1 ≤ t := by omega
              simp only [hle, ↓reduceDIte]
            have heval_last : (extendHist (Ω := Q.toAdaptive.Ω) t h ω) ⟨t + 1, Finset.mem_Iic.mpr (le_refl _)⟩ = ω := by
              unfold extendHist; simp only [IicProdIoc_def]
              have hnot : ¬ (t + 1 ≤ t) := by omega
              simp only [hnot, ↓reduceDIte]; rfl
            dsimp only [g]
            have hiff : (∀ j : Fin (t + 1),
                f' j (extendHist t h ω ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩) = z' j) ↔
                (∀ j : Fin t, f' j.castSucc (h ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩) = z' j.castSucc) ∧
                f' (Fin.last t) ω = z' (Fin.last t) := by
              constructor
              · intro hall
                refine ⟨fun j => by simpa [heval_lt j] using hall j.castSucc,
                  by simpa [heval_last] using hall (Fin.last t)⟩
              · rintro ⟨hprev, hlast⟩ j
                refine Fin.lastCases ?_ (fun j' => ?_) j
                · simpa [heval_last] using hlast
                · simpa [heval_lt j'] using hprev j'
            by_cases hp : ∀ j : Fin t, f' j.castSucc (h ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩) = z' j.castSucc
            · by_cases hl : f' (Fin.last t) ω = z' (Fin.last t)
              · have hall := hiff.mpr ⟨hp, hl⟩
                simp [hall, hp, hl]
              · have hall : ¬ (∀ j : Fin (t + 1),
                    f' j (extendHist t h ω ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩) = z' j) :=
                  fun h => hl (hiff.mp h).2
                simp [hall, hp, hl]
            · have hall : ¬ (∀ j : Fin (t + 1),
                  f' j (extendHist t h ω ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩) = z' j) :=
                fun h => hp (hiff.mp h).1
              simp [hall, hp]
          simp_rw [hpt]
          have hmeas_last : MeasurableSet (f' (Fin.last t) ⁻¹' {z' (Fin.last t)}) :=
            (hf' (Fin.last t)) (MeasurableSet.singleton _)
          exact (lintegral_const_mul _ (measurable_one.indicator hmeas_last)).trans
            (congrArg _ (lintegral_indicator_one hmeas_last))
        simp_rw [hstep_inner]
        have hprev_meas : Measurable (fun h : Hist Q.toAdaptive.Ω t =>
            ({h' : Hist Q.toAdaptive.Ω t | ∀ j : Fin t,
              f' j.castSucc (h' ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩) = z' j.castSucc}).indicator
              (1 : Hist Q.toAdaptive.Ω t → ENNReal) h) := by
          refine measurable_one.indicator ?_
          have heq : {h' : Hist Q.toAdaptive.Ω t | ∀ j : Fin t,
              f' j.castSucc (h' ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩) = z' j.castSucc} =
              ⋂ j : Fin t,
                (fun h' : Hist Q.toAdaptive.Ω t => f' j.castSucc (h' ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩)) ⁻¹' {z' j.castSucc} := by
            ext h'; simp
          rw [heq]
          exact MeasurableSet.iInter fun j =>
            ((hf' j.castSucc).comp (measurable_pi_apply (⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩ : Finset.Iic t)))
              (MeasurableSet.singleton _)
        rw [lintegral_mul_const _ hprev_meas, ← Q.toAdaptive.lintegral_pathMeasure_frestrictLe S t hprev_meas]
        have hset_prev_meas : MeasurableSet {ω : Path Q.toAdaptive.Ω | ∀ j : Fin t, f' j.castSucc (ω (j.val + 1)) = z' j.castSucc} := by
          have heq : {ω : Path Q.toAdaptive.Ω | ∀ j : Fin t, f' j.castSucc (ω (j.val + 1)) = z' j.castSucc} =
              ⋂ j : Fin t, (fun ω : Path Q.toAdaptive.Ω => f' j.castSucc (ω (j.val + 1))) ⁻¹' {z' j.castSucc} := by
            ext ω; simp
          rw [heq]
          exact MeasurableSet.iInter fun j =>
            ((hf' j.castSucc).comp (measurable_pi_apply (j.val + 1))) (MeasurableSet.singleton _)
        have hcongr_prev :
            ∫⁻ ω, ({h' : Hist Q.toAdaptive.Ω t | ∀ j : Fin t,
                f' j.castSucc (h' ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩) = z' j.castSucc}).indicator
                (1 : Hist Q.toAdaptive.Ω t → ENNReal) (Preorder.frestrictLe t ω) ∂(Q.toAdaptive.pathMeasure S) =
            Q.toAdaptive.pathMeasure S {ω | ∀ j : Fin t, f' j.castSucc (ω (j.val + 1)) = z' j.castSucc} := by
          rw [← lintegral_indicator_one hset_prev_meas]
          refine lintegral_congr fun ω => ?_
          by_cases h : ∀ j : Fin t, f' j.castSucc (ω (j.val + 1)) = z' j.castSucc
          · simp [h, Preorder.frestrictLe]
          · simp [h, Preorder.frestrictLe]
        rw [hcongr_prev, ih (fun j => f' j.castSucc) (fun j => hf' j.castSucc) (fun j => z' j.castSucc),
          Fin.prod_univ_castSucc]
        rfl
  have hpre : projPrefix (Ω := Q.toAdaptive.Ω) T ⁻¹' {x | (fun j => f j (x j)) = z} =
      {ω : Path Q.toAdaptive.Ω | ∀ j : Fin T, f j (ω (j.val + 1)) = z j} := by
    ext ω; simp [projPrefix, funext_iff]
  rw [hpre, hgen T f hf z, probProdPi_apply,
    ENNReal.ofReal_prod_of_nonneg (fun j _ => prob_nonneg _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact ((Q.povm j.val).pushforward_measure_apply (f j) (hf j)
    (S (Q.batchSize j.val) (Q.batchSize_le j.val)) (z j)).symm

/-- For ANY fixed `MeasurableNonadaptiveProtocol` `Q`, ANY copy cap `C : ℕ`, and ANY finite family
    of measurable sets `E : Fin m → Set Out`, let `a_i` and `b_i` be the probabilities under
    `ρP i = singlePauliState m (2ε) _ i` and `ρM i = singlePauliState m (-2ε) _ i` of the
    copy-capped halting event `τ < ⊤ ∧ totalCopies ≤ C ∧ stoppedOut ∈ E i`.
    Then for EVERY `(p₀, q₀) ∈ (0, 1)²`:
    `∑ i : Fin m, binaryKLTangent p₀ q₀ (a_i) (b_i) ≤ 128 * ε^2 * C`! -/
lemma fixed_nonadaptive_pairs_tangent_sum_le {m : ℕ} {Out : Type} [MeasurableSpace Out]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {p₀ q₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hq₀ : 0 < q₀) (hq₁ : q₀ < 1)
    (Q : MeasurableNonadaptiveProtocol (QubitVec ((m + 1) / 2)) Out 2)
    (C : ℕ) (E : Fin m → Set Out) (hE : ∀ i, MeasurableSet (E i)) :
    let hu : |2 * ε| ≤ 3 / 4 := by rw [abs_of_pos (by positivity)]; linarith
    let hv : |-(2 * ε)| ≤ 3 / 4 := by rw [abs_neg, abs_of_pos (by positivity)]; linarith
    let ρP : Fin m → MState (QubitVec ((m + 1) / 2)) := fun i => singlePauliState m (2 * ε) hu i
    let ρM : Fin m → MState (QubitVec ((m + 1) / 2)) := fun i => singlePauliState m (-(2 * ε)) hv i
    let capEv (i : Fin m) : Set (Path Q.toAdaptive.Ω) :=
      {ω | Q.toAdaptive.stoppingTime ω < ⊤ ∧ Q.toAdaptive.totalCopies ω ≤ (C : ENNReal) ∧
           Q.toAdaptive.stoppedOut ω ∈ E i}
    ∑ i : Fin m, binaryKLTangent p₀ q₀
      ((Q.toAdaptive.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)) (capEv i)).toReal)
      ((Q.toAdaptive.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)) (capEv i)).toReal) ≤
      128 * ε ^ 2 * (C : ℝ) := by
  intro hu hv ρP ρM capEv
  let P := Q.toAdaptive
  have hv_half : |-(2 * ε)| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos (by positivity)]; linarith
  -- Prove `LHS ≤ 128 * ε^2 * C + η` for every `η > 0`.
  apply le_of_forall_pos_le_add
  intro η hη
  let L_tan : ℝ := (|Real.log (p₀ / q₀)| + |Real.log ((1 - p₀) / (1 - q₀))|) +
    (|p₀ / q₀| + |(1 - p₀) / (1 - q₀)|) + 1
  have hL_pos : 0 < L_tan := by positivity
  let η₁ : ℝ := η / (4 * ((m : ℝ) + 1) * L_tan)
  have hη₁ : 0 < η₁ := by positivity
  -- Step 1: Choose a finite horizon `T : ℕ` with `Q.prefixCopies T ≤ C` whose horizon-`T`
  -- copy-capped event approximates `capEv i` within `η₁` under both `ρP i` and `ρM i`!
  let capEvT (T : ℕ) (i : Fin m) : Set (Path P.Ω) :=
    {ω | P.stoppingTime ω ≤ (T : ℕ∞) ∧ P.totalCopies ω ≤ (C : ENNReal) ∧ P.stoppedOut ω ∈ E i}
  have hcap_union : ∀ i : Fin m, (capEv i : Set (Path P.Ω)) = ⋃ T : ℕ, capEvT T i := by
    intro i; ext ω
    rw [Set.mem_iUnion]
    simp only [capEv, capEvT, P, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hlt, hle, hmem⟩
      cases ht : Q.toAdaptive.stoppingTime ω with
      | top => simp [ht] at hlt
      | coe T => exact ⟨T, le_refl _, hle, hmem⟩
    · rintro ⟨T, hleT, hle, hmem⟩
      exact ⟨lt_of_le_of_lt hleT (ENat.natCast_lt_top T), hle, hmem⟩
  have hT_ex : ∃ T : ℕ, Q.prefixCopies T ≤ C ∧ ∀ i : Fin m,
      ((P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)) (capEv i)).toReal -
       (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)) (capEvT T i)).toReal ≤ η₁) ∧
      ((P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)) (capEv i)).toReal -
       (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)) (capEvT T i)).toReal ≤ η₁) := by
    by_cases hex_big : ∃ t : ℕ, C < Q.prefixCopies (t + 1)
    · -- Case A: some finite prefix exceeds `C`; take the smallest such `t` (`T = t`, `prefixCopies T ≤ C`).
      classical
      let T : ℕ := Nat.find hex_big
      have hT_gt : C < Q.prefixCopies (T + 1) := Nat.find_spec hex_big
      have hT_le : Q.prefixCopies T ≤ C := by
        cases hTeq : T with
        | zero => simp [MeasurableNonadaptiveProtocol.prefixCopies]
        | succ T' =>
            have hlt : T' < T := by omega
            exact not_lt.mp (Nat.find_min hex_big hlt)
      -- Every `ω ∈ capEv i` MUST halt at round `≤ T` (otherwise `copiesBefore (T + 1) ω = prefixCopies (T + 1) > C`)!
      have heq_set : ∀ i : Fin m, capEvT T i = capEv i := by
        intro i; ext ω
        simp only [capEvT, capEv, P, Set.mem_ofPred_eq]
        refine ⟨fun ⟨hleT, hleC, hm⟩ => ⟨lt_of_le_of_lt hleT (ENat.natCast_lt_top T), hleC, hm⟩,
          fun ⟨_, hleC, hm⟩ => ⟨?_, hleC, hm⟩⟩
        by_contra hnot
        have hall : ∀ s ∈ Finset.range (T + 1),
            P.shouldHalt s (Preorder.frestrictLe s ω) = false := by
          intro s hs
          have hsT : s ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          by_contra hne
          have hst : P.shouldHalt s (Preorder.frestrictLe s ω) = true := by
            cases hval : P.shouldHalt s (Preorder.frestrictLe s ω) <;> simp_all
          exact hnot (le_trans (iInf₂_le s hst) (Nat.cast_le.mpr hsT))
        have hcb_eq : P.copiesBefore (T + 1) ω = Q.prefixCopies (T + 1) := by
          unfold MeasurableAdaptiveProtocol.copiesBefore MeasurableNonadaptiveProtocol.prefixCopies
          refine Finset.sum_congr rfl fun s hs => ?_
          unfold MeasurableAdaptiveProtocol.stepCopies
          have hall_s : ∀ u ∈ Finset.range (s + 1),
              P.shouldHalt u (Preorder.frestrictLe u ω) = false := fun u hu =>
            hall u (Finset.mem_range.mpr (by
              have := Finset.mem_range.mp hs; have := Finset.mem_range.mp hu; omega))
          simp only [eq_true hall_s, ↓reduceIte]; rfl
        have hle_tot : (P.copiesBefore (T + 1) ω : ENNReal) ≤ P.totalCopies ω := by
          rw [P.totalCopies_eq_iSup_copiesBefore]
          exact le_iSup (fun T' : ℕ => (P.copiesBefore T' ω : ENNReal)) (T + 1)
        have hle_C : Q.prefixCopies (T + 1) ≤ C := by
          rw [← hcb_eq]; exact Nat.cast_le.mp (hle_tot.trans hleC)
        omega
      refine ⟨T, hT_le, fun i => ?_⟩
      simp only [heq_set i, sub_self]; exact ⟨hη₁.le, hη₁.le⟩
    · -- Case B: `∀ t, prefixCopies (t + 1) ≤ C` (hence `∀ T, prefixCopies T ≤ C`); pick `T` by upward continuity!
      push Not at hex_big
      have hall_C : ∀ T : ℕ, Q.prefixCopies T ≤ C := fun T => by
        cases T with
        | zero => simp [MeasurableNonadaptiveProtocol.prefixCopies]
        | succ t => exact hex_big t
      have hT_one : ∀ (S : AdaptiveBatchProtocol.BatchSupply (QubitVec ((m + 1) / 2)) 2) (i : Fin m),
          ∃ T : ℕ, (P.pathMeasure S (capEv i)).toReal -
            (P.pathMeasure S (capEvT T i)).toReal ≤ η₁ := by
        intro S i
        have hmono : Monotone (fun T : ℕ => capEvT T i) := fun T₁ T₂ hT ω ⟨h1, h2, h3⟩ =>
          ⟨le_trans h1 (Nat.cast_le.mpr hT), h2, h3⟩
        have hsup : ⨆ T : ℕ, P.pathMeasure S (capEvT T i) = P.pathMeasure S (capEv i) := by
          rw [← hmono.measure_iUnion, ← hcap_union i]
        by_cases h0 : (P.pathMeasure S (capEv i)).toReal ≤ η₁
        · exact ⟨0, by linarith [ENNReal.toReal_nonneg (a := P.pathMeasure S (capEvT 0 i))]⟩
        · push Not at h0
          set p_ev : ℝ := (P.pathMeasure S (capEv i)).toReal
          have hlt : ENNReal.ofReal (p_ev - η₁) < P.pathMeasure S (capEv i) := by
            have heq_ev : P.pathMeasure S (capEv i) = ENNReal.ofReal p_ev :=
              (ENNReal.ofReal_toReal (measure_ne_top (P.pathMeasure S) (capEv i))).symm
            rw [heq_ev]
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hη₁ h0)).mpr (sub_lt_self p_ev hη₁)
          rw [← hsup, lt_iSup_iff] at hlt
          rcases hlt with ⟨T, hT⟩
          refine ⟨T, ?_⟩
          have hle := ENNReal.toReal_mono (measure_ne_top (P.pathMeasure S) (capEvT T i)) hT.le
          rw [ENNReal.toReal_ofReal (sub_nonneg.mpr h0.le)] at hle
          exact sub_le_comm.mp hle
      choose TP hTP using fun i => hT_one (AdaptiveBatchProtocol.iidSupply (ρP i)) i
      choose TM hTM using fun i => hT_one (AdaptiveBatchProtocol.iidSupply (ρM i)) i
      let T : ℕ := max (Finset.univ.sup TP) (Finset.univ.sup TM)
      refine ⟨T, hall_C T, fun i => ?_⟩
      have hmono : Monotone (fun T' : ℕ => capEvT T' i) := fun T₁ T₂ hT ω ⟨h1, h2, h3⟩ =>
        ⟨le_trans h1 (Nat.cast_le.mpr hT), h2, h3⟩
      have hP_le : TP i ≤ T := le_trans (Finset.le_sup (f := TP) (Finset.mem_univ i)) (le_max_left _ _)
      have hM_le : TM i ≤ T := le_trans (Finset.le_sup (f := TM) (Finset.mem_univ i)) (le_max_right _ _)
      have hP_m := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hmono hP_le) (μ := P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i))))
      have hM_m := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hmono hM_le) (μ := P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i))))
      exact ⟨by linarith [hTP i], by linarith [hTM i]⟩
  rcases hT_ex with ⟨T, hT_copies, hT_approx⟩
  -- Step 2: Each `capEvT T i` depends ONLY on `projPrefix T ω`!
  let toHist (x : ∀ j : Fin T, P.Ω j.val) : Hist P.Ω T := fun s =>
    match hs : s.1 with
    | 0 => PUnit.unit
    | r + 1 => x (⟨r, by have := Finset.mem_Iic.mp s.2; omega⟩ : Fin T)
  have htoHist_meas : Measurable toHist := by
    refine measurable_pi_iff.mpr fun ⟨s, hs⟩ => ?_
    cases s with
    | zero => exact measurable_const
    | succ r => exact measurable_pi_apply (⟨r, by have := Finset.mem_Iic.mp hs; omega⟩ : Fin T)
  let A_set (i : Fin m) : Set (∀ j : Fin T, P.Ω j.val) :=
    {x | ∃ t : Fin (T + 1),
      P.shouldHalt t.val (restrictHist (Nat.lt_succ_iff.mp t.isLt) (toHist x)) = true ∧
      (∀ u : Fin t.val,
        P.shouldHalt u.val (restrictHist (by omega) (toHist x)) = false) ∧
      Q.prefixCopies t.val ≤ C ∧
      P.haltOut t.val (restrictHist (Nat.lt_succ_iff.mp t.isLt) (toHist x)) ∈ E i}
  have hA_meas : ∀ i : Fin m, MeasurableSet (A_set i) := fun i => by
    have heq : A_set i = ⋃ t : Fin (T + 1),
        ({x | P.shouldHalt t.val (restrictHist (Nat.lt_succ_iff.mp t.isLt) (toHist x)) = true} ∩
         (⋂ u : Fin t.val,
           {x | P.shouldHalt u.val (restrictHist (by omega) (toHist x)) = false}) ∩
         {x | Q.prefixCopies t.val ≤ C} ∩
         {x | P.haltOut t.val (restrictHist (Nat.lt_succ_iff.mp t.isLt) (toHist x)) ∈ E i}) := by
      ext x
      simp only [A_set, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
      refine exists_congr fun t => ?_
      tauto
    rw [heq]
    refine MeasurableSet.iUnion fun t => ?_
    refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_) ?_
    · exact ((P.measurable_shouldHalt t.val).comp ((measurable_restrictHist _).comp htoHist_meas))
        (MeasurableSet.singleton true)
    · exact MeasurableSet.iInter fun u =>
        ((P.measurable_shouldHalt u.val).comp ((measurable_restrictHist _).comp htoHist_meas))
          (MeasurableSet.singleton false)
    · by_cases hC : Q.prefixCopies t.val ≤ C <;> simp [hC]
    · exact ((P.measurable_haltOut t.val).comp ((measurable_restrictHist _).comp htoHist_meas)) (hE i)
  have hA_pre : ∀ i : Fin m, projPrefix (Ω := P.Ω) T ⁻¹' (A_set i) = capEvT T i := by
    intro i; ext ω
    have hhist_eq : toHist (projPrefix (Ω := P.Ω) T ω) = Preorder.frestrictLe T ω := by
      funext ⟨s, hs⟩
      cases s with
      | zero => rfl
      | succ r => rfl
    have hrest_eq : ∀ {t : ℕ} (ht : t ≤ T),
        restrictHist ht (toHist (projPrefix (Ω := P.Ω) T ω)) = Preorder.frestrictLe t ω := fun ht => by
      rw [hhist_eq, restrictHist_frestrictLe]
    simp only [A_set, capEvT, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht_sh, ht_prev, ht_C, ht_E⟩
      have hhalt : P.haltsAt t.val ω = true := by
        unfold MeasurableAdaptiveProtocol.haltsAt
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, fun u hu => ?_⟩
        · rw [← hrest_eq (Nat.lt_succ_iff.mp t.isLt)]; exact ht_sh
        · have hut : u < t.val := Finset.mem_range.mp hu
          rw [← hrest_eq (by omega)]; exact ht_prev ⟨u, hut⟩
      have hst_eq : P.stoppingTime ω = (t.val : ℕ∞) :=
        (P.stoppingTime_eq_coe_iff t.val ω).mpr hhalt
      have hout_eq : P.stoppedOut ω = P.haltOut t.val (Preorder.frestrictLe t.val ω) := by
        unfold MeasurableAdaptiveProtocol.stoppedOut
        rw [hst_eq]
      have htot_eq : P.totalCopies ω = (Q.prefixCopies t.val : ENNReal) := by
        rw [P.totalCopies_eq_iSup_copiesBefore ω]
        have hstep_eq : ∀ s : ℕ, P.stepCopies s ω = if s < t.val then Q.batchSize s else 0 := by
          intro s; unfold MeasurableAdaptiveProtocol.stepCopies
          by_cases hslt : s < t.val
          · have hall : ∀ u ∈ Finset.range (s + 1),
                P.shouldHalt u (Preorder.frestrictLe u ω) = false := fun u hu => by
              have hut : u < t.val := by have := Finset.mem_range.mp hu; omega
              rw [← hrest_eq (by omega)]; exact ht_prev ⟨u, hut⟩
            simp only [hslt, eq_true hall, ↓reduceIte]; rfl
          · have hnot : ¬ (∀ u ∈ Finset.range (s + 1),
                P.shouldHalt u (Preorder.frestrictLe u ω) = false) := by
              intro hall
              have := hall t.val (Finset.mem_range.mpr (by omega))
              have hsh' : P.shouldHalt t.val (Preorder.frestrictLe t.val ω) = true := by
                rw [← hrest_eq (Nat.lt_succ_iff.mp t.isLt)]; exact ht_sh
              rw [hsh'] at this; exact Bool.false_ne_true this.symm
            simp only [hslt, hnot, ↓reduceIte]
        apply le_antisymm
        · refine iSup_le fun T' => ?_
          unfold MeasurableAdaptiveProtocol.copiesBefore MeasurableNonadaptiveProtocol.prefixCopies
          simp_rw [hstep_eq]
          refine Nat.cast_le.mpr ?_
          calc ∑ s ∈ Finset.range T', (if s < t.val then Q.batchSize s else 0)
              = ∑ s ∈ (Finset.range T').filter (· < t.val), Q.batchSize s := by rw [Finset.sum_filter]
            _ ≤ ∑ s ∈ Finset.range t.val, Q.batchSize s :=
                Finset.sum_le_sum_of_subset fun s hs => Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
        · refine le_trans ?_ (le_iSup (fun T' : ℕ => (P.copiesBefore T' ω : ENNReal)) t.val)
          unfold MeasurableAdaptiveProtocol.copiesBefore MeasurableNonadaptiveProtocol.prefixCopies
          simp_rw [hstep_eq]
          refine le_of_eq (congrArg Nat.cast (Finset.sum_congr rfl fun s hs => ?_))
          simp [Finset.mem_range.mp hs]
      refine ⟨by rw [hst_eq]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp t.isLt),
        by rw [htot_eq]; exact Nat.cast_le.mpr ht_C,
        by rw [hout_eq, ← hrest_eq (Nat.lt_succ_iff.mp t.isLt)]; exact ht_E⟩
    · rintro ⟨hleT, hleC, hmemE⟩
      rcases (P.stoppingTime_le_iff T ω).mp hleT with ⟨t, htT, hhalt⟩
      have hst_eq : P.stoppingTime ω = (t : ℕ∞) :=
        (P.stoppingTime_eq_coe_iff t ω).mpr hhalt
      unfold MeasurableAdaptiveProtocol.haltsAt at hhalt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhalt
      have hout_eq : P.stoppedOut ω = P.haltOut t (Preorder.frestrictLe t ω) := by
        unfold MeasurableAdaptiveProtocol.stoppedOut; rw [hst_eq]
      have hcb_eq : P.copiesBefore t ω = Q.prefixCopies t := by
        unfold MeasurableAdaptiveProtocol.copiesBefore MeasurableNonadaptiveProtocol.prefixCopies
        refine Finset.sum_congr rfl fun s hs => ?_
        unfold MeasurableAdaptiveProtocol.stepCopies
        have hall : ∀ u ∈ Finset.range (s + 1),
            P.shouldHalt u (Preorder.frestrictLe u ω) = false := fun u hu =>
          hhalt.2 u (Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; have := Finset.mem_range.mp hu; omega))
        simp only [eq_true hall, ↓reduceIte]; rfl
      have hC_le : Q.prefixCopies t ≤ C := by
        rw [← hcb_eq]
        have h1 : (P.copiesBefore t ω : ENNReal) ≤ P.totalCopies ω := by
          rw [P.totalCopies_eq_iSup_copiesBefore ω]
          exact le_iSup (fun T' : ℕ => (P.copiesBefore T' ω : ENNReal)) t
        exact Nat.cast_le.mp (h1.trans hleC)
      refine ⟨⟨t, Nat.lt_succ_of_le htT⟩, ?_, ?_, hC_le, ?_⟩
      · rw [hrest_eq htT]; exact hhalt.1
      · intro u; rw [hrest_eq (by omega)]; exact hhalt.2 u.val (Finset.mem_range.mpr u.isLt)
      · rw [hout_eq] at hmemE; rw [hrest_eq htT]; exact hmemE
  -- Step 3: Approximate all `A_set i` simultaneously via ONE common finite measurable partition!
  let νP : Fin m → Measure (∀ j : Fin T, P.Ω j.val) := fun i =>
    Measure.map (projPrefix (Ω := P.Ω) T) (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)))
  let νM : Fin m → Measure (∀ j : Fin T, P.Ω j.val) := fun i =>
    Measure.map (projPrefix (Ω := P.Ω) T) (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)))
  have hprob_νP : ∀ i, IsProbabilityMeasure (νP i) := fun i =>
    ⟨by
      have hm : (Measure.map (projPrefix (Ω := P.Ω) T) (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)))) Set.univ =
          P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)) (projPrefix (Ω := P.Ω) T ⁻¹' Set.univ) :=
        Measure.map_apply (measurable_projPrefix (Ω := P.Ω) T) MeasurableSet.univ
      change (Measure.map (projPrefix (Ω := P.Ω) T) (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)))) Set.univ = 1
      rw [hm, Set.preimage_univ, measure_univ]⟩
  have hprob_νM : ∀ i, IsProbabilityMeasure (νM i) := fun i =>
    ⟨by
      have hm : (Measure.map (projPrefix (Ω := P.Ω) T) (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)))) Set.univ =
          P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)) (projPrefix (Ω := P.Ω) T ⁻¹' Set.univ) :=
        Measure.map_apply (measurable_projPrefix (Ω := P.Ω) T) MeasurableSet.univ
      change (Measure.map (projPrefix (Ω := P.Ω) T) (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)))) Set.univ = 1
      rw [hm, Set.preimage_univ, measure_univ]⟩
  let μ_sum : Measure (∀ j : Fin T, P.Ω j.val) := ∑ i : Fin m, (νP i + νM i)
  have hfin_sum : IsFiniteMeasure μ_sum := by
    constructor
    simp only [μ_sum, Measure.coe_finsetSum, Measure.coe_add, Finset.sum_apply, Pi.add_apply]
    refine ENNReal.sum_lt_top.mpr fun i _ => ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have := hprob_νP i; exact measure_lt_top (νP i) Set.univ
    · have := hprob_νM i; exact measure_lt_top (νM i) Set.univ
  have happrox_each : ∀ i : Fin m,
      ∃ (N : ℕ) (_ : 0 < N) (f : ∀ j : Fin T, P.Ω j.val → Fin N)
        (_ : ∀ j, Measurable (f j)) (S : Set (Fin T → Fin N)),
        μ_sum (symmDiff (A_set i) {x | (fun j => f j (x j)) ∈ S}) < ENNReal.ofReal η₁ :=
    fun i => (isApproxMeasSet_of_measurableSet μ_sum (hA_meas i)).2
      (ENNReal.ofReal η₁) (ENNReal.ofReal_pos.mpr hη₁)
  choose N_i hN_i f_i hf_i S_i hS_i using happrox_each
  -- Common refinement across all `i : Fin m`!
  let G := ∀ i : Fin m, Fin (N_i i)
  let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  have hN_all : 0 < Fintype.card G :=
    Fintype.card_pos_iff.mpr ⟨fun i => ⟨0, hN_i i⟩⟩
  let f_all : ∀ j : Fin T, P.Ω j.val → Fin (Fintype.card G) :=
    fun j a => eG (fun i => f_i i j a)
  have hf_all : ∀ j : Fin T, Measurable (f_all j) := fun j =>
    Measurable.of_discrete.comp (measurable_pi_iff.mpr fun i => hf_i i j)
  let S_all : Fin m → Set (Fin T → Fin (Fintype.card G)) :=
    fun i => {z | (fun j => (eG.symm (z j)) i) ∈ S_i i}
  let R_all : Fin m → Set (∀ j : Fin T, P.Ω j.val) :=
    fun i => {x | (fun j => f_all j (x j)) ∈ S_all i}
  have hR_eq : ∀ i : Fin m, R_all i = {x | (fun j => f_i i j (x j)) ∈ S_i i} := fun i => by
    ext x; simp [R_all, S_all, f_all]
  -- Push forward each round's POVM along `f_all j` to obtain a finite POVM `Λ_j`!
  let Λ : ∀ j : Fin T, POVM (Fin (Fintype.card G)) (Fin (Q.batchSize j.val) → QubitVec ((m + 1) / 2)) :=
    fun j => (Q.povm j.val).pushforward (f_all j) (hf_all j)
  let πP : Fin m → ProbDistribution (Fin T → Fin (Fintype.card G)) := fun i =>
    probProdPi (fun j : Fin T => (Λ j).measure (ρP i ⊗ᴹ^ Q.batchSize j.val))
  let πM : Fin m → ProbDistribution (Fin T → Fin (Fintype.card G)) := fun i =>
    probProdPi (fun j : Fin T => (Λ j).measure (ρM i ⊗ᴹ^ Q.batchSize j.val))
  -- Exact match `(νP i (R_all i)).toReal = probEvent (πP i) (· ∈ S_all i)`.
  classical
  have hR_prob : ∀ (ρ : MState (QubitVec ((m + 1) / 2))) (i : Fin m),
      ((Measure.map (projPrefix (Ω := P.Ω) T) (P.pathMeasure (AdaptiveBatchProtocol.iidSupply ρ)))
          (R_all i)).toReal =
        @probEvent _ _ (probProdPi (fun j : Fin T => (Λ j).measure (ρ ⊗ᴹ^ Q.batchSize j.val)))
          (fun z => z ∈ S_all i) (Classical.decPred _) := by
    intro ρ i
    let ν := Measure.map (projPrefix (Ω := P.Ω) T) (P.pathMeasure (AdaptiveBatchProtocol.iidSupply ρ))
    have hdisj_z : Set.PairwiseDisjoint (Finset.univ.filter (fun z : Fin T → Fin (Fintype.card G) => z ∈ S_all i) : Set _)
        (fun z => {x : ∀ j : Fin T, P.Ω j.val | (fun j => f_all j (x j)) = z}) := by
      intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]; intro x h1 h2; exact hne (h1.symm.trans h2)
    have hmeas_z : ∀ z : Fin T → Fin (Fintype.card G),
        MeasurableSet {x : ∀ j : Fin T, P.Ω j.val | (fun j => f_all j (x j)) = z} := fun z =>
      (measurable_pi_iff.mpr fun j => (hf_all j).comp (measurable_pi_apply j)) (MeasurableSet.singleton z)
    have hunion : R_all i = ⋃ z ∈ Finset.univ.filter (fun z : Fin T → Fin (Fintype.card G) => z ∈ S_all i),
        {x : ∀ j : Fin T, P.Ω j.val | (fun j => f_all j (x j)) = z} := by
      ext x; simp [R_all]
    change (ν (R_all i)).toReal = _
    rw [hunion, measure_biUnion_finset hdisj_z (fun z _ => hmeas_z z)]
    have hterm : ∀ z : Fin T → Fin (Fintype.card G),
        ν {x | (fun j => f_all j (x j)) = z} =
          ENNReal.ofReal (probProdPi (fun j : Fin T => (Λ j).measure (ρ ⊗ᴹ^ Q.batchSize j.val)) z : ℝ) :=
      fun z => nonadaptive_prefix_pushforward_eq Q (AdaptiveBatchProtocol.iidSupply ρ) T hN_all f_all hf_all z
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => prob_nonneg _ _),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun z _ => prob_nonneg _ _)]
    rfl
  -- Step 4: Per-`i` tangent approximation bound + DPI + `kl_prodPi` + `singlePauli_kl_sum_le`!
  have hper_i : ∀ i : Fin m,
      binaryKLTangent p₀ q₀
        ((P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)) (capEv i)).toReal)
        ((P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)) (capEv i)).toReal) ≤
      klDiv (πP i) (πM i) + 2 * L_tan * η₁ := by
    intro i
    have hP_T : (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)) (capEvT T i)).toReal =
        (νP i (A_set i)).toReal := by
      have hm : (νP i) (A_set i) = P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i))
          (projPrefix (Ω := P.Ω) T ⁻¹' A_set i) :=
        Measure.map_apply (measurable_projPrefix (Ω := P.Ω) T) (hA_meas i)
      rw [hm, hA_pre i]
    have hM_T : (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)) (capEvT T i)).toReal =
        (νM i (A_set i)).toReal := by
      have hm : (νM i) (A_set i) = P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i))
          (projPrefix (Ω := P.Ω) T ⁻¹' A_set i) :=
        Measure.map_apply (measurable_projPrefix (Ω := P.Ω) T) (hA_meas i)
      rw [hm, hA_pre i]
    have hP_sd : |(νP i (A_set i)).toReal - (νP i (R_all i)).toReal| ≤ η₁ := by
      have hle_sum : νP i (symmDiff (A_set i) (R_all i)) ≤ μ_sum (symmDiff (A_set i) (R_all i)) := by
        simp only [μ_sum, Measure.coe_finsetSum, Measure.coe_add, Finset.sum_apply, Pi.add_apply]
        exact le_trans le_self_add (Finset.single_le_sum (f := fun j => νP j _ + νM j _)
          (fun _ _ => zero_le) (Finset.mem_univ i))
      have hlt : νP i (symmDiff (A_set i) (R_all i)) < ENNReal.ofReal η₁ := by
        rw [hR_eq i] at hle_sum ⊢; exact lt_of_le_of_lt hle_sum (hS_i i)
      have h1 : νP i (A_set i) ≤ νP i (R_all i) + νP i (symmDiff (A_set i) (R_all i)) := by
        calc νP i (A_set i) ≤ νP i (R_all i ∪ symmDiff (A_set i) (R_all i)) :=
              measure_mono fun x hx => by by_cases hr : x ∈ R_all i; exact Or.inl hr; exact Or.inr (Or.inl ⟨hx, hr⟩)
          _ ≤ _ := measure_union_le _ _
      have h2 : νP i (R_all i) ≤ νP i (A_set i) + νP i (symmDiff (A_set i) (R_all i)) := by
        calc νP i (R_all i) ≤ νP i (A_set i ∪ symmDiff (A_set i) (R_all i)) :=
              measure_mono fun x hx => by by_cases ha : x ∈ A_set i; exact Or.inl ha; exact Or.inr (Or.inr ⟨hx, ha⟩)
          _ ≤ _ := measure_union_le _ _
      have hsd_r : (νP i (symmDiff (A_set i) (R_all i))).toReal ≤ η₁ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
        rwa [ENNReal.toReal_ofReal hη₁.le] at this
      have h1r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
      have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h2
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1r h2r
      rw [abs_le]; constructor <;> linarith
    have hM_sd : |(νM i (A_set i)).toReal - (νM i (R_all i)).toReal| ≤ η₁ := by
      have hle_sum : νM i (symmDiff (A_set i) (R_all i)) ≤ μ_sum (symmDiff (A_set i) (R_all i)) := by
        simp only [μ_sum, Measure.coe_finsetSum, Measure.coe_add, Finset.sum_apply, Pi.add_apply]
        exact le_trans le_add_self (Finset.single_le_sum (f := fun j => νP j _ + νM j _)
          (fun _ _ => zero_le) (Finset.mem_univ i))
      have hlt : νM i (symmDiff (A_set i) (R_all i)) < ENNReal.ofReal η₁ := by
        rw [hR_eq i] at hle_sum ⊢; exact lt_of_le_of_lt hle_sum (hS_i i)
      have h1 : νM i (A_set i) ≤ νM i (R_all i) + νM i (symmDiff (A_set i) (R_all i)) := by
        calc νM i (A_set i) ≤ νM i (R_all i ∪ symmDiff (A_set i) (R_all i)) :=
              measure_mono fun x hx => by by_cases hr : x ∈ R_all i; exact Or.inl hr; exact Or.inr (Or.inl ⟨hx, hr⟩)
          _ ≤ _ := measure_union_le _ _
      have h2 : νM i (R_all i) ≤ νM i (A_set i) + νM i (symmDiff (A_set i) (R_all i)) := by
        calc νM i (R_all i) ≤ νM i (A_set i ∪ symmDiff (A_set i) (R_all i)) :=
              measure_mono fun x hx => by by_cases ha : x ∈ A_set i; exact Or.inl ha; exact Or.inr (Or.inr ⟨hx, ha⟩)
          _ ≤ _ := measure_union_le _ _
      have hsd_r : (νM i (symmDiff (A_set i) (R_all i))).toReal ≤ η₁ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
        rwa [ENNReal.toReal_ofReal hη₁.le] at this
      have h1r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
      have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h2
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1r h2r
      rw [abs_le]; constructor <;> linarith
    have hcapT_sub : capEvT T i ⊆ (capEv i : Set (Path P.Ω)) := fun ω ⟨h1, h2, h3⟩ =>
      ⟨lt_of_le_of_lt h1 (ENat.natCast_lt_top T), h2, h3⟩
    have hP_diff : |(P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)) (capEv i)).toReal -
        (νP i (R_all i)).toReal| ≤ 2 * η₁ := by
      have hmono := ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono hcapT_sub (μ := P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i))))
      have h1 : |(P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)) (capEv i)).toReal -
          (νP i (A_set i)).toReal| ≤ η₁ := by
        rw [← hP_T, abs_of_nonneg (sub_nonneg.mpr hmono)]; exact (hT_approx i).1
      linarith [abs_sub_le
        (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)) (capEv i)).toReal
        (νP i (A_set i)).toReal (νP i (R_all i)).toReal]
    have hM_diff : |(P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)) (capEv i)).toReal -
        (νM i (R_all i)).toReal| ≤ 2 * η₁ := by
      have hmono := ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono hcapT_sub (μ := P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i))))
      have h1 : |(P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)) (capEv i)).toReal -
          (νM i (A_set i)).toReal| ≤ η₁ := by
        rw [← hM_T, abs_of_nonneg (sub_nonneg.mpr hmono)]; exact (hT_approx i).2
      linarith [abs_sub_le
        (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)) (capEv i)).toReal
        (νM i (A_set i)).toReal (νM i (R_all i)).toReal]
    have hac_π : AbsCont (πP i) (πM i) := by
      intro z h0
      rw [probProdPi_apply, Finset.prod_eq_zero_iff] at h0 ⊢
      rcases h0 with ⟨j, hj, hzero⟩
      exact ⟨j, hj, absCont_measure_of_posDef _ _ _
        (npow_posDef (singlePauliState_posDef m (-(2 * ε)) hv i) _) (z j) hzero⟩
    have hdpi := binary_dpi_kl hac_π (fun z => z ∈ S_all i)
    have hac0 : probEvent (πM i) (fun z => z ∈ S_all i) = 0 →
        probEvent (πP i) (fun z => z ∈ S_all i) = 0 := by
      intro h0
      have hq0 : ∀ z ∈ Finset.univ.filter (fun z => z ∈ S_all i), (πM i z : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp h0
      exact Finset.sum_eq_zero fun z hz => hac_π z (hq0 z hz)
    have hac1 : probEvent (πM i) (fun z => z ∈ S_all i) = 1 →
        probEvent (πP i) (fun z => z ∈ S_all i) = 1 := by
      intro h1
      have hc0 : probEvent (πM i) (fun z => ¬ (z ∈ S_all i)) = 0 := by
        rw [probEvent_compl]; linarith
      have hq0 : ∀ z ∈ Finset.univ.filter (fun z => ¬ (z ∈ S_all i)), (πM i z : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp hc0
      have hp0 : probEvent (πP i) (fun z => ¬ (z ∈ S_all i)) = 0 :=
        Finset.sum_eq_zero fun z hz => hac_π z (hq0 z hz)
      rw [probEvent_compl] at hp0; linarith
    have htan_le := binaryKLTangent_le_binaryKL hp₀ hp₁ hq₀ hq₁
      (probEvent_nonneg _ _) (probEvent_le_one _ _)
      (probEvent_nonneg _ _) (probEvent_le_one _ _) hac0 hac1
    have hlip := binaryKLTangent_sub_le p₀ q₀
      (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)) (capEv i)).toReal
      (P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)) (capEv i)).toReal
      (νP i (R_all i)).toReal (νM i (R_all i)).toReal
    have hlip_bd :
        (|Real.log (p₀ / q₀)| + |Real.log ((1 - p₀) / (1 - q₀))|) *
          |(P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i)) (capEv i)).toReal - (νP i (R_all i)).toReal| +
        (|p₀ / q₀| + |(1 - p₀) / (1 - q₀)|) *
          |(P.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i)) (capEv i)).toReal - (νM i (R_all i)).toReal| ≤
        2 * L_tan * η₁ := by
      have ha1 : 0 ≤ |Real.log (p₀ / q₀)| + |Real.log ((1 - p₀) / (1 - q₀))| := by positivity
      have ha2 : 0 ≤ |p₀ / q₀| + |(1 - p₀) / (1 - q₀)| := by positivity
      have h1 := mul_le_mul_of_nonneg_left hP_diff ha1
      have h2 := mul_le_mul_of_nonneg_left hM_diff ha2
      dsimp only [L_tan]; nlinarith
    have hstep1 := hlip.trans hlip_bd
    have hRP := hR_prob (ρP i) i
    have hRM := hR_prob (ρM i) i
    change (νP i (R_all i)).toReal = probEvent (πP i) (fun z => z ∈ S_all i) at hRP
    change (νM i (R_all i)).toReal = probEvent (πM i) (fun z => z ∈ S_all i) at hRM
    rw [hRP, hRM] at hstep1
    linarith [hstep1, htan_le, hdpi]
  -- Step 5: Sum `klDiv (πP i) (πM i)` via `kl_prodPi` + `singlePauli_kl_sum_le`!
  have hsum_kl : ∑ i : Fin m, klDiv (πP i) (πM i) ≤ 128 * ε ^ 2 * (C : ℝ) := by
    have hprod : ∀ i : Fin m, klDiv (πP i) (πM i) =
        ∑ j : Fin T, klDiv ((Λ j).measure (ρP i ⊗ᴹ^ Q.batchSize j.val))
          ((Λ j).measure (ρM i ⊗ᴹ^ Q.batchSize j.val)) := fun i =>
      kl_prodPi _ _ fun j =>
        absCont_measure_of_posDef _ _ _ (npow_posDef (singlePauliState_posDef m (-(2 * ε)) hv i) _)
    simp_rw [hprod]
    rw [Finset.sum_comm]
    have hper_step : ∀ j : Fin T,
        ∑ i : Fin m, klDiv ((Λ j).measure (ρP i ⊗ᴹ^ Q.batchSize j.val))
          ((Λ j).measure (ρM i ⊗ᴹ^ Q.batchSize j.val)) ≤
        128 * ε ^ 2 * (Q.batchSize j.val : ℝ) := by
      intro j
      set k := Q.batchSize j.val
      have hk2 : k ≤ 2 := Q.batchSize_le j.val
      have hstep := singlePauli_kl_sum_le (m := m) (K := k) hk2 hu hv
        (Or.inr ⟨hv_half, by ring⟩) (Λ j)
      have hksq : (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) := by
        have hk2r : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
        have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have h4 : 4 * (k : ℝ) ^ 2 * (2 * ε - -(2 * ε)) ^ 2 ≤ 128 * ε ^ 2 * (k : ℝ) := by
        have : (2 * ε - -(2 * ε)) ^ 2 = 16 * ε ^ 2 := by ring
        rw [this]; nlinarith [sq_nonneg ε]
      exact hstep.trans h4
    have hsum_k : ∑ j : Fin T, (Q.batchSize j.val : ℝ) = (Q.prefixCopies T : ℝ) := by
      unfold MeasurableNonadaptiveProtocol.prefixCopies
      rw [Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j => (Q.batchSize j : ℝ)) T]
    calc ∑ j : Fin T, ∑ i : Fin m, _
        ≤ ∑ j : Fin T, (128 * ε ^ 2 * (Q.batchSize j.val : ℝ)) := Finset.sum_le_sum fun j _ => hper_step j
      _ = 128 * ε ^ 2 * ∑ j : Fin T, (Q.batchSize j.val : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = 128 * ε ^ 2 * (Q.prefixCopies T : ℝ) := by rw [hsum_k]
      _ ≤ 128 * ε ^ 2 * (C : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hT_copies) (by positivity)
  have hη_tot : (m : ℝ) * (2 * L_tan * η₁) ≤ η := by
    dsimp only [η₁]
    have hden : (0 : ℝ) < 4 * ((m : ℝ) + 1) * L_tan := by positivity
    rw [show (m : ℝ) * (2 * L_tan * (η / (4 * ((m : ℝ) + 1) * L_tan))) =
        η * (2 * (m : ℝ) * L_tan / (4 * ((m : ℝ) + 1) * L_tan)) by ring]
    have hfrac : 2 * (m : ℝ) * L_tan / (4 * ((m : ℝ) + 1) * L_tan) ≤ 1 := by
      rw [div_le_one hden]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  calc ∑ i : Fin m, _
      ≤ ∑ i : Fin m, (klDiv (πP i) (πM i) + 2 * L_tan * η₁) := Finset.sum_le_sum fun i _ => hper_i i
    _ = (∑ i : Fin m, klDiv (πP i) (πM i)) + (m : ℝ) * (2 * L_tan * η₁) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 128 * ε ^ 2 * (C : ℝ) + η := add_le_add hsum_kl hη_tot

/-- **Private-Randomized Nonadaptive Pairs Lower Bound on Anticommuting Paulis (`MixNonadaptiveSchedule`):**
    For `m ≥ 1`, `0 < ε ≤ 1/4`, `0 < δ ≤ 1/3`, EVERY private-randomized nonadaptive pair schedule
    `M : MixNonadaptiveSchedule (QubitVec ((m + 1) / 2)) (Fin m → ℝ) 2` over an ARBITRARY seed
    probability space `(Ξ, ℱ_Ξ, ν)` (where individual seeds need NOT succeed!) satisfying
    `1 - δ ≤ M.eventProb (iidSupply ρ) (pauliEstSuccess (blockPauli m) ε ρ)` on all states `ρ`
    requires `Ω(m ε⁻² paperLog (1 / δ))` mixture expected copies on some state `ρ`! -/
theorem anticomm_mix_nonadaptive_pairs_lb (m : ℕ) (hm : 1 ≤ m) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (M : MixNonadaptiveSchedule (QubitVec ((m + 1) / 2)) (Fin m → ℝ) 2)
    (_hterm : ∀ ρ : MState (QubitVec ((m + 1) / 2)), M.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ))
    (hfin : ∀ ρ : MState (QubitVec ((m + 1) / 2)), M.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ))
    (hsucc : ∀ ρ : MState (QubitVec ((m + 1) / 2)),
      1 - δ ≤ M.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
        {v | pauliEstSuccess (blockPauli m) ε ρ v}) :
    ∃ ρ : MState (QubitVec ((m + 1) / 2)),
      (1 / (10 ^ 6 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ M.expectedCopies ρ := by
  let q := (m + 1) / 2
  let P := blockPauli m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_ge : (1 / 2 : ℝ) * paperLog (1 / δ) ≤ Real.log (1 / δ) :=
    half_paperLog_le_log (by rw [le_div_iff₀ hδ0]; linarith)
  have hε2_eq : 1 / ε ^ 2 = ε ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
  have hε2_pos : 0 < ε ^ (-2 : ℤ) := by rw [← hε2_eq]; positivity
  have hp_pos : 0 < paperLog (1 / δ) := paperLog_pos _
  have hu : |2 * ε| ≤ 3 / 4 := by rw [abs_of_pos (by positivity)]; linarith
  have hv : |-(2 * ε)| ≤ 3 / 4 := by rw [abs_neg, abs_of_pos (by positivity)]; linarith
  let ρP : Fin m → MState (QubitVec q) := fun i => singlePauliState m (2 * ε) hu i
  let ρM : Fin m → MState (QubitVec q) := fun i => singlePauliState m (-(2 * ε)) hv i
  set N_target : ℝ := (1 / (10 ^ 6 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ)
  have hN_pos : 0 < N_target := by positivity
  by_contra hall
  push Not at hall
  -- Truncate at global copy budget `C = ⌊8 * N_target⌋₊`.
  let C : ℕ := Nat.floor (8 * N_target)
  have hC_le : (C : ℝ) ≤ 8 * N_target := Nat.floor_le (by positivity)
  have hC1_gt : 8 * N_target < (C : ℝ) + 1 := Nat.lt_floor_add_one (8 * N_target)
  let Ei : Fin m → Set (Fin m → ℝ) := fun i => {v | pauliEstSuccess P ε (ρP i) v}
  have hEi_meas : ∀ i, MeasurableSet (Ei i) := fun i => measurableSet_pauliEstSuccess P ε (ρP i)
  let aFn (i : Fin m) (ξ : M.Ξ) : ℝ :=
    ((M.sched ξ).toAdaptive.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i))
      {ω | (M.sched ξ).toAdaptive.stoppingTime ω < ⊤ ∧
           (M.sched ξ).toAdaptive.totalCopies ω ≤ (C : ENNReal) ∧
           (M.sched ξ).toAdaptive.stoppedOut ω ∈ Ei i}).toReal
  let bFn (i : Fin m) (ξ : M.Ξ) : ℝ :=
    ((M.sched ξ).toAdaptive.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i))
      {ω | (M.sched ξ).toAdaptive.stoppingTime ω < ⊤ ∧
           (M.sched ξ).toAdaptive.totalCopies ω ≤ (C : ENNReal) ∧
           (M.sched ξ).toAdaptive.stoppedOut ω ∈ Ei i}).toReal
  have ha_meas : ∀ i, Measurable (aFn i) := fun i =>
    M.measurable_truncProb (AdaptiveBatchProtocol.iidSupply (ρP i)) (Ei i) (hEi_meas i) C
  have hb_meas : ∀ i, Measurable (bFn i) := fun i =>
    M.measurable_truncProb (AdaptiveBatchProtocol.iidSupply (ρM i)) (Ei i) (hEi_meas i) C
  have ha_bd : ∀ i ξ, 0 ≤ aFn i ξ ∧ aFn i ξ ≤ 1 := fun i ξ =>
    ⟨ENNReal.toReal_nonneg, by
      have hle : (M.sched ξ).toAdaptive.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρP i))
          {ω | (M.sched ξ).toAdaptive.stoppingTime ω < ⊤ ∧
               (M.sched ξ).toAdaptive.totalCopies ω ≤ (C : ENNReal) ∧
               (M.sched ξ).toAdaptive.stoppedOut ω ∈ Ei i} ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      simpa [aFn] using ENNReal.toReal_mono ENNReal.one_ne_top hle⟩
  have hb_bd : ∀ i ξ, 0 ≤ bFn i ξ ∧ bFn i ξ ≤ 1 := fun i ξ =>
    ⟨ENNReal.toReal_nonneg, by
      have hle : (M.sched ξ).toAdaptive.pathMeasure (AdaptiveBatchProtocol.iidSupply (ρM i))
          {ω | (M.sched ξ).toAdaptive.stoppingTime ω < ⊤ ∧
               (M.sched ξ).toAdaptive.totalCopies ω ≤ (C : ENNReal) ∧
               (M.sched ξ).toAdaptive.stoppedOut ω ∈ Ei i} ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      simpa [bFn] using ENNReal.toReal_mono ENNReal.one_ne_top hle⟩
  have ha_int : ∀ i, Integrable (aFn i) M.seedMeasure := fun i =>
    Integrable.of_bound (ha_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ha_bd i ξ).1]; exact (ha_bd i ξ).2)
  have hb_int : ∀ i, Integrable (bFn i) M.seedMeasure := fun i =>
    Integrable.of_bound (hb_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb_bd i ξ).1]; exact (hb_bd i ξ).2)
  -- Fixed interior reference point `(p₀, q₀) = (1 - δ - 1/8, δ) ∈ (0, 1)²` with `q₀ < p₀`!
  let p₀ : ℝ := 1 - δ - 1 / 8
  let q₀ : ℝ := δ
  have hp₀ : 0 < p₀ := by dsimp only [p₀]; linarith
  have hp₁ : p₀ < 1 := by dsimp only [p₀]; linarith
  have hq₀ : 0 < q₀ := hδ0
  have hq₁ : q₀ < 1 := by dsimp only [q₀]; linarith
  have hqp : q₀ < p₀ := by dsimp only [p₀, q₀]; linarith
  -- (1) Integrate `fixed_nonadaptive_pairs_tangent_sum_le` over `ξ ~ M.seedMeasure`!
  have hpt_le : ∀ ξ : M.Ξ,
      ∑ i : Fin m, binaryKLTangent p₀ q₀ (aFn i ξ) (bFn i ξ) ≤ 128 * ε ^ 2 * (C : ℝ) :=
    fun ξ => fixed_nonadaptive_pairs_tangent_sum_le hε0 hε1 hp₀ hp₁ hq₀ hq₁ (M.sched ξ) C Ei hEi_meas
  have htan_lin : ∀ p q : ℝ, binaryKLTangent p₀ q₀ p q =
      (Real.log (p₀ / q₀) - Real.log ((1 - p₀) / (1 - q₀))) * p +
      ((1 - p₀) / (1 - q₀) - p₀ / q₀) * q +
      (Real.log ((1 - p₀) / (1 - q₀)) - (1 - p₀) / (1 - q₀) + 1) := fun p q => by
    unfold binaryKLTangent; ring
  have htan_int : ∀ i : Fin m, Integrable (fun ξ => binaryKLTangent p₀ q₀ (aFn i ξ) (bFn i ξ)) M.seedMeasure := by
    intro i
    simp_rw [htan_lin]
    exact (((ha_int i).const_mul _).add ((hb_int i).const_mul _)).add (integrable_const _)
  have htan_avg : ∀ i : Fin m,
      ∫ ξ, binaryKLTangent p₀ q₀ (aFn i ξ) (bFn i ξ) ∂M.seedMeasure =
        binaryKLTangent p₀ q₀ (∫ ξ, aFn i ξ ∂M.seedMeasure) (∫ ξ, bFn i ξ ∂M.seedMeasure) := by
    intro i
    simp_rw [htan_lin]
    have h12 : Integrable (fun ξ =>
        (Real.log (p₀ / q₀) - Real.log ((1 - p₀) / (1 - q₀))) * aFn i ξ +
        ((1 - p₀) / (1 - q₀) - p₀ / q₀) * bFn i ξ) M.seedMeasure :=
      ((ha_int i).const_mul _).add ((hb_int i).const_mul _)
    rw [integral_add h12 (integrable_const _),
      integral_add ((ha_int i).const_mul _) ((hb_int i).const_mul _),
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_mul]
  have hint_upper :
      ∑ i : Fin m, binaryKLTangent p₀ q₀ (∫ ξ, aFn i ξ ∂M.seedMeasure) (∫ ξ, bFn i ξ ∂M.seedMeasure) ≤
        128 * ε ^ 2 * (C : ℝ) := by
    simp_rw [← htan_avg]
    rw [← integral_finsetSum _ fun i _ => htan_int i]
    calc ∫ ξ, ∑ i : Fin m, binaryKLTangent p₀ q₀ (aFn i ξ) (bFn i ξ) ∂M.seedMeasure
        ≤ ∫ _ : M.Ξ, (128 * ε ^ 2 * (C : ℝ)) ∂M.seedMeasure :=
          integral_mono (integrable_finsetSum _ fun i _ => htan_int i) (integrable_const _) hpt_le
      _ = 128 * ε ^ 2 * (C : ℝ) := by
          rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  -- (2) Lower bound `∫ ξ, aFn i ξ ∂ν ≥ p₀ = 1 - δ - 1/8` via Markov on `totalCopies`!
  have ha_avg_ge : ∀ i : Fin m, p₀ ≤ ∫ ξ, aFn i ξ ∂M.seedMeasure := by
    intro i
    let Si := AdaptiveBatchProtocol.iidSupply (B := 2) (ρP i)
    have hae_fin : ∀ᵐ ξ ∂M.seedMeasure, (M.sched ξ).toAdaptive.expectedCopiesENN Si < ⊤ :=
      ae_lt_top (M.measurable_expectedCopies Si) (hfin (ρP i))
    have hmark_ae : ∀ᵐ ξ ∂M.seedMeasure,
        ((M.sched ξ).toAdaptive.eventProb Si (Ei i)) - aFn i ξ ≤
          ((M.sched ξ).toAdaptive.expectedCopiesENN Si).toReal / ((C : ℝ) + 1) := by
      filter_upwards [hae_fin] with ξ hξ_fin
      let Pξ := (M.sched ξ).toAdaptive
      let μξ := Pξ.pathMeasure Si
      let Efull : Set (Path Pξ.Ω) := {ω | Pξ.stoppingTime ω < ⊤ ∧ Pξ.stoppedOut ω ∈ Ei i}
      let Ecap : Set (Path Pξ.Ω) :=
        {ω | Pξ.stoppingTime ω < ⊤ ∧ Pξ.totalCopies ω ≤ (C : ENNReal) ∧ Pξ.stoppedOut ω ∈ Ei i}
      let Eover : Set (Path Pξ.Ω) := {ω | ¬ (Pξ.totalCopies ω ≤ (C : ENNReal))}
      have hsub : Efull ⊆ Ecap ∪ Eover := fun ω ⟨h1, h2⟩ => by
        by_cases hc : Pξ.totalCopies ω ≤ (C : ENNReal)
        · exact Or.inl ⟨h1, hc, h2⟩
        · exact Or.inr hc
      have hle_union : μξ Efull ≤ μξ Ecap + μξ Eover :=
        (measure_mono hsub).trans (measure_union_le _ _)
      have hmark_enn : ((C + 1 : ℕ) : ENNReal) * μξ Eover ≤ Pξ.expectedCopiesENN Si := by
        have htot_meas : Measurable Pξ.totalCopies :=
          Measurable.tsum fun t => measurable_from_top.comp (Pξ.measurable_stepCopies t)
        have hEover_meas : MeasurableSet Eover := (htot_meas measurableSet_Iic).compl
        rw [← lintegral_indicator_const hEover_meas]
        unfold MeasurableAdaptiveProtocol.expectedCopiesENN
        refine lintegral_mono fun ω => ?_
        by_cases ho : ω ∈ Eover
        · rw [Set.indicator_of_mem ho]
          have hgt : (C : ENNReal) < Pξ.totalCopies ω := not_le.mp ho
          rw [Pξ.totalCopies_eq_iSup_copiesBefore] at hgt ⊢
          rcases lt_iSup_iff.mp hgt with ⟨T, hT⟩
          have hT_ge : C + 1 ≤ Pξ.copiesBefore T ω := by
            have : C < Pξ.copiesBefore T ω := Nat.cast_lt.mp hT
            omega
          exact (Nat.cast_le.mpr hT_ge).trans
            (le_iSup (fun T' : ℕ => (Pξ.copiesBefore T' ω : ENNReal)) T)
        · rw [Set.indicator_of_notMem ho]; exact bot_le
      have hmark_r : ((C : ℝ) + 1) * (μξ Eover).toReal ≤ (Pξ.expectedCopiesENN Si).toReal := by
        have h1 := ENNReal.toReal_mono hξ_fin.ne hmark_enn
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at h1
        exact h1
      have hover_le : (μξ Eover).toReal ≤ (Pξ.expectedCopiesENN Si).toReal / ((C : ℝ) + 1) :=
        (le_div_iff₀' (by positivity : (0 : ℝ) < (C : ℝ) + 1)).mpr hmark_r
      have hfull_le : (μξ Efull).toReal ≤ (μξ Ecap).toReal + (μξ Eover).toReal := by
        have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μξ Ecap, measure_ne_top μξ Eover⟩) hle_union
        rwa [ENNReal.toReal_add (measure_ne_top μξ Ecap) (measure_ne_top μξ Eover)] at h1
      change (μξ Efull).toReal - (μξ Ecap).toReal ≤ _
      linarith
    have hev_int : Integrable (fun ξ => (M.sched ξ).toAdaptive.eventProb Si (Ei i)) M.seedMeasure :=
      Integrable.of_bound (M.measurable_eventProb Si (Ei i) (hEi_meas i)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ξ => by
          rw [Real.norm_eq_abs, abs_of_nonneg ((M.sched ξ).toAdaptive.eventProb_nonneg Si (Ei i))]
          exact (M.sched ξ).toAdaptive.eventProb_le_one Si (Ei i))
    have hcop_int : Integrable (fun ξ => ((M.sched ξ).toAdaptive.expectedCopiesENN Si).toReal) M.seedMeasure :=
      integrable_toReal_of_lintegral_ne_top (M.measurable_expectedCopies Si).aemeasurable (hfin (ρP i))
    have hint_diff := integral_mono_ae (hev_int.sub (ha_int i)) (hcop_int.div_const _) hmark_ae
    simp only [Pi.sub_apply] at hint_diff
    rw [integral_sub hev_int (ha_int i), integral_div,
      integral_toReal (M.measurable_expectedCopies Si).aemeasurable hae_fin] at hint_diff
    have hN_lt : M.expectedCopies (ρP i) < N_target := hall (ρP i)
    have hdiv_lt : (∫⁻ ξ, (M.sched ξ).toAdaptive.expectedCopiesENN Si ∂M.seedMeasure).toReal / ((C : ℝ) + 1) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (C : ℝ) + 1)]
      change M.expectedCopies (ρP i) ≤ _ at *
      linarith [hN_lt, hC1_gt]
    have hs_ge : 1 - δ ≤ ∫ ξ, (M.sched ξ).toAdaptive.eventProb Si (Ei i) ∂M.seedMeasure := hsucc (ρP i)
    dsimp only [p₀]
    linarith [hint_diff, hdiv_lt, hs_ge]
  -- (3) Upper bound `∫ ξ, bFn i ξ ∂ν ≤ δ = q₀` via disjointness of `pauliEstSuccess` on `ρP i` and `ρM i`!
  have hb_avg_le : ∀ i : Fin m, ∫ ξ, bFn i ξ ∂M.seedMeasure ≤ q₀ := by
    intro i
    let SiM := AdaptiveBatchProtocol.iidSupply (B := 2) (ρM i)
    let EiM : Set (Fin m → ℝ) := {v | pauliEstSuccess P ε (ρM i) v}
    have hdisj : Disjoint (Ei i) EiM := by
      rw [Set.disjoint_left]; intro v h1 h2
      have h1i := h1 i; have h2i := h2 i
      have hexpP : (ρP i).exp_val (pauliHerm (P i)) = 2 * ε := by
        dsimp only [ρP, P]; rw [singlePauliState_exp_val]; simp
      have hexpM : (ρM i).exp_val (pauliHerm (P i)) = -(2 * ε) := by
        dsimp only [ρM, P]; rw [singlePauliState_exp_val]; simp
      rw [hexpP] at h1i; rw [hexpM] at h2i
      rw [abs_le] at h1i h2i; linarith
    have hpt : ∀ ξ : M.Ξ, bFn i ξ ≤ 1 - (M.sched ξ).toAdaptive.eventProb SiM EiM := by
      intro ξ
      let Pξ := (M.sched ξ).toAdaptive
      let μξ := Pξ.pathMeasure SiM
      let S1 : Set (Path Pξ.Ω) :=
        {ω | Pξ.stoppingTime ω < ⊤ ∧ Pξ.totalCopies ω ≤ (C : ENNReal) ∧ Pξ.stoppedOut ω ∈ Ei i}
      let S2 : Set (Path Pξ.Ω) :=
        {ω | Pξ.stoppingTime ω < ⊤ ∧ Pξ.stoppedOut ω ∈ EiM}
      have hS2_meas : MeasurableSet S2 := by
        change MeasurableSet {ω : Path Pξ.Ω | Pξ.stoppingTime ω < ⊤ ∧ Pξ.stoppedOut ω ∈ EiM}
        rw [Pξ.eventSet_eq_iUnion]
        exact MeasurableSet.iUnion fun T => Pξ.measurableSet_event_le T (measurableSet_pauliEstSuccess P ε (ρM i))
      have hdisj_S : Disjoint S1 S2 := by
        rw [Set.disjoint_left]; intro ω h1 h2
        exact Set.disjoint_left.mp hdisj h1.2.2 h2.2
      have hle1 : μξ S1 + μξ S2 ≤ 1 := by
        rw [← measure_union hdisj_S hS2_meas]
        exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      have hle1_r := ENNReal.toReal_mono ENNReal.one_ne_top hle1
      rw [ENNReal.toReal_add (measure_ne_top μξ S1) (measure_ne_top μξ S2), ENNReal.toReal_one] at hle1_r
      change (μξ S1).toReal ≤ 1 - (μξ S2).toReal
      linarith
    have hevM_int : Integrable (fun ξ => (M.sched ξ).toAdaptive.eventProb SiM EiM) M.seedMeasure :=
      Integrable.of_bound (M.measurable_eventProb SiM EiM (measurableSet_pauliEstSuccess P ε (ρM i))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ξ => by
          rw [Real.norm_eq_abs, abs_of_nonneg ((M.sched ξ).toAdaptive.eventProb_nonneg SiM EiM)]
          exact (M.sched ξ).toAdaptive.eventProb_le_one SiM EiM)
    have hint := integral_mono (hb_int i) ((integrable_const 1).sub hevM_int) hpt
    simp only [Pi.sub_apply] at hint
    rw [integral_sub (integrable_const 1) hevM_int, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at hint
    have hsM : 1 - δ ≤ ∫ ξ, (M.sched ξ).toAdaptive.eventProb SiM EiM ∂M.seedMeasure := hsucc (ρM i)
    dsimp only [q₀]; linarith
  -- (4) Combine monotonicity of `binaryKLTangent` + `binaryKL_ge_of_gap` for contradiction!
  have hper_lb : ∀ i : Fin m, (1 / 216 : ℝ) * Real.log (1 / δ) ≤
      binaryKLTangent p₀ q₀ (∫ ξ, aFn i ξ ∂M.seedMeasure) (∫ ξ, bFn i ξ ∂M.seedMeasure) := by
    intro i
    have hmono := binaryKLTangent_mono hp₀ hp₁ hq₀ hq₁ hqp (ha_avg_ge i) (hb_avg_le i)
    rw [binaryKLTangent_self hp₀ hp₁ hq₀ hq₁] at hmono
    have hbin := binaryKL_ge_of_gap (a := p₀) (b := q₀) (b₀ := δ)
      hp₀.le hp₁.le hq₀ le_rfl (by linarith) (by dsimp only [p₀, q₀]; linarith)
    exact hbin.trans hmono
  have hsum_lb : (m : ℝ) * ((1 / 216 : ℝ) * Real.log (1 / δ)) ≤ 128 * ε ^ 2 * (C : ℝ) := by
    calc (m : ℝ) * ((1 / 216 : ℝ) * Real.log (1 / δ))
        = ∑ _i : Fin m, ((1 / 216 : ℝ) * Real.log (1 / δ)) := by simp
      _ ≤ ∑ i : Fin m, binaryKLTangent p₀ q₀ (∫ ξ, aFn i ξ ∂M.seedMeasure) (∫ ξ, bFn i ξ ∂M.seedMeasure) :=
          Finset.sum_le_sum fun i _ => hper_lb i
      _ ≤ 128 * ε ^ 2 * (C : ℝ) := hint_upper
  have h1 : (1 / 432 : ℝ) * (m : ℝ) * paperLog (1 / δ) ≤
      (m : ℝ) * ((1 / 216 : ℝ) * Real.log (1 / δ)) := by
    have := mul_le_mul_of_nonneg_left hlog_ge (show (0 : ℝ) ≤ (m : ℝ) * (1 / 216 : ℝ) by positivity)
    linarith
  have h2 : 128 * ε ^ 2 * (C : ℝ) ≤ (1024 / (10 ^ 6 : ℝ)) * (m : ℝ) * paperLog (1 / δ) := by
    calc 128 * ε ^ 2 * (C : ℝ) ≤ 128 * ε ^ 2 * (8 * N_target) :=
          mul_le_mul_of_nonneg_left hC_le (by positivity)
      _ = (1024 / (10 ^ 6 : ℝ)) * (m : ℝ) * paperLog (1 / δ) := by
          dsimp only [N_target]; rw [← hε2_eq]; field_simp [hε0.ne']
          ring
  have hmp : 0 < (m : ℝ) * paperLog (1 / δ) := mul_pos hm_pos hp_pos
  nlinarith

/-! ### Regression Test 2: Private Randomized Nonadaptive Schedule (`mixNonadaptive_seed_regression`) -/

/-- Three orthogonal 2-qubit basis kets `|00⟩, |01⟩, |10⟩` (indexed by `Fin 3`). -/
private def regBasisVec (k : Fin 3) : QubitVec 2 :=
  fun i => if i = 0 then (if k.val ≥ 2 then 1 else 0) else (if k.val % 2 = 1 then 1 else 0)

private lemma regBasisVec_inj : Function.Injective regBasisVec := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first
  | rfl
  | (exfalso; have h0 := congrFun hab 0; have h1 := congrFun hab 1; simp [regBasisVec] at h0 h1)

private def regBasisState (k : Fin 3) : MState (QubitVec 2) :=
  MState.ofClassical (ProbDistribution.constant (regBasisVec k))

private def regDecode (ξ : Fin 3) (x : QubitVec 2) : Fin 3 :=
  let raw : Fin 3 :=
    if x = regBasisVec 0 then 0
    else if x = regBasisVec 1 then 1
    else 2
  if raw = ξ then Fin.mk ((ξ.val + 1) % 3) (Nat.mod_lt _ (by norm_num)) else raw

private def regSeedSchedule (ξ : Fin 3) : MeasurableNonadaptiveProtocol (QubitVec 2) (Fin 3) 2 where
  Ω := fun _ => QubitVec 2
  instMeas := fun _ => inferInstance
  defaultOut := 0
  batchSize := fun _ => 1
  batchSize_le := fun _ => by norm_num
  povm := fun _ => MeasurablePOVM.ofFintype
    (povmSingleCopy (compBasisPOVM (QubitVec 2)))
  shouldHalt := fun t _ => match t with | 0 => false | _ + 1 => true
  measurable_shouldHalt := fun t => by
    have := instDiscreteHist (QubitVec 2) t; exact Measurable.of_discrete
  haltOut := fun t h => match t with
    | 0 => 0
    | _ + 1 => regDecode ξ (h ⟨1, Finset.mem_Iic.mpr (by omega)⟩)
  measurable_haltOut := fun t => by
    have := instDiscreteHist (QubitVec 2) t; exact Measurable.of_discrete

private def regUniformFin3 : Measure (Fin 3) :=
  (1 / 3 : ENNReal) • Measure.count

private lemma regUniformFin3_prob : IsProbabilityMeasure regUniformFin3 := by
  constructor
  simp only [regUniformFin3, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [one_div]
  change (3 : ENNReal)⁻¹ * 3 = 1
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

/-- Concrete private-randomized nonadaptive schedule over `(Fin 3, Unif)`: every seed measures
    1 copy in the computational basis and deliberately sabotages state `ξ`! -/
def regMixNonadaptive : MixNonadaptiveSchedule (QubitVec 2) (Fin 3) 2 where
  Ξ := Fin 3
  instMeasΞ := inferInstance
  seedMeasure := regUniformFin3
  instProbSeed := regUniformFin3_prob
  sched := regSeedSchedule
  measurable_eventProb := fun _ _ _ => Measurable.of_discrete
  measurable_expectedCopies := fun _ => Measurable.of_discrete
  measurable_truncProb := fun _ _ _ _ => Measurable.of_discrete

/-- **Regression Test 2 (`mixNonadaptive_seed_regression`, Item 12 Check):**
    On the 3 orthogonal 2-qubit states `regBasisState k` (`k : Fin 3`):
    1. Every individual seed `ξ : Fin 3` FAILS completely (`eventProb = 0`) on `regBasisState ξ`!
    2. Yet the private-randomized mixture `regMixNonadaptive` achieves EXACT success probability
       `2 / 3` (`≥ 1 - 1/3`) on EVERY state `regBasisState k`, terminates a.s., and uses exact
       expected copies `= 1`!
    This proves why seed-by-seed reduction to deterministic nonadaptive schedules is invalid and
    why KL averaging over `(Ξ, ν)` is strictly necessary. -/
theorem mixNonadaptive_seed_regression :
    (∀ ξ : Fin 3,
      (regMixNonadaptive.sched ξ).toAdaptive.eventProb
        (AdaptiveBatchProtocol.iidSupply (regBasisState ξ)) {ξ} = 0) ∧
    (∀ k : Fin 3,
      regMixNonadaptive.terminatesAS (AdaptiveBatchProtocol.iidSupply (regBasisState k)) ∧
      regMixNonadaptive.eventProb (AdaptiveBatchProtocol.iidSupply (regBasisState k)) {k} = 2 / 3 ∧
      regMixNonadaptive.expectedCopies (regBasisState k) = 1) := by
  have hborn : ∀ (k x : Fin 3),
      (MeasurablePOVM.ofFintype (povmSingleCopy (compBasisPOVM (QubitVec 2)))).bornMeasure
        (regBasisState k ⊗ᴹ^ 1) {regBasisVec x} = if x = k then 1 else 0 := by
    intro k x
    rw [MeasurablePOVM.bornMeasure_apply _ _ (MeasurableSet.singleton _)]
    have hval : (regBasisState k ⊗ᴹ^ 1).exp_val
        ((MeasurablePOVM.ofFintype (povmSingleCopy (compBasisPOVM (QubitVec 2)))).effect {regBasisVec x}) =
        if x = k then (1 : ℝ) else 0 := by
      have heff : (MeasurablePOVM.ofFintype (povmSingleCopy (compBasisPOVM (QubitVec 2)))).effect {regBasisVec x} =
          (povmSingleCopy (compBasisPOVM (QubitVec 2))).mats (regBasisVec x) := by
        unfold MeasurablePOVM.ofFintype; classical simp
      rw [heff, MState.exp_val, real_inner_comm]
      have hmeas := congrArg (fun p => (p (regBasisVec x) : ℝ))
        (povmSingleCopy_measure (compBasisPOVM (QubitVec 2)) (regBasisState k))
      change ((povmSingleCopy (compBasisPOVM (QubitVec 2))).measure (regBasisState k ⊗ᴹ^ 1) (regBasisVec x) : ℝ) = _
      rw [hmeas]
      change inner ℝ ((compBasisPOVM (QubitVec 2)).mats (regBasisVec x)) (regBasisState k).M = _
      rw [HermitianMat.inner_eq_re_trace]
      change Complex.re (((compBasisPOVM (QubitVec 2)).mats (regBasisVec x)).mat * (regBasisState k).m).trace = _
      have htr : (((compBasisPOVM (QubitVec 2)).mats (regBasisVec x)).mat * (regBasisState k).m).trace =
          if x = k then (1 : ℂ) else 0 := by
        have hmat : ((compBasisPOVM (QubitVec 2)).mats (regBasisVec x)).mat =
            Matrix.single (regBasisVec x) (regBasisVec x) (1 : ℂ) := rfl
        rw [hmat]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, regBasisState, MState.m,
          MState.coe_ofClassical, HermitianMat.diagonal, Matrix.single]
        rw [Finset.sum_eq_single (regBasisVec x)]
        · rw [Finset.sum_eq_single (regBasisVec x)]
          · simp only [Matrix.of_apply, and_self, ↓reduceIte, one_mul]
            by_cases hxk : x = k
            · subst hxk; simp [ProbDistribution.constant]
            · have hne : regBasisVec k ≠ regBasisVec x := fun h => hxk (regBasisVec_inj h).symm
              simp [ProbDistribution.constant, hne, hxk]
          · intro y _ hy
            simp [Matrix.of_apply, hy.symm]
          · simp
        · intro y _ hy
          refine Finset.sum_eq_zero fun z _ => ?_
          simp [Matrix.of_apply, hy.symm]
        · simp
      rw [htr]; split_ifs <;> simp
    rw [hval]; split_ifs <;> simp
  have hseed_ev : ∀ (ξ k : Fin 3),
      (regSeedSchedule ξ).toAdaptive.terminatesAS (AdaptiveBatchProtocol.iidSupply (regBasisState k)) ∧
      (regSeedSchedule ξ).toAdaptive.eventProb (AdaptiveBatchProtocol.iidSupply (regBasisState k)) {k} =
        (if k = ξ then (0 : ℝ) else 1) ∧
      (regSeedSchedule ξ).toAdaptive.expectedCopiesENN (AdaptiveBatchProtocol.iidSupply (regBasisState k)) = 1 := by
    intro ξ k
    let P := (regSeedSchedule ξ).toAdaptive
    let S := AdaptiveBatchProtocol.iidSupply (B := 2) (regBasisState k)
    have hstop1 : ∀ ω : Path P.Ω, P.stoppingTime ω = ((1 : ℕ) : ℕ∞) := by
      intro ω
      rw [P.stoppingTime_eq_coe_iff 1 ω]
      unfold MeasurableAdaptiveProtocol.haltsAt
      simp [P, MeasurableNonadaptiveProtocol.toAdaptive, regSeedSchedule]
    have hterm : P.terminatesAS S := by
      unfold MeasurableAdaptiveProtocol.terminatesAS
      have : {ω : Path P.Ω | P.stoppingTime ω < ⊤} = Set.univ := by
        ext ω; simp [hstop1 ω]
      rw [this, measure_univ]
    have hcopies : P.expectedCopiesENN S = 1 := by
      unfold MeasurableAdaptiveProtocol.expectedCopiesENN
      have htot1 : ∀ ω : Path P.Ω, P.totalCopies ω = 1 := by
        intro ω
        rw [P.totalCopies_eq_iSup_copiesBefore]
        have hstep : ∀ s : ℕ, P.stepCopies s ω = if s = 0 then 1 else 0 := by
          intro s; unfold MeasurableAdaptiveProtocol.stepCopies
          cases s with
          | zero => simp [P, MeasurableNonadaptiveProtocol.toAdaptive, regSeedSchedule]
          | succ s' =>
              have hnot : ¬ (∀ u ∈ Finset.range (s' + 2), P.shouldHalt u (Preorder.frestrictLe u ω) = false) := by
                intro hall
                have := hall 1 (Finset.mem_range.mpr (by omega))
                simp [P, MeasurableNonadaptiveProtocol.toAdaptive, regSeedSchedule] at this
              simp only [hnot, ↓reduceIte, Nat.succ_ne_zero]
        apply le_antisymm
        · refine iSup_le fun T => ?_
          unfold MeasurableAdaptiveProtocol.copiesBefore
          simp_rw [hstep]
          cases T with
          | zero => simp
          | succ T' =>
              rw [Finset.sum_eq_single 0]
              · simp
              · intro b _ hb; simp [hb]
              · simp
        · refine le_trans ?_ (le_iSup (fun T : ℕ => (P.copiesBefore T ω : ENNReal)) 1)
          unfold MeasurableAdaptiveProtocol.copiesBefore; simp [hstep]
      simp_rw [htot1]; simp [measure_univ]
    have hev : P.eventProb S {k} = if k = ξ then 0 else 1 := by
      have hrem := P.remEventProb_zero_sub_le S (MeasurableSet.singleton k) hterm 1
      have htail0 : {ω : Path P.Ω | ¬ (P.stoppingTime ω ≤ ((1 : ℕ) : ℕ∞))} = ∅ := by
        ext ω; simp [hstop1 ω]
      rw [htail0, measure_empty, ENNReal.toReal_zero] at hrem
      have heq_ev : P.eventProb S {k} = (P.remEventProb S {k} 1 0 (rootHist _)).toReal :=
        (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hrem (abs_nonneg _)))).symm
      rw [heq_ev]
      have hrem1 : P.remEventProb S {k} 1 0 (rootHist _) =
          ∫⁻ x : QubitVec 2, (if regDecode ξ x = k then (1 : ENNReal) else 0)
            ∂((MeasurablePOVM.ofFintype (povmSingleCopy (compBasisPOVM (QubitVec 2)))).bornMeasure
              (regBasisState k ⊗ᴹ^ 1)) := by
        simp only [MeasurableAdaptiveProtocol.remEventProb, P, MeasurableNonadaptiveProtocol.toAdaptive,
          regSeedSchedule, Bool.false_eq_true, ↓reduceIte]
        refine lintegral_congr fun x => ?_
        exact ite_congr (by rfl) (fun _ => rfl) (fun _ => rfl)
      rw [hrem1, lintegral_fintype]
      have hpt0 : ∀ x : QubitVec 2, x ≠ regBasisVec k →
          (MeasurablePOVM.ofFintype (povmSingleCopy (compBasisPOVM (QubitVec 2)))).bornMeasure
            (regBasisState k ⊗ᴹ^ 1) {x} = 0 := by
        intro x hne
        rw [MeasurablePOVM.bornMeasure_apply _ _ (MeasurableSet.singleton x)]
        have heff : (MeasurablePOVM.ofFintype (povmSingleCopy (compBasisPOVM (QubitVec 2)))).effect {x} =
            (povmSingleCopy (compBasisPOVM (QubitVec 2))).mats x := by
          unfold MeasurablePOVM.ofFintype; classical simp
        rw [heff, MState.exp_val, real_inner_comm]
        change ENNReal.ofReal ((povmSingleCopy (compBasisPOVM (QubitVec 2))).measure (regBasisState k ⊗ᴹ^ 1) x : ℝ) = 0
        rw [povmSingleCopy_measure]
        have h0 : ((compBasisPOVM (QubitVec 2)).measure (regBasisState k) x : ℝ) = 0 := by
          change inner ℝ ((compBasisPOVM (QubitVec 2)).mats x) (regBasisState k).M = 0
          rw [HermitianMat.inner_eq_re_trace]
          change Complex.re (((compBasisPOVM (QubitVec 2)).mats x).mat * (regBasisState k).m).trace = 0
          have htr : (((compBasisPOVM (QubitVec 2)).mats x).mat * (regBasisState k).m).trace = 0 := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, regBasisState, MState.m,
              MState.coe_ofClassical, HermitianMat.diagonal, compBasisPOVM, mkHerm, Matrix.single]
            refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
            by_cases hyx : y = x <;> by_cases hzx : z = x <;> try simp [Matrix.of_apply, hyx, hzx, Ne.symm]
            subst hyx hzx
            simp [hne.symm]
          rw [htr, Complex.zero_re]
        rw [h0, ENNReal.ofReal_zero]
      rw [Finset.sum_eq_single (regBasisVec k)]
      · rw [hborn k k, ite_eq_left_iff.mpr (fun h => (h rfl).elim), mul_one]
        have hdec : regDecode ξ (regBasisVec k) =
            if k = ξ then Fin.mk ((ξ.val + 1) % 3) (Nat.mod_lt _ (by norm_num)) else k := by
          unfold regDecode
          have hraw : (if regBasisVec k = regBasisVec 0 then (0 : Fin 3)
              else if regBasisVec k = regBasisVec 1 then 1 else 2) = k := by
            fin_cases k
            · simp
            · have h10 : regBasisVec 1 ≠ regBasisVec 0 := fun h => by
                have := regBasisVec_inj h; omega
              simp [h10]
            · have h20 : regBasisVec 2 ≠ regBasisVec 0 := fun h => by
                have := regBasisVec_inj h; omega
              have h21 : regBasisVec 2 ≠ regBasisVec 1 := fun h => by
                have := regBasisVec_inj h; omega
              simp [h20, h21]
          rw [hraw]
        rw [hdec]
        by_cases hkξ : k = ξ
        · subst hkξ
          have hne : (⟨(k.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) ≠ k := by
            intro heq; have hval := congrArg Fin.val heq; simp only at hval; omega
          simp [hne]
        · simp [hkξ]
      · intro x _ hne; rw [hpt0 x hne, mul_zero]
      · simp
    exact ⟨hterm, hev, hcopies⟩
  refine ⟨fun ξ => ?_, fun k => ?_⟩
  · change (regSeedSchedule ξ).toAdaptive.eventProb (AdaptiveBatchProtocol.iidSupply (regBasisState ξ)) {ξ} = 0
    simpa using (hseed_ev ξ ξ).2.1
  · refine ⟨Filter.Eventually.of_forall fun ξ => (hseed_ev ξ k).1, ?_, ?_⟩
    · have := regUniformFin3_prob
      change ∫ ξ : Fin 3, (regSeedSchedule ξ).toAdaptive.eventProb
        (AdaptiveBatchProtocol.iidSupply (regBasisState k)) {k} ∂regUniformFin3 = 2 / 3
      simp_rw [(hseed_ev _ k).2.1]
      rw [integral_fintype Integrable.of_finite]
      simp only [regUniformFin3, Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
        Measure.real_def, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      fin_cases k <;> norm_num [Fin.sum_univ_three]
    · change (∫⁻ ξ : Fin 3, (regSeedSchedule ξ).toAdaptive.expectedCopiesENN
        (AdaptiveBatchProtocol.iidSupply (regBasisState k)) ∂regUniformFin3).toReal = 1
      simp_rw [(hseed_ev _ k).2.2]
      rw [lintegral_const, regUniformFin3_prob.measure_univ, mul_one, ENNReal.toReal_one]

end MixNonadaptiveEngine

/-! ## Section 2.5: Protocol Functors (`mapOut`, `reindex`, `absorbRight`) & `MixAdaptiveProtocol.toMeasurable` Equivalence -/

section ProtocolFunctors

/-- `MeasurablePOVM.reindex` pulls back Born measures via `MState.relabel`. -/
lemma MeasurablePOVM.reindex_bornMeasure {Ω α β : Type} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : MeasurablePOVM Ω α) (e : α ≃ β) (σ : MState β) :
    (M.reindex e).bornMeasure σ = M.bornMeasure (σ.relabel e) := by
  ext A hA
  rw [MeasurablePOVM.bornMeasure_apply _ _ hA, MeasurablePOVM.bornMeasure_apply _ _ hA]
  congr 1
  change σ.exp_val ((M.effect A).reindex e) = (σ.relabel e).exp_val (M.effect A)
  rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  simp only [RCLike.re_to_complex, MState.relabel_M, HermitianMat.mat_reindex,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

private lemma povmAbsorbRightMat_isHermitian {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (E : HermitianMat (d₁ × d₂) ℂ) (σ : MState d₂) :
    (povmAbsorbRightMat E.mat σ).IsHermitian := by
  unfold povmAbsorbRightMat
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    E.H, Matrix.mul_assoc]

/-- Absorb a fixed right tensor-factor state `σ : MState d₂` into a `MeasurablePOVM Ω (d₁ × d₂)`. -/
def MeasurablePOVM.absorbRight {Ω d₁ d₂ : Type} [MeasurableSpace Ω]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (M : MeasurablePOVM Ω (d₁ × d₂)) (σ : MState d₂) : MeasurablePOVM Ω d₁ where
  effect := fun A =>
    mkHerm (povmAbsorbRightMat (M.effect A).mat σ)
      (povmAbsorbRightMat_isHermitian (M.effect A) σ)
  effect_nonneg := fun A hA =>
    HermitianMat.zero_le_iff.mpr
      (povmAbsorbRightMat_posSemidef (HermitianMat.zero_le_iff.mp (M.effect_nonneg A hA)) σ)
  effect_empty := by
    apply HermitianMat.ext
    change povmAbsorbRightMat (M.effect ∅).mat σ = 0
    rw [M.effect_empty]
    simp [povmAbsorbRightMat]
  effect_univ := by
    let Λ1 : POVM (Fin 1) (d₁ × d₂) :=
      { mats := fun _ => 1
        nonneg := fun _ => HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
        normalized := by simp }
    have hnorm := (povmAbsorbRight Λ1 σ).normalized
    rw [Fintype.sum_unique] at hnorm
    apply HermitianMat.ext
    change povmAbsorbRightMat (M.effect Set.univ).mat σ = 1
    rw [M.effect_univ]
    exact congrArg HermitianMat.mat hnorm
  effect_iUnion := fun ρ s hs hdisj => by
    classical
    have hpt : ∀ (A : Set Ω) (hA : MeasurableSet A) (hH : (povmAbsorbRightMat (M.effect A).mat σ).IsHermitian),
        ρ.exp_val (mkHerm (povmAbsorbRightMat (M.effect A).mat σ) hH) =
        (ρ ⊗ᴹ σ).exp_val (M.effect A) := by
      intro A hA hH
      let f : Ω → Fin 2 := fun ω => if ω ∈ A then 0 else 1
      have hf : Measurable f := Measurable.ite hA measurable_const measurable_const
      let Λ2 : POVM (Fin 2) (d₁ × d₂) := M.pushforward f hf
      have h0 : Λ2.mats 0 = M.effect A := by
        dsimp only [Λ2, MeasurablePOVM.pushforward]; congr 1; ext ω; simp [f]
      have hm := congrArg (fun p => (p 0 : ℝ)) (povmAbsorbRight_measure Λ2 σ ρ)
      have hlhs : ((povmAbsorbRight Λ2 σ).measure ρ 0 : ℝ) =
          ρ.exp_val (mkHerm (povmAbsorbRightMat (M.effect A).mat σ) hH) := by
        rw [MState.exp_val, real_inner_comm]
        change inner ℝ ((povmAbsorbRight Λ2 σ).mats 0) ρ.M = _
        congr 1; apply HermitianMat.ext
        change povmAbsorbRightMat (Λ2.mats 0).mat σ = povmAbsorbRightMat (M.effect A).mat σ
        rw [h0]
      have hrhs : (Λ2.measure (ρ ⊗ᴹ σ) 0 : ℝ) = (ρ ⊗ᴹ σ).exp_val (M.effect A) := by
        rw [MState.exp_val, real_inner_comm]
        change inner ℝ (Λ2.mats 0) (ρ ⊗ᴹ σ).M = _
        rw [h0]
      rw [← hlhs, ← hrhs]; exact hm
    have hU : MeasurableSet (⋃ n, s n) := MeasurableSet.iUnion hs
    rw [hpt (⋃ n, s n) hU (povmAbsorbRightMat_isHermitian (M.effect (⋃ n, s n)) σ)]
    have hpt_n : ∀ n : ℕ,
        ρ.exp_val (mkHerm (povmAbsorbRightMat (M.effect (s n)).mat σ)
          (povmAbsorbRightMat_isHermitian (M.effect (s n)) σ)) =
          (ρ ⊗ᴹ σ).exp_val (M.effect (s n)) := fun n =>
      hpt (s n) (hs n) (povmAbsorbRightMat_isHermitian (M.effect (s n)) σ)
    simp_rw [hpt_n]
    exact M.effect_iUnion (ρ ⊗ᴹ σ) s hs hdisj

lemma MeasurablePOVM.absorbRight_bornMeasure {Ω d₁ d₂ : Type} [MeasurableSpace Ω]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (M : MeasurablePOVM Ω (d₁ × d₂)) (σ : MState d₂) (ρ : MState d₁) :
    (M.absorbRight σ).bornMeasure ρ = M.bornMeasure (ρ ⊗ᴹ σ) := by
  classical
  ext A hA
  rw [MeasurablePOVM.bornMeasure_apply _ _ hA, MeasurablePOVM.bornMeasure_apply _ _ hA]
  congr 1
  let f : Ω → Fin 2 := fun ω => if ω ∈ A then 0 else 1
  have hf : Measurable f := Measurable.ite hA measurable_const measurable_const
  let Λ2 : POVM (Fin 2) (d₁ × d₂) := M.pushforward f hf
  have h0 : Λ2.mats 0 = M.effect A := by
    dsimp only [Λ2, MeasurablePOVM.pushforward]; congr 1; ext ω; simp [f]
  have hm := congrArg (fun p => (p 0 : ℝ)) (povmAbsorbRight_measure Λ2 σ ρ)
  have hlhs : ((povmAbsorbRight Λ2 σ).measure ρ 0 : ℝ) = ρ.exp_val ((M.absorbRight σ).effect A) := by
    rw [MState.exp_val, real_inner_comm]
    change inner ℝ ((povmAbsorbRight Λ2 σ).mats 0) ρ.M = _
    congr 1; apply HermitianMat.ext
    change povmAbsorbRightMat (Λ2.mats 0).mat σ = povmAbsorbRightMat (M.effect A).mat σ
    rw [h0]
  have hrhs : (Λ2.measure (ρ ⊗ᴹ σ) 0 : ℝ) = (ρ ⊗ᴹ σ).exp_val (M.effect A) := by
    rw [MState.exp_val, real_inner_comm]
    change inner ℝ (Λ2.mats 0) (ρ ⊗ᴹ σ).M = _
    rw [h0]
  rw [← hlhs, ← hrhs]; exact hm

/-- Relabel `BatchSupply` along a basis equivalence `e : d₁ ≃ d₂`. -/
def batchSupplyRelabel {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {B : ℕ}
    (S : AdaptiveBatchProtocol.BatchSupply d₁ B) (e : d₁ ≃ d₂) :
    AdaptiveBatchProtocol.BatchSupply d₂ B :=
  fun k hk => (S k hk).relabel (Equiv.arrowCongr (Equiv.refl (Fin k)) e.symm)

lemma batchSupplyRelabel_iid {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {B : ℕ}
    (ρ : MState d₁) (e : d₁ ≃ d₂) :
    batchSupplyRelabel (B := B) (AdaptiveBatchProtocol.iidSupply ρ) e =
      AdaptiveBatchProtocol.iidSupply (ρ.relabel e.symm) := by
  funext k hk
  apply MState.ext
  apply HermitianMat.ext
  ext x y
  simp only [batchSupplyRelabel, AdaptiveBatchProtocol.iidSupply, MState.relabel_M,
    MState.npow, MState.piProd, Matrix.piProd, Equiv.arrowCongr, Equiv.symm_symm]
  rfl

/-- Tensor a `BatchSupply d₁ B` with `σ ⊗ᴹ^ k` on the right to form a `BatchSupply (d₁ × d₂) B`. -/
def batchSupplyTensorRight {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {B : ℕ}
    (S : AdaptiveBatchProtocol.BatchSupply d₁ B) (σ : MState d₂) :
    AdaptiveBatchProtocol.BatchSupply (d₁ × d₂) B :=
  fun k hk => ((S k hk) ⊗ᴹ (σ ⊗ᴹ^ k)).relabel (prodFunEquiv k).symm

lemma batchSupplyTensorRight_iid {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {B : ℕ}
    (ρ : MState d₁) (σ : MState d₂) :
    batchSupplyTensorRight (B := B) (AdaptiveBatchProtocol.iidSupply ρ) σ =
      AdaptiveBatchProtocol.iidSupply (ρ ⊗ᴹ σ) := by
  funext k hk
  apply MState.ext
  apply HermitianMat.ext
  ext x y
  change (∏ i : Fin k, ρ.m (x i).1 (y i).1) * (∏ i : Fin k, σ.m (x i).2 (y i).2) =
    ∏ i : Fin k, (ρ.m (x i).1 (y i).1 * σ.m (x i).2 (y i).2)
  exact (Finset.prod_mul_distrib (s := Finset.univ)).symm

/-- Post-process the output of a `MeasurableAdaptiveProtocol` along a measurable map `g : Out → Out'`. -/
def MeasurableAdaptiveProtocol.mapOut {d Out Out' : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] [MeasurableSpace Out'] {B : ℕ}
    (g : Out → Out') (hg : Measurable g)
    (P : MeasurableAdaptiveProtocol d Out B) : MeasurableAdaptiveProtocol d Out' B where
  Ω := P.Ω
  instMeas := P.instMeas
  defaultOut := g P.defaultOut
  shouldHalt := P.shouldHalt
  measurable_shouldHalt := P.measurable_shouldHalt
  haltOut := fun t h => g (P.haltOut t h)
  measurable_haltOut := fun t => hg.comp (P.measurable_haltOut t)
  batchSize := P.batchSize
  batchSize_le := P.batchSize_le
  measurable_batchSize := P.measurable_batchSize
  povm := P.povm
  measurable_povm := P.measurable_povm

lemma MeasurableAdaptiveProtocol.mapOut_props {d Out Out' : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] [MeasurableSpace Out'] {B : ℕ}
    (g : Out → Out') (hg : Measurable g)
    (P : MeasurableAdaptiveProtocol d Out B) (S : AdaptiveBatchProtocol.BatchSupply d B) :
    (P.mapOut g hg).pathMeasure S = P.pathMeasure S ∧
    ((P.mapOut g hg).terminatesAS S ↔ P.terminatesAS S) ∧
    ((P.mapOut g hg).hasFiniteCopies S ↔ P.hasFiniteCopies S) ∧
    (P.mapOut g hg).expectedCopiesENN S = P.expectedCopiesENN S ∧
    (P.mapOut g hg).expectedCopiesSupply S = P.expectedCopiesSupply S ∧
    (∀ E : Set Out', (P.mapOut g hg).eventProb S E = P.eventProb S (g ⁻¹' E)) := by
  have hpath : (P.mapOut g hg).pathMeasure S = P.pathMeasure S := rfl
  have hstop : ∀ ω : Path P.Ω, (P.mapOut g hg).stoppingTime ω = P.stoppingTime ω := fun _ => rfl
  have hout : ∀ ω : Path P.Ω, (P.mapOut g hg).stoppedOut ω = g (P.stoppedOut ω) := fun ω => by
    unfold MeasurableAdaptiveProtocol.stoppedOut
    rw [hstop ω]
    cases P.stoppingTime ω <;> rfl
  refine ⟨hpath, Iff.rfl, Iff.rfl, rfl, rfl, fun E => ?_⟩
  unfold MeasurableAdaptiveProtocol.eventProb
  rw [hpath]
  congr 2
  ext ω
  change (P.mapOut g hg).stoppingTime ω < ⊤ ∧ (P.mapOut g hg).stoppedOut ω ∈ E ↔
    P.stoppingTime ω < ⊤ ∧ P.stoppedOut ω ∈ g ⁻¹' E
  simp only [Set.mem_preimage, hstop ω, hout ω]

/-- Relabel the input Hilbert space of a `MeasurableAdaptiveProtocol` along `e : d₁ ≃ d₂`. -/
def MeasurableAdaptiveProtocol.reindex {d₁ d₂ Out : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Out] {B : ℕ}
    (P : MeasurableAdaptiveProtocol d₂ Out B) (e : d₁ ≃ d₂) :
    MeasurableAdaptiveProtocol d₁ Out B where
  Ω := P.Ω
  instMeas := P.instMeas
  defaultOut := P.defaultOut
  shouldHalt := P.shouldHalt
  measurable_shouldHalt := P.measurable_shouldHalt
  haltOut := P.haltOut
  measurable_haltOut := P.measurable_haltOut
  batchSize := P.batchSize
  batchSize_le := P.batchSize_le
  measurable_batchSize := P.measurable_batchSize
  povm := fun t h => (P.povm t h).reindex (Equiv.arrowCongr (Equiv.refl (Fin (P.batchSize t h))) e.symm)
  measurable_povm := fun t k hk σ A hA => by
    have hfun : (fun h : Hist P.Ω t =>
        if hEq : P.batchSize t h = k then
          ENNReal.ofReal ((σ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl d₁))).exp_val
            (((P.povm t h).reindex (Equiv.arrowCongr (Equiv.refl (Fin (P.batchSize t h))) e.symm)).effect A))
        else 0) =
      (fun h : Hist P.Ω t =>
        if hEq : P.batchSize t h = k then
          ENNReal.ofReal ((((σ.relabel (Equiv.arrowCongr (Equiv.refl (Fin k)) e.symm)).relabel
            (Equiv.arrowCongr (finCongr hEq) (Equiv.refl d₂)))).exp_val ((P.povm t h).effect A))
        else 0) := by
      funext h
      by_cases hEq : P.batchSize t h = k
      · simp only [hEq, ↓reduceDIte]
        have hrel := congrArg (fun μ => μ A)
          ((P.povm t h).reindex_bornMeasure (Equiv.arrowCongr (Equiv.refl (Fin (P.batchSize t h))) e.symm)
            (σ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl d₁))))
        rw [MeasurablePOVM.bornMeasure_apply _ _ hA, MeasurablePOVM.bornMeasure_apply _ _ hA] at hrel
        rw [hrel]
        congr 2
      · simp only [hEq, ↓reduceDIte]
    rw [hfun]
    exact P.measurable_povm t k hk (σ.relabel (Equiv.arrowCongr (Equiv.refl (Fin k)) e.symm)) A hA

lemma MeasurableAdaptiveProtocol.reindex_pathMeasure {d₁ d₂ Out : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Out] {B : ℕ}
    (P : MeasurableAdaptiveProtocol d₂ Out B) (e : d₁ ≃ d₂)
    (S : AdaptiveBatchProtocol.BatchSupply d₁ B) :
    (P.reindex e).pathMeasure S = P.pathMeasure (batchSupplyRelabel S e) := by
  have hker : ∀ t, (P.reindex e).stepKernel S t = P.stepKernel (batchSupplyRelabel S e) t := by
    intro t; ext h A hA
    change (((P.povm t h).reindex _).bornMeasure (S (P.batchSize t h) (P.batchSize_le t h))) A =
      ((P.povm t h).bornMeasure (batchSupplyRelabel S e (P.batchSize t h) (P.batchSize_le t h))) A
    rw [MeasurablePOVM.reindex_bornMeasure]; rfl
  unfold MeasurableAdaptiveProtocol.pathMeasure
  congr 1; funext t; exact hker t

/-- Absorb a fixed right state `σ : MState d₂` into a `MeasurableAdaptiveProtocol (d₁ × d₂) Out B`. -/
def MeasurableAdaptiveProtocol.absorbRight {d₁ d₂ Out : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Out] {B : ℕ}
    (P : MeasurableAdaptiveProtocol (d₁ × d₂) Out B) (σ : MState d₂) :
    MeasurableAdaptiveProtocol d₁ Out B where
  Ω := P.Ω
  instMeas := P.instMeas
  defaultOut := P.defaultOut
  shouldHalt := P.shouldHalt
  measurable_shouldHalt := P.measurable_shouldHalt
  haltOut := P.haltOut
  measurable_haltOut := P.measurable_haltOut
  batchSize := P.batchSize
  batchSize_le := P.batchSize_le
  measurable_batchSize := P.measurable_batchSize
  povm := fun t h =>
    ((P.povm t h).reindex (prodFunEquiv (P.batchSize t h)).symm).absorbRight (σ ⊗ᴹ^ P.batchSize t h)
  measurable_povm := fun t k hk τ A hA => by
    have hfun : (fun h : Hist P.Ω t =>
        if hEq : P.batchSize t h = k then
          ENNReal.ofReal ((τ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl d₁))).exp_val
            ((((P.povm t h).reindex (prodFunEquiv (P.batchSize t h)).symm).absorbRight
              (σ ⊗ᴹ^ P.batchSize t h)).effect A))
        else 0) =
      (fun h : Hist P.Ω t =>
        if hEq : P.batchSize t h = k then
          ENNReal.ofReal (((((τ ⊗ᴹ (σ ⊗ᴹ^ k)).relabel (prodFunEquiv k).symm).relabel
            (Equiv.arrowCongr (finCongr hEq) (Equiv.refl (d₁ × d₂))))).exp_val ((P.povm t h).effect A))
        else 0) := by
      funext h
      by_cases hEq : P.batchSize t h = k
      · simp only [hEq, ↓reduceDIte]
        have h1 := congrArg (fun μ => μ A)
          (((P.povm t h).reindex (prodFunEquiv (P.batchSize t h)).symm).absorbRight_bornMeasure
            (σ ⊗ᴹ^ P.batchSize t h) (τ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl d₁))))
        have h2 := congrArg (fun μ => μ A)
          ((P.povm t h).reindex_bornMeasure (prodFunEquiv (P.batchSize t h)).symm
            ((τ.relabel (Equiv.arrowCongr (finCongr hEq) (Equiv.refl d₁))) ⊗ᴹ (σ ⊗ᴹ^ P.batchSize t h)))
        rw [MeasurablePOVM.bornMeasure_apply _ _ hA, MeasurablePOVM.bornMeasure_apply _ _ hA] at h1
        rw [MeasurablePOVM.bornMeasure_apply _ _ hA, MeasurablePOVM.bornMeasure_apply _ _ hA] at h2
        rw [h1, h2]
        congr 2
        apply MState.ext; apply HermitianMat.ext; ext x y
        subst hEq
        simp only [MState.relabel_M, HermitianMat.mat_reindex, Matrix.reindex_apply,
          Matrix.submatrix_apply, MState.prod, Equiv.arrowCongr,
          Equiv.coe_fn_mk, Equiv.refl_symm, finCongr_refl, prodFunEquiv, Equiv.symm_symm]
        rfl
      · simp only [hEq, ↓reduceDIte]
    rw [hfun]
    exact P.measurable_povm t k hk ((τ ⊗ᴹ (σ ⊗ᴹ^ k)).relabel (prodFunEquiv k).symm) A hA

lemma MeasurableAdaptiveProtocol.absorbRight_pathMeasure {d₁ d₂ Out : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Out] {B : ℕ}
    (P : MeasurableAdaptiveProtocol (d₁ × d₂) Out B) (σ : MState d₂)
    (S : AdaptiveBatchProtocol.BatchSupply d₁ B) :
    (P.absorbRight σ).pathMeasure S = P.pathMeasure (batchSupplyTensorRight S σ) := by
  have hker : ∀ t, (P.absorbRight σ).stepKernel S t = P.stepKernel (batchSupplyTensorRight S σ) t := by
    intro t; ext h A hA
    change ((((P.povm t h).reindex (prodFunEquiv (P.batchSize t h)).symm).absorbRight
      (σ ⊗ᴹ^ P.batchSize t h)).bornMeasure (S (P.batchSize t h) (P.batchSize_le t h))) A =
      ((P.povm t h).bornMeasure (batchSupplyTensorRight S σ (P.batchSize t h) (P.batchSize_le t h))) A
    rw [MeasurablePOVM.absorbRight_bornMeasure, MeasurablePOVM.reindex_bornMeasure]
    rfl
  unfold MeasurableAdaptiveProtocol.pathMeasure
  congr 1; funext t; exact hker t

/-- Functor operations on `MeasurableNonadaptiveProtocol`: `mapOut`, `reindex`, `absorbRight`. -/
def MeasurableNonadaptiveProtocol.mapOut {d Out Out' : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] [MeasurableSpace Out'] {B : ℕ}
    (g : Out → Out') (hg : Measurable g)
    (Q : MeasurableNonadaptiveProtocol d Out B) : MeasurableNonadaptiveProtocol d Out' B where
  Ω := Q.Ω
  instMeas := Q.instMeas
  defaultOut := g Q.defaultOut
  batchSize := Q.batchSize
  batchSize_le := Q.batchSize_le
  povm := Q.povm
  shouldHalt := Q.shouldHalt
  measurable_shouldHalt := Q.measurable_shouldHalt
  haltOut := fun t h => g (Q.haltOut t h)
  measurable_haltOut := fun t => hg.comp (Q.measurable_haltOut t)

def MeasurableNonadaptiveProtocol.reindex {d₁ d₂ Out : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Out] {B : ℕ}
    (Q : MeasurableNonadaptiveProtocol d₂ Out B) (e : d₁ ≃ d₂) :
    MeasurableNonadaptiveProtocol d₁ Out B where
  Ω := Q.Ω
  instMeas := Q.instMeas
  defaultOut := Q.defaultOut
  batchSize := Q.batchSize
  batchSize_le := Q.batchSize_le
  povm := fun t => (Q.povm t).reindex (Equiv.arrowCongr (Equiv.refl (Fin (Q.batchSize t))) e.symm)
  shouldHalt := Q.shouldHalt
  measurable_shouldHalt := Q.measurable_shouldHalt
  haltOut := Q.haltOut
  measurable_haltOut := Q.measurable_haltOut

def MeasurableNonadaptiveProtocol.absorbRight {d₁ d₂ Out : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Out] {B : ℕ}
    (Q : MeasurableNonadaptiveProtocol (d₁ × d₂) Out B) (σ : MState d₂) :
    MeasurableNonadaptiveProtocol d₁ Out B where
  Ω := Q.Ω
  instMeas := Q.instMeas
  defaultOut := Q.defaultOut
  batchSize := Q.batchSize
  batchSize_le := Q.batchSize_le
  povm := fun t => ((Q.povm t).reindex (prodFunEquiv (Q.batchSize t)).symm).absorbRight (σ ⊗ᴹ^ Q.batchSize t)
  shouldHalt := Q.shouldHalt
  measurable_shouldHalt := Q.measurable_shouldHalt
  haltOut := Q.haltOut
  measurable_haltOut := Q.measurable_haltOut

lemma MeasurableNonadaptiveProtocol.reindex_pathMeasure {d₁ d₂ Out : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Out] {B : ℕ}
    (Q : MeasurableNonadaptiveProtocol d₂ Out B) (e : d₁ ≃ d₂)
    (S : AdaptiveBatchProtocol.BatchSupply d₁ B) :
    (Q.reindex e).toAdaptive.pathMeasure S = Q.toAdaptive.pathMeasure (batchSupplyRelabel S e) := by
  have hker : ∀ t, (Q.reindex e).toAdaptive.stepKernel S t =
      Q.toAdaptive.stepKernel (batchSupplyRelabel S e) t := by
    intro t; ext h A hA
    change (((Q.povm t).reindex _).bornMeasure (S (Q.batchSize t) (Q.batchSize_le t))) A =
      ((Q.povm t).bornMeasure (batchSupplyRelabel S e (Q.batchSize t) (Q.batchSize_le t))) A
    rw [MeasurablePOVM.reindex_bornMeasure]; rfl
  unfold MeasurableAdaptiveProtocol.pathMeasure
  congr 1; funext t; exact hker t

lemma MeasurableNonadaptiveProtocol.absorbRight_pathMeasure {d₁ d₂ Out : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Out] {B : ℕ}
    (Q : MeasurableNonadaptiveProtocol (d₁ × d₂) Out B) (σ : MState d₂)
    (S : AdaptiveBatchProtocol.BatchSupply d₁ B) :
    (Q.absorbRight σ).toAdaptive.pathMeasure S = Q.toAdaptive.pathMeasure (batchSupplyTensorRight S σ) := by
  have hker : ∀ t, (Q.absorbRight σ).toAdaptive.stepKernel S t =
      Q.toAdaptive.stepKernel (batchSupplyTensorRight S σ) t := by
    intro t; ext h A hA
    change ((((Q.povm t).reindex (prodFunEquiv (Q.batchSize t)).symm).absorbRight
      (σ ⊗ᴹ^ Q.batchSize t)).bornMeasure (S (Q.batchSize t) (Q.batchSize_le t))) A =
      ((Q.povm t).bornMeasure (batchSupplyTensorRight S σ (Q.batchSize t) (Q.batchSize_le t))) A
    rw [MeasurablePOVM.absorbRight_bornMeasure, MeasurablePOVM.reindex_bornMeasure]
    rfl
  unfold MeasurableAdaptiveProtocol.pathMeasure
  congr 1; funext t; exact hker t

/-- Functor operations on `MixNonadaptiveSchedule`: `mapOut`, `reindex`, `absorbRight`. -/
def MixNonadaptiveSchedule.mapOut {d Out Out' : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] [MeasurableSpace Out'] {B : ℕ}
    (g : Out → Out') (hg : Measurable g)
    (M : MixNonadaptiveSchedule d Out B) : MixNonadaptiveSchedule d Out' B where
  Ξ := M.Ξ
  instMeasΞ := M.instMeasΞ
  seedMeasure := M.seedMeasure
  instProbSeed := M.instProbSeed
  sched := fun ξ => (M.sched ξ).mapOut g hg
  measurable_eventProb := fun S E hE => by
    have heq : (fun ξ => ((M.sched ξ).mapOut g hg).toAdaptive.eventProb S E) =
        (fun ξ => (M.sched ξ).toAdaptive.eventProb S (g ⁻¹' E)) := by
      funext ξ
      exact ((M.sched ξ).toAdaptive.mapOut_props g hg S).2.2.2.2.2 E
    rw [heq]; exact M.measurable_eventProb S (g ⁻¹' E) (hg hE)
  measurable_expectedCopies := M.measurable_expectedCopies
  measurable_truncProb := fun S E hE C => by
    have heq : (fun ξ => (((M.sched ξ).mapOut g hg).toAdaptive.pathMeasure S
          {ω | ((M.sched ξ).mapOut g hg).toAdaptive.stoppingTime ω < ⊤ ∧
               ((M.sched ξ).mapOut g hg).toAdaptive.totalCopies ω ≤ (C : ENNReal) ∧
               ((M.sched ξ).mapOut g hg).toAdaptive.stoppedOut ω ∈ E}).toReal) =
        (fun ξ => ((M.sched ξ).toAdaptive.pathMeasure S
          {ω | (M.sched ξ).toAdaptive.stoppingTime ω < ⊤ ∧
               (M.sched ξ).toAdaptive.totalCopies ω ≤ (C : ENNReal) ∧
               (M.sched ξ).toAdaptive.stoppedOut ω ∈ g ⁻¹' E}).toReal) := by
      funext ξ
      congr 2
      ext ω
      have hout : ((M.sched ξ).mapOut g hg).toAdaptive.stoppedOut ω = g ((M.sched ξ).toAdaptive.stoppedOut ω) := by
        unfold MeasurableAdaptiveProtocol.stoppedOut
        have hst : ((M.sched ξ).mapOut g hg).toAdaptive.stoppingTime ω = (M.sched ξ).toAdaptive.stoppingTime ω := rfl
        rw [hst]
        cases (M.sched ξ).toAdaptive.stoppingTime ω <;> rfl
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hout]
      rfl
    rw [heq]; exact M.measurable_truncProb S (g ⁻¹' E) (hg hE) C

def MixNonadaptiveSchedule.reindex {d₁ d₂ Out : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Out] {B : ℕ}
    (M : MixNonadaptiveSchedule d₂ Out B) (e : d₁ ≃ d₂) :
    MixNonadaptiveSchedule d₁ Out B where
  Ξ := M.Ξ
  instMeasΞ := M.instMeasΞ
  seedMeasure := M.seedMeasure
  instProbSeed := M.instProbSeed
  sched := fun ξ => (M.sched ξ).reindex e
  measurable_eventProb := fun S E hE => by
    have heq : (fun ξ => ((M.sched ξ).reindex e).toAdaptive.eventProb S E) =
        (fun ξ => (M.sched ξ).toAdaptive.eventProb (batchSupplyRelabel S e) E) := by
      funext ξ; unfold MeasurableAdaptiveProtocol.eventProb
      rw [MeasurableNonadaptiveProtocol.reindex_pathMeasure]; rfl
    rw [heq]; exact M.measurable_eventProb (batchSupplyRelabel S e) E hE
  measurable_expectedCopies := fun S => by
    have heq : (fun ξ => ((M.sched ξ).reindex e).toAdaptive.expectedCopiesENN S) =
        (fun ξ => (M.sched ξ).toAdaptive.expectedCopiesENN (batchSupplyRelabel S e)) := by
      funext ξ; unfold MeasurableAdaptiveProtocol.expectedCopiesENN
      rw [MeasurableNonadaptiveProtocol.reindex_pathMeasure]; rfl
    rw [heq]; exact M.measurable_expectedCopies (batchSupplyRelabel S e)
  measurable_truncProb := fun S E hE C => by
    have heq : (fun ξ => (((M.sched ξ).reindex e).toAdaptive.pathMeasure S
          {ω | ((M.sched ξ).reindex e).toAdaptive.stoppingTime ω < ⊤ ∧
               ((M.sched ξ).reindex e).toAdaptive.totalCopies ω ≤ (C : ENNReal) ∧
               ((M.sched ξ).reindex e).toAdaptive.stoppedOut ω ∈ E}).toReal) =
        (fun ξ => ((M.sched ξ).toAdaptive.pathMeasure (batchSupplyRelabel S e)
          {ω | (M.sched ξ).toAdaptive.stoppingTime ω < ⊤ ∧
               (M.sched ξ).toAdaptive.totalCopies ω ≤ (C : ENNReal) ∧
               (M.sched ξ).toAdaptive.stoppedOut ω ∈ E}).toReal) := by
      funext ξ; rw [MeasurableNonadaptiveProtocol.reindex_pathMeasure]; rfl
    rw [heq]; exact M.measurable_truncProb (batchSupplyRelabel S e) E hE C

def MixNonadaptiveSchedule.absorbRight {d₁ d₂ Out : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [MeasurableSpace Out] {B : ℕ}
    (M : MixNonadaptiveSchedule (d₁ × d₂) Out B) (σ : MState d₂) :
    MixNonadaptiveSchedule d₁ Out B where
  Ξ := M.Ξ
  instMeasΞ := M.instMeasΞ
  seedMeasure := M.seedMeasure
  instProbSeed := M.instProbSeed
  sched := fun ξ => (M.sched ξ).absorbRight σ
  measurable_eventProb := fun S E hE => by
    have heq : (fun ξ => ((M.sched ξ).absorbRight σ).toAdaptive.eventProb S E) =
        (fun ξ => (M.sched ξ).toAdaptive.eventProb (batchSupplyTensorRight S σ) E) := by
      funext ξ; unfold MeasurableAdaptiveProtocol.eventProb
      rw [MeasurableNonadaptiveProtocol.absorbRight_pathMeasure]; rfl
    rw [heq]; exact M.measurable_eventProb (batchSupplyTensorRight S σ) E hE
  measurable_expectedCopies := fun S => by
    have heq : (fun ξ => ((M.sched ξ).absorbRight σ).toAdaptive.expectedCopiesENN S) =
        (fun ξ => (M.sched ξ).toAdaptive.expectedCopiesENN (batchSupplyTensorRight S σ)) := by
      funext ξ; unfold MeasurableAdaptiveProtocol.expectedCopiesENN
      rw [MeasurableNonadaptiveProtocol.absorbRight_pathMeasure]; rfl
    rw [heq]; exact M.measurable_expectedCopies (batchSupplyTensorRight S σ)
  measurable_truncProb := fun S E hE C => by
    have heq : (fun ξ => (((M.sched ξ).absorbRight σ).toAdaptive.pathMeasure S
          {ω | ((M.sched ξ).absorbRight σ).toAdaptive.stoppingTime ω < ⊤ ∧
               ((M.sched ξ).absorbRight σ).toAdaptive.totalCopies ω ≤ (C : ENNReal) ∧
               ((M.sched ξ).absorbRight σ).toAdaptive.stoppedOut ω ∈ E}).toReal) =
        (fun ξ => ((M.sched ξ).toAdaptive.pathMeasure (batchSupplyTensorRight S σ)
          {ω | (M.sched ξ).toAdaptive.stoppingTime ω < ⊤ ∧
               (M.sched ξ).toAdaptive.totalCopies ω ≤ (C : ENNReal) ∧
               (M.sched ξ).toAdaptive.stoppedOut ω ∈ E}).toReal) := by
      funext ξ; rw [MeasurableNonadaptiveProtocol.absorbRight_pathMeasure]; rfl
    rw [heq]; exact M.measurable_truncProb (batchSupplyTensorRight S σ) E hE C

/-- **Private-Randomized Adaptive Equivalence (`MixAdaptiveProtocol.toMeasurable_props`):**
    Embedding ANY `MixAdaptiveProtocol` `M` into `MeasurableAdaptiveProtocol` via `M.toMeasurable`
    (round 0 draws `ξ ~ M.seedMeasure` at 0 copy cost) preserves exact averaged `eventProb`,
    `expectedCopiesENN`, and a.s. termination over `(M.Ξ, M.seedMeasure)`!
    Consequently, EVERY lower bound in Sections 3–5 proved for `MeasurableAdaptiveProtocol`
    automatically applies to arbitrary private-randomized adaptive protocols `MixAdaptiveProtocol`. -/
private lemma mixAdaptive_rem_eq {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B : ℕ}
    (M : MixAdaptiveProtocol d Out B) (S : AdaptiveBatchProtocol.BatchSupply d B) :
    (∀ (rem t : ℕ) (h : Hist M.shiftedΩ (t + 1)) (E : Set Out),
      M.toMeasurable.remEventProb S E rem (t + 1) h =
        (M.atSeed (M.unshiftHist t h).1).remEventProb S E rem t (M.unshiftHist t h).2 ∧
      M.toMeasurable.remExpectedCopies S rem (t + 1) h =
        (M.atSeed (M.unshiftHist t h).1).remExpectedCopies S rem t (M.unshiftHist t h).2) ∧
    (∀ ξ : M.Ξ, M.unshiftHist 0 (extendHist (Ω := M.shiftedΩ) 0 (rootHist M.shiftedΩ) ξ) = (ξ, rootHist M.Ω)) ∧
    (M.toMeasurable.stepKernel S 0 (rootHist M.shiftedΩ) = M.seedMeasure) := by
  have hrem_eq : ∀ (rem t : ℕ) (h : Hist M.shiftedΩ (t + 1)) (E : Set Out),
      M.toMeasurable.remEventProb S E rem (t + 1) h =
        (M.atSeed (M.unshiftHist t h).1).remEventProb S E rem t (M.unshiftHist t h).2 ∧
      M.toMeasurable.remExpectedCopies S rem (t + 1) h =
        (M.atSeed (M.unshiftHist t h).1).remExpectedCopies S rem t (M.unshiftHist t h).2 := by
    intro rem
    induction rem with
    | zero =>
        intro t h E
        constructor <;> rfl
    | succ r ih =>
        intro t h E
        have hstep_un : ∀ (x : M.Ω t),
            M.unshiftHist (t + 1) (extendHist (Ω := M.shiftedΩ) (t + 1) h x) =
              ((M.unshiftHist t h).1, extendHist (Ω := M.Ω) t (M.unshiftHist t h).2 x) := by
          intro x
          apply Prod.ext
          · unfold MixAdaptiveProtocol.unshiftHist extendHist
            simp only [IicProdIoc_def]
            have hle : 1 ≤ t + 1 := by omega
            simp only [hle, ↓reduceDIte]
          · funext ⟨j, hj⟩
            cases j with
            | zero => rfl
            | succ j' =>
                unfold MixAdaptiveProtocol.unshiftHist extendHist
                simp only [IicProdIoc_def]
                have hjle : j' + 1 ≤ t + 1 := Finset.mem_Iic.mp hj
                by_cases hjt : j' + 1 ≤ t
                · have h2 : j' + 2 ≤ t + 1 := by omega
                  simp only [hjt, h2, ↓reduceDIte]
                · have h2 : ¬ (j' + 2 ≤ t + 1) := by omega
                  have hjt_eq : j' = t := by omega
                  subst hjt_eq
                  simp only [hjt, h2, ↓reduceDIte, MeasurableEquiv.piSingleton,
                    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        have hker : M.toMeasurable.stepKernel S (t + 1) h =
            (M.atSeed (M.unshiftHist t h).1).stepKernel S t (M.unshiftHist t h).2 := rfl
        have hsh_eq : M.toMeasurable.shouldHalt (t + 1) h =
            (M.atSeed (M.unshiftHist t h).1).shouldHalt t (M.unshiftHist t h).2 := rfl
        have hout_eq : M.toMeasurable.haltOut (t + 1) h =
            (M.atSeed (M.unshiftHist t h).1).haltOut t (M.unshiftHist t h).2 := rfl
        have hbs_eq : M.toMeasurable.batchSize (t + 1) h =
            (M.atSeed (M.unshiftHist t h).1).batchSize t (M.unshiftHist t h).2 := rfl
        constructor
        · dsimp only [MeasurableAdaptiveProtocol.remEventProb]
          rw [hsh_eq, hout_eq, hker]
          by_cases hsh : (M.atSeed (M.unshiftHist t h).1).shouldHalt t (M.unshiftHist t h).2 = true
          · rw [ite_eq_left hsh, ite_eq_left hsh]
          · rw [ite_eq_right hsh, ite_eq_right hsh]
            refine lintegral_congr fun x => ?_
            have := (ih (t + 1) (extendHist (Ω := M.shiftedΩ) (t + 1) h x) E).1
            rw [hstep_un x] at this
            exact this
        · dsimp only [MeasurableAdaptiveProtocol.remExpectedCopies]
          rw [hsh_eq, hbs_eq, hker]
          by_cases hsh : (M.atSeed (M.unshiftHist t h).1).shouldHalt t (M.unshiftHist t h).2 = true
          · rw [ite_eq_left hsh, ite_eq_left hsh]
          · rw [ite_eq_right hsh, ite_eq_right hsh]
            exact congrArg (((M.atSeed (M.unshiftHist t h).1).batchSize t (M.unshiftHist t h).2 : ENNReal) + ·)
              (lintegral_congr fun x => by
                have := (ih (t + 1) (extendHist (Ω := M.shiftedΩ) (t + 1) h x) E).2
                rwa [hstep_un x] at this)
  have hunshift0 : ∀ ξ : M.Ξ,
      M.unshiftHist 0 (extendHist (Ω := M.shiftedΩ) 0 (rootHist M.shiftedΩ) ξ) = (ξ, rootHist M.Ω) := by
    intro ξ
    apply Prod.ext
    · unfold MixAdaptiveProtocol.unshiftHist extendHist
      simp only [IicProdIoc_def]; rfl
    · funext ⟨j, hj⟩
      have hj0 : j = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hj)
      subst hj0; rfl
  have hker0 : M.toMeasurable.stepKernel S 0 (rootHist M.shiftedΩ) = M.seedMeasure := by
    ext A hA
    have hA' : @MeasurableSet M.Ξ M.instMeasΞ A := hA
    change (@MeasurablePOVM.ofProbMeasure M.Ξ M.instMeasΞ (Fin 0 → d) _ _ M.seedMeasure M.instProbSeed).bornMeasure
      (S 0 (Nat.zero_le B)) (A : Set M.Ξ) = M.seedMeasure (A : Set M.Ξ)
    rw [MeasurablePOVM.bornMeasure_apply _ _ hA']
    unfold MeasurablePOVM.ofProbMeasure
    simp only [MState.exp_val, HermitianMat.inner_smul_right]
    have h1 : inner ℝ (S 0 (Nat.zero_le B)).M (1 : HermitianMat (Fin 0 → d) ℂ) = 1 := by
      rw [HermitianMat.inner_eq_re_trace]
      change ((S 0 (Nat.zero_le B)).m * 1).trace.re = 1
      rw [Matrix.mul_one]
      have htr := (S 0 (Nat.zero_le B)).tr
      rwa [HermitianMat.trace_eq_re_trace] at htr
    rw [h1, mul_one]
    exact ENNReal.ofReal_toReal (measure_ne_top M.seedMeasure A)
  exact ⟨hrem_eq, hunshift0, hker0⟩

private lemma mixAdaptive_eventProb_eq {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B : ℕ}
    (M : MixAdaptiveProtocol d Out B) (S : AdaptiveBatchProtocol.BatchSupply d B)
    {E : Set Out} (hE : MeasurableSet E) :
    M.toMeasurable.eventProb S E =
      (∫⁻ ξ, ENNReal.ofReal ((M.atSeed ξ).eventProb S E) ∂M.seedMeasure).toReal := by
  classical
  let indE : Out → Bool := fun o => if o ∈ E then true else false
  have hindE_meas : Measurable indE := Measurable.ite hE measurable_const measurable_const
  let M_b : MixAdaptiveProtocol d Bool B :=
    { Ξ := M.Ξ
      instMeasΞ := M.instMeasΞ
      seedMeasure := M.seedMeasure
      instProbSeed := M.instProbSeed
      Ω := M.Ω
      instMeasΩ := M.instMeasΩ
      defaultOut := false
      shouldHalt := M.shouldHalt
      measurable_shouldHalt := M.measurable_shouldHalt
      haltOut := fun t ξ h => indE (M.haltOut t ξ h)
      measurable_haltOut := fun t => hindE_meas.comp (M.measurable_haltOut t)
      batchSize := M.batchSize
      batchSize_le := M.batchSize_le
      measurable_batchSize := M.measurable_batchSize
      povm := M.povm
      measurable_povm := M.measurable_povm }
  obtain ⟨hrem_b, hunshift0_b, hker0_b⟩ := mixAdaptive_rem_eq M_b S
  have hsh0_b : M_b.toMeasurable.shouldHalt 0 (rootHist M_b.shiftedΩ) = false := rfl
  have hE_true : MeasurableSet ({true} : Set Bool) := MeasurableSet.singleton true
  have hrem0_ev_b : ∀ (T : ℕ),
      M_b.toMeasurable.remEventProb S {true} (T + 1) 0 (rootHist M_b.shiftedΩ) =
        ∫⁻ ξ, (M_b.atSeed ξ).remEventProb S {true} T 0 (rootHist M_b.Ω) ∂M_b.seedMeasure := by
    intro T
    dsimp only [MeasurableAdaptiveProtocol.remEventProb]
    rw [hsh0_b, hker0_b]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine lintegral_congr fun ξ => ?_
    have := (hrem_b T 0 (extendHist (Ω := M_b.shiftedΩ) 0 (rootHist M_b.shiftedΩ) ξ) {true}).1
    rwa [hunshift0_b ξ] at this
  have hT_eq_b : ∀ (P' : MeasurableAdaptiveProtocol d Bool B), P'.defaultOut = false → ∀ T : ℕ,
      P'.remEventProb S {true} T 0 (rootHist P'.Ω) =
        P'.pathMeasure S {ω | P'.stoppingTime ω ≤ (T : ℕ∞) ∧ P'.stoppedOut ω ∈ ({true} : Set Bool)} := by
    intro P' hdef T
    rw [P'.remEventProb_eq_lintegral_partialTraj S hE_true T T 0 (Nat.zero_add T) (rootHist P'.Ω),
      ← P'.lintegral_pathMeasure_frestrictLe S T (P'.measurable_histEventInd hE_true T T 0 (Nat.zero_add T)),
      ← lintegral_indicator_one (P'.measurableSet_event_le T hE_true)]
    refine lintegral_congr fun ω => ?_
    have he := P'.histEventInd_of_unhalted ({true} : Set Bool) T T 0 (Nat.zero_add T) ω
      (fun _ hs => absurd hs (Nat.not_lt_zero _))
    rw [he, hdef]
    by_cases hle : P'.stoppingTime ω ≤ (T : ℕ∞)
    · by_cases hin : P'.stoppedOut ω ∈ ({true} : Set Bool)
      · have hmem : ω ∈ {ω | P'.stoppingTime ω ≤ (T : ℕ∞) ∧ P'.stoppedOut ω ∈ ({true} : Set Bool)} := ⟨hle, hin⟩
        rw [ite_eq_left hle, ite_eq_left hin, Set.indicator_of_mem hmem]; rfl
      · have hmem : ω ∉ {ω | P'.stoppingTime ω ≤ (T : ℕ∞) ∧ P'.stoppedOut ω ∈ ({true} : Set Bool)} := fun h => hin h.2
        rw [ite_eq_left hle, ite_eq_right hin, Set.indicator_of_notMem hmem]
    · have hmem : ω ∉ {ω | P'.stoppingTime ω ≤ (T : ℕ∞) ∧ P'.stoppedOut ω ∈ ({true} : Set Bool)} := fun h => hle h.1
      have hf : (false : Bool) ∉ ({true} : Set Bool) := by simp
      rw [ite_eq_right hle, ite_eq_right hf, Set.indicator_of_notMem hmem]
  have hev_sup_b : ∀ (P' : MeasurableAdaptiveProtocol d Bool B), P'.defaultOut = false →
      ENNReal.ofReal (P'.eventProb S {true}) = ⨆ T : ℕ, P'.remEventProb S {true} T 0 (rootHist P'.Ω) := by
    intro P' hdef
    simp_rw [hT_eq_b P' hdef]
    have hmono : Monotone (fun T : ℕ => {ω : Path P'.Ω | P'.stoppingTime ω ≤ (T : ℕ∞) ∧ P'.stoppedOut ω ∈ ({true} : Set Bool)}) := by
      intro T₁ T₂ hT ω ⟨h1, h2⟩
      exact ⟨le_trans h1 (Nat.cast_le.mpr hT), h2⟩
    rw [← hmono.measure_iUnion, ← P'.eventSet_eq_iUnion {true}]
    unfold MeasurableAdaptiveProtocol.eventProb
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hev_meas_b : ∀ T : ℕ, Measurable (fun ξ : M_b.Ξ => (M_b.atSeed ξ).remEventProb S {true} T 0 (rootHist (M_b.atSeed ξ).Ω)) := by
    intro T
    have hsub : (fun ξ : M_b.Ξ => (M_b.atSeed ξ).remEventProb S {true} T 0 (rootHist (M_b.atSeed ξ).Ω)) =
        (fun ξ : M_b.Ξ => M_b.toMeasurable.remEventProb S {true} T 1 (extendHist (Ω := M_b.shiftedΩ) 0 (rootHist M_b.shiftedΩ) ξ)) := by
      funext ξ
      have := (hrem_b T 0 (extendHist (Ω := M_b.shiftedΩ) 0 (rootHist M_b.shiftedΩ) ξ) {true}).1
      rw [hunshift0_b ξ] at this; exact this.symm
    rw [hsub]
    have hext : Measurable (fun ξ : M_b.Ξ => extendHist (Ω := M_b.shiftedΩ) 0 (rootHist M_b.shiftedΩ) ξ) := by
      refine measurable_pi_iff.mpr fun ⟨i, hi⟩ => ?_
      cases i with
      | zero => exact measurable_const
      | succ i' =>
          have hi0 : i' = 0 := by have := Finset.mem_Iic.mp hi; omega
          subst hi0; exact measurable_id
    exact (M_b.toMeasurable.measurable_remEventProb S hE_true T 1).comp hext
  have hev_mono_b : ∀ ξ : M_b.Ξ, Monotone (fun T : ℕ => (M_b.atSeed ξ).remEventProb S {true} T 0 (rootHist (M_b.atSeed ξ).Ω)) := by
    intro ξ T₁ T₂ hT
    dsimp only
    rw [hT_eq_b (M_b.atSeed ξ) rfl T₁, hT_eq_b (M_b.atSeed ξ) rfl T₂]
    exact measure_mono fun ω ⟨h1, h2⟩ => ⟨le_trans h1 (Nat.cast_le.mpr hT), h2⟩
  have htraj_eq : ∀ {Ω' : ℕ → Type} [∀ t, MeasurableSpace (Ω' t)]
      (k₁ k₂ : ∀ t, Kernel (Hist Ω' t) (StepSpace Ω' (t + 1)))
      (hk₁ : ∀ t, IsMarkovKernel (k₁ t)) (hk₂ : ∀ t, IsMarkovKernel (k₂ t)),
      k₁ = k₂ → @Kernel.trajMeasure (StepSpace Ω') _ (Measure.dirac PUnit.unit) k₁ hk₁ =
        @Kernel.trajMeasure (StepSpace Ω') _ (Measure.dirac PUnit.unit) k₂ hk₂ := by
    intro Ω' _ k₁ k₂ hk₁ hk₂ heq; subst heq; rfl
  have hev_eq_to : M_b.toMeasurable.eventProb S {true} = M.toMeasurable.eventProb S E := by
    unfold MeasurableAdaptiveProtocol.eventProb
    have hker_eq : M_b.toMeasurable.stepKernel S = M.toMeasurable.stepKernel S := by
      funext t; cases t <;> rfl
    have hpm : M_b.toMeasurable.pathMeasure S = M.toMeasurable.pathMeasure S :=
      htraj_eq _ _ _ _ hker_eq
    have hsh_all : ∀ (t : ℕ) (h : Hist M.shiftedΩ t),
        M_b.toMeasurable.shouldHalt t h = M.toMeasurable.shouldHalt t h := fun t h => by
      cases t <;> rfl
    have hst_eq : ∀ ω : Path M.shiftedΩ, M_b.toMeasurable.stoppingTime ω = M.toMeasurable.stoppingTime ω := fun ω => by
      refine iInf_congr fun t => ?_
      change (⨅ (_ : M_b.toMeasurable.shouldHalt t (Preorder.frestrictLe t ω) = true), (t : ℕ∞)) =
        ⨅ (_ : M.toMeasurable.shouldHalt t (Preorder.frestrictLe t ω) = true), (t : ℕ∞)
      have h : M_b.toMeasurable.shouldHalt t (Preorder.frestrictLe t ω) =
          M.toMeasurable.shouldHalt t (Preorder.frestrictLe t ω) := hsh_all t (Preorder.frestrictLe t ω)
      rw [h]
    rw [hpm]; congr 2; ext ω
    change M_b.toMeasurable.stoppingTime ω < ⊤ ∧ M_b.toMeasurable.stoppedOut ω ∈ ({true} : Set Bool) ↔
      M.toMeasurable.stoppingTime ω < ⊤ ∧ M.toMeasurable.stoppedOut ω ∈ E
    rw [hst_eq ω]
    refine and_congr_right fun hlt => ?_
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
    have h1 : M_b.toMeasurable.stoppedOut ω = M_b.toMeasurable.haltOut t (Preorder.frestrictLe t ω) := by
      unfold MeasurableAdaptiveProtocol.stoppedOut; rw [hst_eq ω, ← ht]
    have h2 : M.toMeasurable.stoppedOut ω = M.toMeasurable.haltOut t (Preorder.frestrictLe t ω) := by
      unfold MeasurableAdaptiveProtocol.stoppedOut; rw [← ht]
    rw [h1, h2]
    cases t with
    | zero =>
        have hht : M.toMeasurable.haltsAt 0 ω = true := (M.toMeasurable.stoppingTime_eq_coe_iff 0 ω).mp ht.symm
        unfold MeasurableAdaptiveProtocol.haltsAt at hht
        have hsh_t : M.toMeasurable.shouldHalt 0 (Preorder.frestrictLe 0 ω) = true := (Bool.and_eq_true _ _).mp hht |>.1
        have h0 : M.toMeasurable.shouldHalt 0 (Preorder.frestrictLe 0 ω) = false := rfl
        rw [h0] at hsh_t; exact absurd hsh_t (by decide)
    | succ t' =>
        change indE (M.toMeasurable.haltOut (t' + 1) (Preorder.frestrictLe (t' + 1) ω)) ∈ ({true} : Set Bool) ↔ _
        simp [indE]
  have hev_eq_seed : ∀ ξ : M.Ξ, (M_b.atSeed ξ).eventProb S {true} = (M.atSeed ξ).eventProb S E := by
    intro ξ
    unfold MeasurableAdaptiveProtocol.eventProb
    have hker_eq : (M_b.atSeed ξ).stepKernel S = (M.atSeed ξ).stepKernel S := rfl
    have hpm : (M_b.atSeed ξ).pathMeasure S = (M.atSeed ξ).pathMeasure S :=
      htraj_eq _ _ _ _ hker_eq
    have hst_eq : ∀ ω : Path M.Ω, (M_b.atSeed ξ).stoppingTime ω = (M.atSeed ξ).stoppingTime ω := fun _ => rfl
    rw [hpm]; congr 2; ext ω
    change (M_b.atSeed ξ).stoppingTime ω < ⊤ ∧ (M_b.atSeed ξ).stoppedOut ω ∈ ({true} : Set Bool) ↔
      (M.atSeed ξ).stoppingTime ω < ⊤ ∧ (M.atSeed ξ).stoppedOut ω ∈ E
    rw [hst_eq ω]
    refine and_congr_right fun hlt => ?_
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
    have h1 : (M_b.atSeed ξ).stoppedOut ω = (M_b.atSeed ξ).haltOut t (Preorder.frestrictLe t ω) := by
      unfold MeasurableAdaptiveProtocol.stoppedOut; rw [hst_eq ω, ← ht]
    have h2 : (M.atSeed ξ).stoppedOut ω = (M.atSeed ξ).haltOut t (Preorder.frestrictLe t ω) := by
      unfold MeasurableAdaptiveProtocol.stoppedOut; rw [← ht]
    rw [h1, h2]
    change indE ((M.atSeed ξ).haltOut t (Preorder.frestrictLe t ω)) ∈ ({true} : Set Bool) ↔ _
    simp [indE]
  have hev_enn : ENNReal.ofReal (M.toMeasurable.eventProb S E) =
      ∫⁻ ξ, ENNReal.ofReal ((M.atSeed ξ).eventProb S E) ∂M.seedMeasure := by
    rw [← hev_eq_to, hev_sup_b M_b.toMeasurable rfl]
    have hshift_sup : ⨆ T : ℕ, M_b.toMeasurable.remEventProb S {true} T 0 (rootHist M_b.toMeasurable.Ω) =
        ⨆ T : ℕ, M_b.toMeasurable.remEventProb S {true} (T + 1) 0 (rootHist M_b.shiftedΩ) := by
      apply le_antisymm
      · refine iSup_le fun T => ?_
        cases T with
        | zero =>
            have h0 : M_b.toMeasurable.remEventProb S {true} 0 0 (rootHist M_b.toMeasurable.Ω) = 0 := by
              dsimp only [MeasurableAdaptiveProtocol.remEventProb]
              have hdef0 : M_b.toMeasurable.defaultOut = false := rfl
              rw [show M_b.toMeasurable.shouldHalt 0 (rootHist M_b.toMeasurable.Ω) = false from rfl, hdef0]
              simp
            rw [h0]; exact bot_le
        | succ T' => exact le_iSup (fun n => M_b.toMeasurable.remEventProb S {true} (n + 1) 0 (rootHist M_b.shiftedΩ)) T'
      · refine iSup_le fun T => le_iSup (fun n => M_b.toMeasurable.remEventProb S {true} n 0 (rootHist M_b.toMeasurable.Ω)) (T + 1)
    rw [hshift_sup]
    simp_rw [hrem0_ev_b]
    change ⨆ T, ∫⁻ ξ, (M_b.atSeed ξ).remEventProb S {true} T 0 (rootHist (M_b.atSeed ξ).Ω) ∂M_b.seedMeasure = _
    rw [← lintegral_iSup hev_meas_b (fun T₁ T₂ hT ξ => hev_mono_b ξ hT)]
    refine lintegral_congr fun ξ => ?_
    rw [← hev_eq_seed ξ, hev_sup_b (M_b.atSeed ξ) rfl]
  rw [← hev_enn, ENNReal.toReal_ofReal (M.toMeasurable.eventProb_nonneg S E)]

theorem MixAdaptiveProtocol.toMeasurable_props {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B : ℕ}
    (M : MixAdaptiveProtocol d Out B) (S : AdaptiveBatchProtocol.BatchSupply d B) :
    (∀ (rem t : ℕ) (h : Hist M.shiftedΩ (t + 1)) (E : Set Out),
      M.toMeasurable.remEventProb S E rem (t + 1) h =
        (M.atSeed (M.unshiftHist t h).1).remEventProb S E rem t (M.unshiftHist t h).2 ∧
      M.toMeasurable.remExpectedCopies S rem (t + 1) h =
        (M.atSeed (M.unshiftHist t h).1).remExpectedCopies S rem t (M.unshiftHist t h).2) ∧
    (M.toMeasurable.expectedCopiesENN S =
      ∫⁻ ξ, (M.atSeed ξ).expectedCopiesENN S ∂M.seedMeasure) ∧
    (∀ {E : Set Out}, MeasurableSet E →
      M.toMeasurable.eventProb S E =
        (∫⁻ ξ, ENNReal.ofReal ((M.atSeed ξ).eventProb S E) ∂M.seedMeasure).toReal) := by
  obtain ⟨hrem_eq, hunshift0, hker0⟩ := mixAdaptive_rem_eq M S
  have hsh0 : M.toMeasurable.shouldHalt 0 (rootHist M.shiftedΩ) = false := rfl
  have hbs0 : M.toMeasurable.batchSize 0 (rootHist M.shiftedΩ) = 0 := rfl
  have hrem0_cop : ∀ (T : ℕ),
      M.toMeasurable.remExpectedCopies S (T + 1) 0 (rootHist M.shiftedΩ) =
        ∫⁻ ξ, (M.atSeed ξ).remExpectedCopies S T 0 (rootHist M.Ω) ∂M.seedMeasure := by
    intro T
    dsimp only [MeasurableAdaptiveProtocol.remExpectedCopies]
    rw [hsh0, hbs0, hker0]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_add]
    refine lintegral_congr fun ξ => ?_
    have := (hrem_eq T 0 (extendHist (Ω := M.shiftedΩ) 0 (rootHist M.shiftedΩ) ξ) Set.univ).2
    rwa [hunshift0 ξ] at this
  have hcop_sup : ∀ (P' : MeasurableAdaptiveProtocol d Out B),
      P'.expectedCopiesENN S = ⨆ T : ℕ, P'.remExpectedCopies S T 0 (rootHist P'.Ω) := by
    intro P'
    have hT_eq : ∀ T : ℕ, P'.remExpectedCopies S T 0 (rootHist P'.Ω) =
        ∫⁻ ω, (P'.copiesBefore T ω : ENNReal) ∂P'.pathMeasure S := by
      intro T
      rw [P'.remExpectedCopies_eq_lintegral_partialTraj S T T 0 (Nat.zero_add T) (rootHist P'.Ω),
        ← P'.lintegral_pathMeasure_frestrictLe S T (P'.measurable_histCopies T T 0 (Nat.zero_add T))]
      refine lintegral_congr fun ω => ?_
      have hc := P'.histCopies_of_unhalted T T 0 (Nat.zero_add T) ω (fun _ hs => absurd hs (Nat.not_lt_zero _))
      unfold MeasurableAdaptiveProtocol.copiesBefore
      rwa [← Nat.Ico_zero_eq_range]
    simp_rw [hT_eq]
    have hmono : Monotone (fun T : ℕ => fun ω : Path P'.Ω => (P'.copiesBefore T ω : ENNReal)) := by
      intro T₁ T₂ hT ω
      exact Nat.cast_le.mpr (Finset.sum_le_sum_of_subset (Finset.range_mono hT))
    have hmeas_cb : ∀ T : ℕ, Measurable (fun ω : Path P'.Ω => (P'.copiesBefore T ω : ENNReal)) := fun T =>
      measurable_from_top.comp (Finset.measurable_sum _ fun s _ => P'.measurable_stepCopies s)
    rw [← lintegral_iSup hmeas_cb hmono]
    unfold MeasurableAdaptiveProtocol.expectedCopiesENN
    refine lintegral_congr fun ω => P'.totalCopies_eq_iSup_copiesBefore ω
  have hcop_mono : ∀ ξ : M.Ξ, Monotone (fun T : ℕ => (M.atSeed ξ).remExpectedCopies S T 0 (rootHist (M.atSeed ξ).Ω)) := by
    intro ξ T₁ T₂ hT
    have hT_eq : ∀ T : ℕ, (M.atSeed ξ).remExpectedCopies S T 0 (rootHist (M.atSeed ξ).Ω) =
        ∫⁻ ω, ((M.atSeed ξ).copiesBefore T ω : ENNReal) ∂(M.atSeed ξ).pathMeasure S := by
      intro T
      rw [(M.atSeed ξ).remExpectedCopies_eq_lintegral_partialTraj S T T 0 (Nat.zero_add T) (rootHist (M.atSeed ξ).Ω),
        ← (M.atSeed ξ).lintegral_pathMeasure_frestrictLe S T ((M.atSeed ξ).measurable_histCopies T T 0 (Nat.zero_add T))]
      refine lintegral_congr fun ω => ?_
      have hc := (M.atSeed ξ).histCopies_of_unhalted T T 0 (Nat.zero_add T) ω (fun _ hs => absurd hs (Nat.not_lt_zero _))
      unfold MeasurableAdaptiveProtocol.copiesBefore
      rwa [← Nat.Ico_zero_eq_range]
    dsimp only
    rw [hT_eq T₁, hT_eq T₂]
    exact lintegral_mono fun ω => Nat.cast_le.mpr (Finset.sum_le_sum_of_subset (Finset.range_mono hT))
  have hcop_meas : ∀ T : ℕ, Measurable (fun ξ : M.Ξ => (M.atSeed ξ).remExpectedCopies S T 0 (rootHist (M.atSeed ξ).Ω)) := by
    intro T
    have hsub : (fun ξ : M.Ξ => (M.atSeed ξ).remExpectedCopies S T 0 (rootHist (M.atSeed ξ).Ω)) =
        (fun ξ : M.Ξ => M.toMeasurable.remExpectedCopies S T 1 (extendHist (Ω := M.shiftedΩ) 0 (rootHist M.shiftedΩ) ξ)) := by
      funext ξ
      have := (hrem_eq T 0 (extendHist (Ω := M.shiftedΩ) 0 (rootHist M.shiftedΩ) ξ) Set.univ).2
      rw [hunshift0 ξ] at this; exact this.symm
    rw [hsub]
    have hext : Measurable (fun ξ : M.Ξ => extendHist (Ω := M.shiftedΩ) 0 (rootHist M.shiftedΩ) ξ) := by
      refine measurable_pi_iff.mpr fun ⟨i, hi⟩ => ?_
      cases i with
      | zero => exact measurable_const
      | succ i' =>
          have hi0 : i' = 0 := by have := Finset.mem_Iic.mp hi; omega
          subst hi0; exact measurable_id
    exact (M.toMeasurable.measurable_remExpectedCopies S T 1).comp hext
  have hcop_all : M.toMeasurable.expectedCopiesENN S =
      ∫⁻ ξ, (M.atSeed ξ).expectedCopiesENN S ∂M.seedMeasure := by
    rw [hcop_sup M.toMeasurable]
    have hshift_sup : ⨆ T : ℕ, M.toMeasurable.remExpectedCopies S T 0 (rootHist M.toMeasurable.Ω) =
        ⨆ T : ℕ, M.toMeasurable.remExpectedCopies S (T + 1) 0 (rootHist M.shiftedΩ) := by
      apply le_antisymm
      · refine iSup_le fun T => ?_
        cases T with
        | zero => exact bot_le
        | succ T' => exact le_iSup (fun n => M.toMeasurable.remExpectedCopies S (n + 1) 0 (rootHist M.shiftedΩ)) T'
      · refine iSup_le fun T => le_iSup (fun n => M.toMeasurable.remExpectedCopies S n 0 (rootHist M.toMeasurable.Ω)) (T + 1)
    rw [hshift_sup]
    simp_rw [hrem0_cop]
    change ⨆ T, ∫⁻ ξ, (M.atSeed ξ).remExpectedCopies S T 0 (rootHist (M.atSeed ξ).Ω) ∂M.seedMeasure = _
    rw [← lintegral_iSup hcop_meas (fun T₁ T₂ hT ξ => hcop_mono ξ hT)]
    refine lintegral_congr fun ξ => (hcop_sup (M.atSeed ξ)).symm
  exact ⟨hrem_eq, hcop_all, fun hE => mixAdaptive_eventProb_eq M S hE⟩

end ProtocolFunctors

/-! ## Section 3: Measurable Lower Bounds — Pauli Signs & Commuting Families (#1, #2, #3, #10a, #10b) -/

section PauliSignsMeasurable

/-- **1. Commuting Total-Copy Lower Bound (Measurable Adaptive Protocols, `app_batch.tex:2–25`):**
    `M ≥ 2` distinct non-identity commuting diagonal Paulis on `q = ⌈log₂(M + 1)⌉` qubits force
    expected copies `Ω(ε⁻² paperLog (M / δ))` for ANY `MeasurableAdaptiveProtocol` of ANY batch size `B`. -/
theorem commuting_total_copies_lb_measurable (M : ℕ) (hM : 2 ≤ M) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let q := Nat.clog 2 (M + 1)
    ∃ P : Fin M → PauliString q,
      (∀ i, P i ≠ (fun _ => .I)) ∧
      Function.Injective P ∧
      (∀ i j, pauliSymplectic (P i) (P j) = 0) ∧
      ∀ (B : ℕ) (prot : MeasurableAdaptiveProtocol (QubitVec q) (Fin M → ℝ) B),
        (∀ ρ : MState (QubitVec q), prot.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ)) →
        (∀ ρ : MState (QubitVec q), prot.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ)) →
        (∀ ρ : MState (QubitVec q),
          1 - δ ≤ prot.eventProb (AdaptiveBatchProtocol.iidSupply ρ) {v | pauliEstSuccess P ε ρ v}) →
        ∃ ρ : MState (QubitVec q),
          (1 / (3 * 3888 : ℝ)) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) ≤ prot.expectedCopies ρ := by
  classical
  intro q
  have hMlt : M + 1 ≤ 2 ^ q := Nat.le_pow_clog (by norm_num) (M + 1)
  let P : Fin M → PauliString q := fun j => diagPauliOfNat q (j.val + 1)
  have hneI : ∀ i : Fin M, P i ≠ (fun _ => .I) := fun i =>
    diagPauliOfNat_ne_id (by omega) (by omega)
  have hinj : Function.Injective P := by
    intro i j hij
    exact Fin.ext (by have := diagPauliOfNat_inj (by omega) (by omega) hij; omega)
  have hcomm : ∀ i j : Fin M, pauliSymplectic (P i) (P j) = 0 := by
    intro i j; unfold pauliSymplectic pauli1Symplectic
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [P, diagPauliOfNat]; split_ifs <;> decide
  refine ⟨P, hneI, hinj, hcomm, ?_⟩
  intro B prot hterm hfin hsucc
  have hcard : (Fintype.card (QubitVec q) : ℝ) = (2 ^ q : ℝ) := by
    simp [Fintype.card_pi, Fintype.card_fin]
  have h2q_pos : (0 : ℝ) < (2 ^ q : ℝ) := by positivity
  let p₀ : ProbDistribution (QubitVec q) := ProbDistribution.mk'
    (fun _ => (2 ^ q : ℝ)⁻¹)
    (fun _ => inv_nonneg.mpr h2q_pos.le)
    (by simp [h2q_pos.ne'])
  let pAlt : Fin M → ProbDistribution (QubitVec q) := fun j => ProbDistribution.mk'
    (fun x => (1 + 3 * ε * diagPauliChar q (j.val + 1) x) / (2 ^ q : ℝ))
    (fun x => by
      apply div_nonneg _ h2q_pos.le
      have hsq := diagPauliChar_sq q (j.val + 1) x
      have hge : -1 ≤ diagPauliChar q (j.val + 1) x := by nlinarith
      nlinarith)
    (by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_diagPauliChar_eq_zero (by omega) (by omega), mul_zero, add_zero]
      simp [h2q_pos.ne'])
  let ρFam : Option (Fin M) → MState (QubitVec q) := fun
    | none => MState.ofClassical p₀
    | some j => MState.ofClassical (pAlt j)
  let μFam : Option (Fin M) → Fin M → ℝ := fun o k => (ρFam o).exp_val (pauliHerm (P k))
  have hexp_cl : ∀ (p : ProbDistribution (QubitVec q)) (k : Fin M),
      (MState.ofClassical p).exp_val (pauliHerm (P k)) =
        ∑ x : QubitVec q, (p x : ℝ) * diagPauliChar q (k.val + 1) x := by
    intro p k
    change Complex.re ((MState.ofClassical p).m * pauliMat (P k)).trace = _
    have htr : ((MState.ofClassical p).m * pauliMat (P k)).trace =
        ((∑ x : QubitVec q, (p x : ℝ) * diagPauliChar q (k.val + 1) x : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.m, MState.coe_ofClassical,
        HermitianMat.diagonal, pauliMat_diagPauliOfNat, P, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx]
      · simp
    rw [htr, Complex.ofReal_re]
  have hexp₀ : ∀ k : Fin M, (ρFam none).exp_val (pauliHerm (P k)) = 0 := by
    intro k; dsimp only [ρFam]; rw [hexp_cl]
    change ∑ x : QubitVec q, (2 ^ q : ℝ)⁻¹ * diagPauliChar q (k.val + 1) x = 0
    rw [← Finset.mul_sum, sum_diagPauliChar_eq_zero (by omega) (by omega), mul_zero]
  have hexpAlt : ∀ j k : Fin M, (ρFam (some j)).exp_val (pauliHerm (P k)) = if j = k then 3 * ε else 0 := by
    intro j k; dsimp only [ρFam]; rw [hexp_cl]
    have hsum : ∑ x : QubitVec q,
        ((1 + 3 * ε * diagPauliChar q (j.val + 1) x) / (2 ^ q : ℝ)) * diagPauliChar q (k.val + 1) x =
        (2 ^ q : ℝ)⁻¹ * (∑ x : QubitVec q, diagPauliChar q (k.val + 1) x) +
        (3 * ε / (2 ^ q : ℝ)) * ∑ x : QubitVec q,
          diagPauliChar q (j.val + 1) x * diagPauliChar q (k.val + 1) x := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    change ∑ x : QubitVec q,
      ((1 + 3 * ε * diagPauliChar q (j.val + 1) x) / (2 ^ q : ℝ)) * diagPauliChar q (k.val + 1) x = _
    rw [hsum, sum_diagPauliChar_eq_zero (by omega) (by omega), mul_zero, zero_add,
      sum_diagPauliChar_mul (by omega) (by omega)]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]; field_simp [h2q_pos.ne']
    · have hne' : j.val ≠ k.val := fun h => hjk (Fin.ext h); simp [hjk, hne']
  have hfin_lb : ∀ (Q : AdaptiveBatchProtocol (QubitVec q) (Fin M → ℝ) B),
      (∀ o : Option (Fin M),
        1 - δ ≤ @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam o)))
          (fun τ => ∀ k : Fin M, |AdaptiveBatchProtocol.transcriptOut τ k - μFam o k| ≤ ε)
          (Classical.decPred _)) →
      ∃ j : Fin M, (1 / 3888 : ℝ) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) ≤ Q.expectedCopies (ρFam (some j)) := by
    intro Q hQ
    let law0 := Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam none))
    let lawAlt : Fin M → ProbDistribution Q.Transcript :=
      fun j => Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam (some j)))
    let E₀ : Q.Transcript → Prop := fun t => ∀ k : Fin M, |AdaptiveBatchProtocol.transcriptOut t k - μFam none k| ≤ ε
    let EAlt : Fin M → Q.Transcript → Prop :=
      fun j t => ∀ k : Fin M, |AdaptiveBatchProtocol.transcriptOut t k - μFam (some j) k| ≤ ε
    have hdisj_alt : ∀ j k : Fin M, j ≠ k → ∀ t, ¬ (EAlt j t ∧ EAlt k t) := by
      intro j k hjk t ⟨hj, hk⟩
      have h1 := hj j; have h2 := hk j
      dsimp only [μFam] at h1 h2
      rw [hexpAlt j j, ite_eq_left_iff.mpr fun h => (h rfl).elim] at h1
      rw [hexpAlt k j, ite_eq_right_iff.mpr fun h => (hjk h.symm).elim] at h2
      rw [abs_le] at h1 h2; linarith
    have hdisj_zero : ∀ j : Fin M, ∀ t, ¬ (EAlt j t ∧ E₀ t) := by
      intro j t ⟨hj, h0⟩
      have h1 := hj j; have h2 := h0 j
      dsimp only [μFam] at h1 h2
      rw [hexpAlt j j, ite_eq_left_iff.mpr fun h => (h rfl).elim] at h1
      rw [hexp₀ j] at h2
      rw [abs_le] at h1 h2; linarith
    have hsum_le_δ : ∑ j : Fin M, probEvent law0 (EAlt j) ≤ δ := by
      have hdisj_ev : ∀ j k : Fin M, j ≠ k → Disjoint (Finset.univ.filter (EAlt j)) (Finset.univ.filter (EAlt k)) := by
        intro j k hjk
        rw [Finset.disjoint_left]; intro t hj hk
        exact hdisj_alt j k hjk t ⟨(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2⟩
      have hbi : ∑ j : Fin M, probEvent law0 (EAlt j) =
          ∑ t ∈ Finset.univ.biUnion (fun j : Fin M => Finset.univ.filter (EAlt j)), (law0 t : ℝ) := by
        unfold probEvent
        rw [Finset.sum_biUnion (fun j _ k _ hjk => hdisj_ev j k hjk)]
      rw [hbi]
      have hsub : Finset.univ.biUnion (fun j : Fin M => Finset.univ.filter (EAlt j)) ⊆
          Finset.univ.filter (fun t => ¬ E₀ t) := by
        intro t ht
        rcases Finset.mem_biUnion.mp ht with ⟨j, _, hj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun h0 => hdisj_zero j t ⟨(Finset.mem_filter.mp hj).2, h0⟩⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => prob_nonneg law0 t
      have hc : probEvent law0 (fun t => ¬ E₀ t) = 1 - probEvent law0 E₀ := probEvent_compl law0 E₀
      have hs0 : 1 - δ ≤ probEvent law0 E₀ := by convert hQ none
      have hfil : ∑ t ∈ Finset.univ.filter (fun t => ¬ E₀ t), (law0 t : ℝ) = probEvent law0 (fun t => ¬ E₀ t) := by
        unfold probEvent; rfl
      linarith only [hle, hfil, hc, hs0]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hex_j : ∃ j : Fin M, probEvent law0 (EAlt j) ≤ δ / (M : ℝ) := by
      by_contra hall; push Not at hall
      have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hne fun j _ => hall j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hM_pos.ne'] at hlt
      linarith
    rcases hex_j with ⟨j, hj_le⟩
    refine ⟨j, ?_⟩
    -- Single-copy KL(pAlt j ‖ p₀) ≤ 9 ε².
    have hkl1 : klDiv (pAlt j) p₀ ≤ 9 * ε ^ 2 := by
      unfold klDiv
      have hterm : ∀ x : QubitVec q,
          (if (pAlt j x : ℝ) = 0 then (0 : ℝ) else (pAlt j x : ℝ) * Real.log ((pAlt j x : ℝ) / (p₀ x : ℝ))) ≤
          (1 / (2 ^ q : ℝ)) * (3 * ε * diagPauliChar q (j.val + 1) x + 9 * ε ^ 2) := by
        intro x
        set c := diagPauliChar q (j.val + 1) x
        have hcsq : c ^ 2 = 1 := diagPauliChar_sq q (j.val + 1) x
        have hcge : -1 ≤ c := by nlinarith
        have hcle : c ≤ 1 := by nlinarith
        have hp_pos : (0 : ℝ) < (pAlt j x : ℝ) := by
          change 0 < (1 + 3 * ε * c) / (2 ^ q : ℝ); apply div_pos _ h2q_pos; nlinarith
        simp only [hp_pos.ne', ↓reduceIte]
        have hrat : (pAlt j x : ℝ) / (p₀ x : ℝ) = 1 + 3 * ε * c := by
          change ((1 + 3 * ε * c) / (2 ^ q : ℝ)) / (2 ^ q : ℝ)⁻¹ = _
          field_simp [h2q_pos.ne']
        rw [hrat]
        have hlog : Real.log (1 + 3 * ε * c) ≤ 3 * ε * c := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + 3 * ε * c by nlinarith)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have halg : ((1 + 3 * ε * c) / (2 ^ q : ℝ)) * (3 * ε * c) =
            (1 / (2 ^ q : ℝ)) * (3 * ε * c + 9 * ε ^ 2 * c ^ 2) := by ring
        rw [hcsq, mul_one] at halg
        exact hmul.trans_eq halg
      calc ∑ x : QubitVec q, _
          ≤ ∑ x : QubitVec q, (1 / (2 ^ q : ℝ)) * (3 * ε * diagPauliChar q (j.val + 1) x + 9 * ε ^ 2) :=
            Finset.sum_le_sum fun x _ => hterm x
        _ = (1 / (2 ^ q : ℝ)) * (3 * ε * (∑ x : QubitVec q, diagPauliChar q (j.val + 1) x) +
              (2 ^ q : ℝ) * (9 * ε ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, hcard]
        _ = 9 * ε ^ 2 := by
            rw [sum_diagPauliChar_eq_zero (by omega) (by omega), mul_zero, zero_add]
            field_simp [h2q_pos.ne']
    have hp0_pos : ∀ x : QubitVec q, 0 < (p₀ x : ℝ) := fun _ => inv_pos.mpr h2q_pos
    have hnpow_eq : ∀ (p : ProbDistribution (QubitVec q)) (k : ℕ),
        MState.ofClassical p ⊗ᴹ^ k = MState.ofClassical (probProdPi (fun _ : Fin k => p)) := by
      intro p k
      apply MState.ext; apply HermitianMat.ext; ext x y
      simp only [MState.npow, MState.piProd, Matrix.piProd, MState.m, MState.coe_ofClassical,
        HermitianMat.diagonal, probProdPi_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · change (∏ i : Fin k, Matrix.diagonal (fun a : QubitVec q => ((p a : ℝ) : ℂ)) (x i) (y i)) =
          Matrix.diagonal (fun a : Fin k → QubitVec q => ((∏ i : Fin k, (p (a i) : ℝ) : ℝ) : ℂ)) x y
        rw [Matrix.diagonal_apply_ne _ hxy]
        obtain ⟨i, hi⟩ : ∃ i : Fin k, x i ≠ y i := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)
    have hac_step : ∀ (k : ℕ) (hk : k ≤ B) (m_out : ℕ) (Λ : POVM (Fin m_out) (Fin k → QubitVec q)),
        AbsCont (Λ.measure (AdaptiveBatchProtocol.iidSupply (ρFam (some j)) k hk))
          (Λ.measure (AdaptiveBatchProtocol.iidSupply (ρFam none) k hk)) := by
      intro k _ m_out Λ
      change AbsCont (Λ.measure (MState.ofClassical (pAlt j) ⊗ᴹ^ k)) (Λ.measure (MState.ofClassical p₀ ⊗ᴹ^ k))
      rw [hnpow_eq, hnpow_eq]
      exact absCont_measure_of_posDef Λ _ _ (by
        rw [← hnpow_eq]
        refine npow_posDef ?_ k
        change (Matrix.diagonal fun x : QubitVec q => ((p₀ x : ℝ) : ℂ)).PosDef
        rw [Matrix.posDef_diagonal_iff]
        intro x; exact_mod_cast hp0_pos x)
    have hkl_step : ∀ (k : ℕ) (hk : k ≤ B) (m_out : ℕ) (Λ : POVM (Fin m_out) (Fin k → QubitVec q)),
        klDiv (Λ.measure (AdaptiveBatchProtocol.iidSupply (ρFam (some j)) k hk))
          (Λ.measure (AdaptiveBatchProtocol.iidSupply (ρFam none) k hk)) ≤ (9 * ε ^ 2) * (k : ℝ) := by
      intro k _ m_out Λ
      change klDiv (Λ.measure (MState.ofClassical (pAlt j) ⊗ᴹ^ k)) (Λ.measure (MState.ofClassical p₀ ⊗ᴹ^ k)) ≤ _
      rw [hnpow_eq, hnpow_eq]
      have hac1 : AbsCont (pAlt j) p₀ := fun x h0 => False.elim ((hp0_pos x).ne' h0)
      have hac_k : AbsCont (probProdPi (fun _ : Fin k => pAlt j)) (probProdPi (fun _ : Fin k => p₀)) := by
        intro x h0; rw [probProdPi_apply] at h0
        rcases Finset.prod_eq_zero_iff.mp h0 with ⟨c, _, hc0⟩
        exact False.elim ((hp0_pos (x c)).ne' hc0)
      calc klDiv _ _ ≤ klDiv (probProdPi (fun _ : Fin k => pAlt j)) (probProdPi (fun _ : Fin k => p₀)) :=
            povm_classical_kl_le Λ _ _ hac_k
        _ = ∑ _c : Fin k, klDiv (pAlt j) p₀ := kl_prodPi _ _ (fun _ => hac1)
        _ = (k : ℝ) * klDiv (pAlt j) p₀ := by simp
        _ ≤ (k : ℝ) * (9 * ε ^ 2) := mul_le_mul_of_nonneg_left hkl1 (Nat.cast_nonneg k)
        _ = (9 * ε ^ 2) * (k : ℝ) := mul_comm _ _
    have hchain := AdaptiveBatchProtocol.adaptive_kl_chain_rule Q
      (AdaptiveBatchProtocol.iidSupply (ρFam (some j))) (AdaptiveBatchProtocol.iidSupply (ρFam none))
      (9 * ε ^ 2) hac_step hkl_step
    have hac_full := AdaptiveBatchProtocol.transcriptLaw_absCont Q
      (AdaptiveBatchProtocol.iidSupply (ρFam (some j))) (AdaptiveBatchProtocol.iidSupply (ρFam none)) hac_step
    have hdpi := binary_dpi_kl hac_full (EAlt j)
    have ha_ge : 1 - δ ≤ probEvent (lawAlt j) (EAlt j) := by convert hQ (some j)
    have hMd_ge4 : (4 : ℝ) ≤ (M : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]; have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hb0_pos : 0 < δ / (M : ℝ) := div_pos hδ0 hM_pos
    have hb0_le : δ / (M : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hM_pos]; have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hb_pos : 0 < probEvent law0 (EAlt j) := by
      by_contra hle; push Not at hle
      have hb0 : probEvent law0 (EAlt j) = 0 := le_antisymm hle (probEvent_nonneg _ _)
      have hq0 : ∀ t ∈ Finset.univ.filter (EAlt j), (law0 t : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp hb0
      have ha0 : probEvent (lawAlt j) (EAlt j) = 0 :=
        Finset.sum_eq_zero fun t ht => hac_full t (hq0 t ht)
      linarith
    have hbin := binaryKL_ge_of_gap (a := probEvent (lawAlt j) (EAlt j)) (b := probEvent law0 (EAlt j))
      (b₀ := δ / (M : ℝ)) (probEvent_nonneg _ _) (probEvent_le_one _ _) hb_pos hj_le
      (by linarith) (by linarith)
    have hlog_eq : Real.log (1 / (δ / (M : ℝ))) = Real.log ((M : ℝ) / δ) := by
      congr 1; field_simp [hδ0.ne', hM_pos.ne']
    rw [hlog_eq] at hbin
    have hhalf := half_paperLog_le_log (by linarith : (2 : ℝ) ≤ (M : ℝ) / δ)
    have hkl_all : (1 / 432 : ℝ) * paperLog ((M : ℝ) / δ) ≤ (9 * ε ^ 2) * Q.expectedCopies (ρFam (some j)) := by
      have : (1 / 216 : ℝ) * Real.log ((M : ℝ) / δ) ≤ (9 * ε ^ 2) * Q.expectedCopies (ρFam (some j)) :=
        (hbin.trans hdpi).trans hchain
      linarith
    have hε2_eq : 1 / ε ^ 2 = ε ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
    rw [← hε2_eq]
    have hdiv := (div_le_iff₀' (by positivity : (0 : ℝ) < 9 * ε ^ 2)).mpr hkl_all
    have hrew : (1 / 432 : ℝ) * paperLog ((M : ℝ) / δ) / (9 * ε ^ 2) =
        (1 / 3888 : ℝ) * (1 / ε ^ 2) * paperLog ((M : ℝ) / δ) := by field_simp [hε0.ne']; ring
    rw [hrew] at hdiv
    exact hdiv
  -- Apply `exists_ge_div_three_of_forall_eta` over `Option (Fin M)`.
  have hall_eta : ∀ η : ℝ, 0 < η → ∃ o : Option (Fin M),
      (1 / 3888 : ℝ) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) ≤ 3 * (prot.expectedCopies (ρFam o) + η) := by
    intro η hη
    obtain ⟨Q, hQ_acc, hQ_cop⟩ := lift_finite_vector_lb prot ρFam μFam hδ0 hδ1
      (fun o => hterm (ρFam o)) (fun o => hfin (ρFam o)) (fun o => hsucc (ρFam o)) hη
    obtain ⟨j, hj⟩ := hfin_lb Q hQ_acc
    exact ⟨some j, hj.trans (hQ_cop (some j))⟩
  obtain ⟨o, ho⟩ := exists_ge_div_three_of_forall_eta (fun o => prot.expectedCopies (ρFam o))
    ((1 / 3888 : ℝ) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ)) hall_eta
  refine ⟨ρFam o, ?_⟩
  linarith

/-- **2. Proposition I.1 (`prop_sign_kl`, Measurable Adaptive Protocols, `app_signs.tex:14`):**
    Black-box lift of `prop_sign_kl` to ANY `MeasurableAdaptiveProtocol` of ANY batch size `B`! -/
theorem prop_sign_kl_measurable (M : ℕ) (hM : 2 ≤ M) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (n : ℕ) (_ : n ≤ M) (P : Fin M → PauliString n)
      (ρ : (Fin M → Bool) → MState (QubitVec n)),
      (∀ s₁ s₂ Q, |(ρ s₁).exp_val (pauliHerm Q)| = |(ρ s₂).exp_val (pauliHerm Q)|) ∧
      ∀ (B : ℕ) (prot : MeasurableAdaptiveProtocol (QubitVec n) (Fin M → ℝ) B),
        (∀ s : Fin M → Bool, prot.terminatesAS (AdaptiveBatchProtocol.iidSupply (ρ s))) →
        (∀ s : Fin M → Bool, prot.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (ρ s))) →
        (∀ s : Fin M → Bool,
          1 - δ ≤ prot.eventProb (AdaptiveBatchProtocol.iidSupply (ρ s))
            {v | pauliEstSuccess P ε (ρ s) v}) →
        1 ≤ B ∧ ∃ s : Fin M → Bool,
          (1 / (3 * 10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) *
            max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ)) ≤ prot.expectedCopies (ρ s) := by
  obtain ⟨n, hnM, P, ρ, hmag, hbase⟩ := prop_sign_kl M hM hε0 hε1 hδ0 hδ1
  refine ⟨n, hnM, P, ρ, hmag, ?_⟩
  intro B prot hterm hfin hsucc
  let μ : (Fin M → Bool) → Fin M → ℝ := fun s i => (ρ s).exp_val (pauliHerm (P i))
  have hB1 : 1 ≤ B := by
    obtain ⟨Q, hQ_acc, _⟩ := lift_finite_vector_lb prot ρ μ hδ0 hδ1 hterm hfin hsucc one_pos
    exact (hbase B Q hQ_acc).1
  refine ⟨hB1, ?_⟩
  set LB : ℝ := (1 / (10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) *
    max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ))
  have hall_eta : ∀ η : ℝ, 0 < η → ∃ s : Fin M → Bool, LB ≤ 3 * (prot.expectedCopies (ρ s) + η) := by
    intro η hη
    obtain ⟨Q, hQ_acc, hQ_cop⟩ := lift_finite_vector_lb prot ρ μ hδ0 hδ1 hterm hfin hsucc hη
    obtain ⟨_, s, hs⟩ := hbase B Q hQ_acc
    exact ⟨s, hs.trans (hQ_cop s)⟩
  obtain ⟨s, hs⟩ := exists_ge_div_three_of_forall_eta (fun s => prot.expectedCopies (ρ s)) LB hall_eta
  refine ⟨s, ?_⟩
  have hrew : (1 / (3 * 10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) *
      max 1 (min (M : ℝ) (ε ^ (-2 : ℤ)) / (B : ℝ)) = LB / 3 := by dsimp only [LB]; ring
  rw [hrew]; exact hs

/-- **3. Corollary I.2 (`cor_pair_benchmark`, Measurable Adaptive Protocols, `app_signs.tex:81`):**
    Matching upper & lower bounds `Θ(ε⁻² min(M, ε⁻²) paperLog(M / δ))` for `MeasurableAdaptiveProtocol`:
    Part 1 lifts both `B = 2` and `B = 1` lower bounds black-box; Parts 2 & 3 embed the finite
    upper-bound protocols cleanly via `finiteToMeasurable`. -/
theorem cor_pair_benchmark_measurable (M : ℕ) (hM : 2 ≤ M) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    -- Part 1: Matching lower bounds (adaptive pairs B = 2 and single-copy B = 1, even given all magnitudes)
    (∃ (n : ℕ) (_ : n ≤ M) (P : Fin M → PauliString n)
      (ρ : (Fin M → Bool) → MState (QubitVec n)),
      (∀ s₁ s₂ Q, |(ρ s₁).exp_val (pauliHerm Q)| = |(ρ s₂).exp_val (pauliHerm Q)|) ∧
      (∀ (prot : MeasurableAdaptiveProtocol (QubitVec n) (Fin M → ℝ) 2),
        (∀ s, prot.terminatesAS (AdaptiveBatchProtocol.iidSupply (ρ s))) →
        (∀ s, prot.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (ρ s))) →
        (∀ s, 1 - δ ≤ prot.eventProb (AdaptiveBatchProtocol.iidSupply (ρ s))
          {v | pauliEstSuccess P ε (ρ s) v}) →
        ∃ s, (1 / (6 * 10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * min (M : ℝ) (ε ^ (-2 : ℤ)) *
          paperLog ((M : ℝ) / δ) ≤ prot.expectedCopies (ρ s)) ∧
      (∀ (prot : MeasurableAdaptiveProtocol (QubitVec n) (Fin M → ℝ) 1),
        (∀ s, prot.terminatesAS (AdaptiveBatchProtocol.iidSupply (ρ s))) →
        (∀ s, prot.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (ρ s))) →
        (∀ s, 1 - δ ≤ prot.eventProb (AdaptiveBatchProtocol.iidSupply (ρ s))
          {v | pauliEstSuccess P ε (ρ s) v}) →
        ∃ s, (1 / (6 * 10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * min (M : ℝ) (ε ^ (-2 : ℤ)) *
          paperLog ((M : ℝ) / δ) ≤ prot.expectedCopies (ρ s))) ∧
    -- Part 2: Matching upper bound for adaptive pairs (B = 2, given only the list P)
    (∀ (n : ℕ) (P : Fin M → PauliString n),
      ∃ prot : MeasurableAdaptiveProtocol (QubitVec n) (Fin M → ℝ) 2,
        ∀ ρ : MState (QubitVec n),
          prot.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) ∧
          prot.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ) ∧
          1 - δ ≤ prot.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
            {v | pauliEstSuccess P ε ρ v} ∧
          prot.expectedCopies ρ ≤ 2000 * ε ^ (-2 : ℤ) * min (M : ℝ) (ε ^ (-2 : ℤ)) *
            paperLog ((M : ℝ) / δ)) ∧
    -- Part 3: Matching upper bound for single-copy measurements (B = 1, given exact magnitudes)
    (∀ (n : ℕ) (P : Fin M → PauliString n) (mags : Fin M → ℝ),
      ∃ prot : MeasurableAdaptiveProtocol (QubitVec n) (Fin M → ℝ) 1,
        ∀ ρ : MState (QubitVec n),
          (∀ i, |ρ.exp_val (pauliHerm (P i))| = mags i) →
          prot.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) ∧
          prot.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ) ∧
          1 - δ ≤ prot.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
            {v | pauliEstSuccess P ε ρ v} ∧
          prot.expectedCopies ρ ≤ 2000 * ε ^ (-2 : ℤ) * min (M : ℝ) (ε ^ (-2 : ℤ)) *
            paperLog ((M : ℝ) / δ)) := by
  obtain ⟨⟨n, hnM, P, ρ, hmag, hlb2, hlb1⟩, hub2, hub1⟩ := cor_pair_benchmark M hM hε0 hε1 hδ0 hδ1
  let μ : (Fin M → Bool) → Fin M → ℝ := fun s i => (ρ s).exp_val (pauliHerm (P i))
  set LB : ℝ := (1 / (2 * 10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * min (M : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((M : ℝ) / δ)
  have hLB3 : (1 / (6 * 10 ^ 9 : ℝ)) * ε ^ (-2 : ℤ) * min (M : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((M : ℝ) / δ) = LB / 3 := by
    dsimp only [LB]; ring
  refine ⟨⟨n, hnM, P, ρ, hmag, ?_, ?_⟩, ?_, ?_⟩
  · intro prot hterm hfin hsucc
    obtain ⟨s, hs⟩ := exists_ge_div_three_of_forall_eta (fun s => prot.expectedCopies (ρ s)) LB fun η hη => by
      obtain ⟨Q, hQ_acc, hQ_cop⟩ := lift_finite_vector_lb prot ρ μ hδ0 hδ1 hterm hfin hsucc hη
      obtain ⟨s, hs⟩ := hlb2 Q hQ_acc
      exact ⟨s, hs.trans (hQ_cop s)⟩
    exact ⟨s, hLB3.symm ▸ hs⟩
  · intro prot hterm hfin hsucc
    obtain ⟨s, hs⟩ := exists_ge_div_three_of_forall_eta (fun s => prot.expectedCopies (ρ s)) LB fun η hη => by
      obtain ⟨Q, hQ_acc, hQ_cop⟩ := lift_finite_vector_lb prot ρ μ hδ0 hδ1 hterm hfin hsucc hη
      obtain ⟨s, hs⟩ := hlb1 Q hQ_acc
      exact ⟨s, hs.trans (hQ_cop s)⟩
    exact ⟨s, hLB3.symm ▸ hs⟩
  · intro n' P'
    obtain ⟨Q, hQ⟩ := hub2 n' P'
    refine ⟨finiteToMeasurable (fun _ => 0) Q, fun ρ => ?_⟩
    obtain ⟨hterm, hfin, hcop, hev⟩ := finiteToMeasurable_props (fun _ => 0) Q (AdaptiveBatchProtocol.iidSupply ρ)
    refine ⟨hterm, hfin, ?_, ?_⟩
    · rw [hev (measurableSet_pauliEstSuccess P' ε ρ)]
      exact (hQ ρ).1
    · change (finiteToMeasurable (fun _ => 0) Q).expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply ρ) ≤ _
      rw [hcop]; exact (hQ ρ).2
  · intro n' P' mags
    obtain ⟨Q, hQ⟩ := hub1 n' P' mags
    refine ⟨finiteToMeasurable (fun _ => 0) Q, fun ρ hρ => ?_⟩
    obtain ⟨hterm, hfin, hcop, hev⟩ := finiteToMeasurable_props (fun _ => 0) Q (AdaptiveBatchProtocol.iidSupply ρ)
    refine ⟨hterm, hfin, ?_, ?_⟩
    · rw [hev (measurableSet_pauliEstSuccess P' ε ρ)]
      exact (hQ ρ hρ).1
    · change (finiteToMeasurable (fun _ => 0) Q).expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply ρ) ≤ _
      rw [hcop]; exact (hQ ρ hρ).2

/-- Adaptive single-copy (`B = 1`) measurable lower bound on `m ≥ 1` pairwise anticommuting
    block Paulis `blockPauli m` (`Ω(m ε⁻² paperLog (1 / δ))`). -/
theorem anticomm_singles_lb_measurable (m : ℕ) (hm : 1 ≤ m) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (prot : MeasurableAdaptiveProtocol (QubitVec ((m + 1) / 2)) (Fin m → ℝ) 1)
    (hterm : ∀ ρ : MState (QubitVec ((m + 1) / 2)), prot.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ))
    (hfin : ∀ ρ : MState (QubitVec ((m + 1) / 2)), prot.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ))
    (hsucc : ∀ ρ : MState (QubitVec ((m + 1) / 2)),
      1 - δ ≤ prot.eventProb (AdaptiveBatchProtocol.iidSupply ρ) {v | pauliEstSuccess (blockPauli m) ε ρ v}) :
    ∃ ρ : MState (QubitVec ((m + 1) / 2)),
      (1 / (3 * 10 ^ 6 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ prot.expectedCopies ρ := by
  classical
  let q := (m + 1) / 2
  let P : Fin m → PauliString q := blockPauli m
  have hu : |(0 : ℝ)| ≤ 3 / 4 := by norm_num
  have hv : |3 * ε| ≤ 3 / 4 := by rw [abs_of_pos (by positivity)]; linarith
  let ρFam : Option (Fin m) → MState (QubitVec q) := fun
    | none => MState.uniform
    | some i => singlePauliState m (3 * ε) hv i
  let μFam : Option (Fin m) → Fin m → ℝ := fun o j => (ρFam o).exp_val (pauliHerm (P j))
  have hρ₀_eq : ∀ i : Fin m, singlePauliState m 0 hu i = ρFam none := fun i => singlePauliState_zero_eq_uniform m i
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_ge : (1 / 2 : ℝ) * paperLog (1 / δ) ≤ Real.log (1 / δ) :=
    half_paperLog_le_log (by rw [le_div_iff₀ hδ0]; linarith)
  have hε2_eq : 1 / ε ^ 2 = ε ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
  have hfin_lb : ∀ (Q : AdaptiveBatchProtocol (QubitVec q) (Fin m → ℝ) 1),
      (∀ o : Option (Fin m),
        1 - δ ≤ @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam o)))
          (fun τ => ∀ j : Fin m, |AdaptiveBatchProtocol.transcriptOut τ j - μFam o j| ≤ ε)
          (Classical.decPred _)) →
      (1 / (10 ^ 6 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ Q.expectedCopies (ρFam none) := by
    intro Q hQ
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have havg_kl :
        probExpect (ProbDistribution.uniform : ProbDistribution (Fin m))
          (fun i => klDiv (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam none)))
            (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam (some i))))) ≤
        (36 * ε ^ 2 / (m : ℝ)) * Q.expectedCopies (ρFam none) := by
      apply AdaptiveBatchProtocol.adaptive_kl_chain_rule_avg
        (ProbDistribution.uniform : ProbDistribution (Fin m)) Q
        (AdaptiveBatchProtocol.iidSupply (ρFam none))
        (fun i => AdaptiveBatchProtocol.iidSupply (ρFam (some i)))
        (36 * ε ^ 2 / (m : ℝ))
      · intro i k _ _ Λ
        exact absCont_measure_of_posDef Λ _ _ (npow_posDef (singlePauliState_posDef m (3 * ε) hv i) k)
      · intro k hk m_out Λ
        simp only [probExpect, ProbDistribution.uniform, ProbDistribution.funlike_apply,
          one_div, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
          AdaptiveBatchProtocol.iidSupply]
        have hstep := singlePauli_kl_sum_le (m := m) (K := k) (by omega) hu hv (Or.inl hk) Λ
        simp_rw [hρ₀_eq] at hstep
        have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) := by interval_cases k <;> norm_num
        have h36 : 4 * (k : ℝ) ^ 2 * (0 - 3 * ε) ^ 2 ≤ 36 * ε ^ 2 * (k : ℝ) := by
          have : (0 - 3 * ε) ^ 2 = 9 * ε ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg ε]
        calc (m : ℝ)⁻¹ * ∑ i : Fin m, _
            ≤ (m : ℝ)⁻¹ * (4 * (k : ℝ) ^ 2 * (0 - 3 * ε) ^ 2) := mul_le_mul_of_nonneg_left hstep (by positivity)
          _ ≤ (m : ℝ)⁻¹ * (36 * ε ^ 2 * (k : ℝ)) := mul_le_mul_of_nonneg_left h36 (by positivity)
          _ = (36 * ε ^ 2 / (m : ℝ)) * (k : ℝ) := by ring
    let E₀ : Q.Transcript → Prop := fun t => ∀ j : Fin m, |AdaptiveBatchProtocol.transcriptOut t j - μFam none j| ≤ ε
    have hper_lb : ∀ i : Fin m, (1 / 216 : ℝ) * Real.log (1 / δ) ≤
        klDiv (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam none)))
          (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam (some i)))) := by
      intro i
      have hac : AbsCont (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam none)))
          (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam (some i)))) :=
        AdaptiveBatchProtocol.transcriptLaw_absCont Q _ _ fun k _ _ Λ =>
          absCont_measure_of_posDef Λ _ _ (npow_posDef (singlePauliState_posDef m (3 * ε) hv i) k)
      have hdpi := binary_dpi_kl hac E₀
      have ha_ge : 1 - δ ≤ probEvent (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam none))) E₀ := by
        convert hQ none
      have hdisj : ∀ t, E₀ t → ¬ (∀ j : Fin m, |AdaptiveBatchProtocol.transcriptOut t j - μFam (some i) j| ≤ ε) := by
        intro t h0 hi
        have h0i := h0 i; have hii := hi i
        dsimp only [μFam, ρFam, P] at h0i hii
        rw [← singlePauliState_zero_eq_uniform m i, singlePauliState_exp_val] at h0i
        rw [singlePauliState_exp_val] at hii
        simp only [↓reduceIte, abs_le] at h0i hii
        linarith
      have hb_le : probEvent (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam (some i)))) E₀ ≤ δ := by
        have hsub := probEvent_mono (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam (some i)))) hdisj
        rw [probEvent_compl] at hsub
        have hsi : 1 - δ ≤ probEvent (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam (some i))))
            (fun t => ∀ j : Fin m, |AdaptiveBatchProtocol.transcriptOut t j - μFam (some i) j| ≤ ε) := by
          convert hQ (some i)
        linarith
      have hb_pos : 0 < probEvent (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam (some i)))) E₀ := by
        by_contra hle; push Not at hle
        have hb0 : probEvent (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam (some i)))) E₀ = 0 :=
          le_antisymm hle (probEvent_nonneg _ _)
        have hq0 : ∀ t ∈ Finset.univ.filter E₀, (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam (some i))) t : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp hb0
        have ha0 : probEvent (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam none))) E₀ = 0 :=
          Finset.sum_eq_zero fun t ht => hac t (hq0 t ht)
        linarith
      have hbin := binaryKL_ge_of_gap
        (a := probEvent (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam none))) E₀)
        (b := probEvent (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam (some i)))) E₀) (b₀ := δ)
        (probEvent_nonneg _ _) (probEvent_le_one _ _) hb_pos hb_le (by linarith) (by linarith)
      exact hbin.trans hdpi
    have havg_lb : (1 / 216 : ℝ) * Real.log (1 / δ) ≤ (36 * ε ^ 2 / (m : ℝ)) * Q.expectedCopies (ρFam none) := by
      have h1 : (1 / 216 : ℝ) * Real.log (1 / δ) ≤
          probExpect (ProbDistribution.uniform : ProbDistribution (Fin m))
            (fun i => klDiv (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam none)))
              (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam (some i))))) := by
        calc (1 / 216 : ℝ) * Real.log (1 / δ)
            = probExpect (ProbDistribution.uniform : ProbDistribution (Fin m)) (fun _ => (1 / 216 : ℝ) * Real.log (1 / δ)) :=
              (probExpect_const _ _).symm
          _ ≤ _ := probExpect_mono _ hper_lb
      exact h1.trans havg_kl
    have hkl_p : (1 / 432 : ℝ) * paperLog (1 / δ) ≤ (36 * ε ^ 2 / (m : ℝ)) * Q.expectedCopies (ρFam none) := by
      linarith [hlog_ge, havg_lb]
    have hdiv := (div_le_iff₀' (by positivity : (0 : ℝ) < 36 * ε ^ 2 / (m : ℝ))).mpr hkl_p
    have hrew : (1 / 432 : ℝ) * paperLog (1 / δ) / (36 * ε ^ 2 / (m : ℝ)) =
        (1 / 15552 : ℝ) * (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) := by
      rw [← hε2_eq]; field_simp [hε0.ne', hm_pos.ne']; ring
    rw [hrew] at hdiv
    have hp_pos : 0 < paperLog (1 / δ) := paperLog_pos _
    have hε2_pos : 0 < ε ^ (-2 : ℤ) := by rw [← hε2_eq]; positivity
    have hfac_pos : 0 < (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) := by positivity
    nlinarith
  refine ⟨ρFam none, ?_⟩
  have h1 : ∀ η : ℝ, 0 < η →
      (1 / (10 ^ 6 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ 3 * (prot.expectedCopies (ρFam none) + η) := by
    intro η hη
    obtain ⟨Q, hQ_acc, hQ_cop⟩ := lift_finite_vector_lb prot ρFam μFam hδ0 (by linarith)
      (fun o => hterm (ρFam o)) (fun o => hfin (ρFam o)) (fun o => hsucc (ρFam o)) hη
    exact (hfin_lb Q hQ_acc).trans (hQ_cop none)
  have h2 : (1 / (3 * 10 ^ 6 : ℝ)) * (m : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤
      prot.expectedCopies (ρFam none) := by
    apply le_of_forall_pos_le_add
    intro η hη
    have := h1 η hη
    linarith
  exact h2

/-- **10a. Fixed-List Singles & Private-Randomized Nonadaptive Pairs Lower Bound (`app_signs.tex:103–135`):**
    On the explicit list of `2n` pairwise anticommuting Majorana Paulis on `n` qubits (`n ≥ 1`,
    `0 < ε ≤ 1/4`, `0 < δ ≤ 1/3`):
    - ANY adaptive single-copy (`B = 1`) `MeasurableAdaptiveProtocol` requires `Ω(n ε⁻² paperLog (1 / δ))` copies;
    - ANY private-randomized nonadaptive pair schedule (`B = 2`, `MixNonadaptiveSchedule`) over an
      ARBITRARY seed probability space `(Ξ, ℱ_Ξ, ν)` requires `Ω(n ε⁻² paperLog (1 / δ))` copies! -/
theorem fixed_list_singles_nonadaptive_pairs_lb_measurable (n : ℕ) (hn : 1 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let P : Fin (2 * n) → PauliString n := majoranaPauli n
    (∀ i j : Fin (2 * n), i ≠ j → pauliSymplectic (P i) (P j) = 1) ∧
    (∀ prot : MeasurableAdaptiveProtocol (QubitVec n) (Fin (2 * n) → ℝ) 1,
      (∀ ρ : MState (QubitVec n), prot.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ)) →
      (∀ ρ : MState (QubitVec n), prot.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ)) →
      (∀ ρ : MState (QubitVec n),
        1 - δ ≤ prot.eventProb (AdaptiveBatchProtocol.iidSupply ρ) {v | pauliEstSuccess P ε ρ v}) →
      ∃ ρ : MState (QubitVec n),
        (1 / (3 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ prot.expectedCopies ρ) ∧
    (∀ M : MixNonadaptiveSchedule (QubitVec n) (Fin (2 * n) → ℝ) 2,
      (∀ ρ : MState (QubitVec n), M.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ)) →
      (∀ ρ : MState (QubitVec n), M.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ)) →
      (∀ ρ : MState (QubitVec n),
        1 - δ ≤ M.eventProb (AdaptiveBatchProtocol.iidSupply ρ) {v | pauliEstSuccess P ε ρ v}) →
      ∃ ρ : MState (QubitVec n),
        (1 / (10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ M.expectedCopies ρ) := by
  intro P
  have hdiv : (2 * n + 1) / 2 = n := by omega
  let eQ : QubitVec ((2 * n + 1) / 2) ≃ QubitVec n :=
    Equiv.arrowCongr (finCongr hdiv) (Equiv.refl Qubit)
  have hexp_eq : ∀ (ρ : MState (QubitVec ((2 * n + 1) / 2))) (i : Fin (2 * n)),
      ρ.exp_val (pauliHerm (blockPauli (2 * n) i)) =
        (ρ.relabel eQ.symm).exp_val (pauliHerm (P i)) := by
    intro ρ i
    rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
    congr 1
    simp only [MState.relabel_M, HermitianMat.mat_reindex, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [← Equiv.sum_comp eQ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp eQ]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    change pauliMat (blockPauli (2 * n) i) y x = pauliMat (majoranaPauli n i) (eQ y) (eQ x)
    simp only [pauliMat_apply]
    have hprod := Fintype.prod_equiv (finCongr hdiv)
      (fun r : Fin ((2 * n + 1) / 2) => pauli1Mat (blockPauli (2 * n) i r) (y r) (x r))
      (fun r : Fin n => pauli1Mat (majoranaPauli n i r) (eQ y r) (eQ x r))
      (fun r => by
        dsimp only [blockPauli, eQ, Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_apply, Function.comp_apply]
        simp only [Equiv.symm_apply_apply]
        congr 1)
    exact hprod
  have hset_eq : ∀ ρ : MState (QubitVec ((2 * n + 1) / 2)),
      {v | pauliEstSuccess (blockPauli (2 * n)) ε ρ v} =
        {v | pauliEstSuccess P ε (ρ.relabel eQ.symm) v} := by
    intro ρ; ext v
    simp only [Set.mem_ofPred_eq, pauliEstSuccess]
    refine forall_congr' fun i => by rw [hexp_eq ρ i]
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have hε2_pos : 0 < ε ^ (-2 : ℤ) := by rw [_root_.zpow_neg, zpow_two]; positivity
  have hp_pos : 0 < paperLog (1 / δ) := paperLog_pos _
  have hfac_pos : 0 < (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) := by positivity
  refine ⟨fun i j hij => majoranaPauli_symplectic_of_ne hij, ?_, ?_⟩
  · intro prot hterm hfin hsucc
    let prot' := prot.reindex eQ
    have hterm' : ∀ ρ, prot'.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) := fun ρ => by
      unfold MeasurableAdaptiveProtocol.terminatesAS
      rw [MeasurableAdaptiveProtocol.reindex_pathMeasure, batchSupplyRelabel_iid]
      exact hterm (ρ.relabel eQ.symm)
    have hfin' : ∀ ρ, prot'.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ) := fun ρ => by
      unfold MeasurableAdaptiveProtocol.hasFiniteCopies MeasurableAdaptiveProtocol.expectedCopiesENN
      rw [MeasurableAdaptiveProtocol.reindex_pathMeasure, batchSupplyRelabel_iid]
      exact hfin (ρ.relabel eQ.symm)
    have hsucc' : ∀ ρ, 1 - δ ≤ prot'.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
        {v | pauliEstSuccess (blockPauli (2 * n)) ε ρ v} := fun ρ => by
      unfold MeasurableAdaptiveProtocol.eventProb
      rw [MeasurableAdaptiveProtocol.reindex_pathMeasure, batchSupplyRelabel_iid, hset_eq ρ]
      exact hsucc (ρ.relabel eQ.symm)
    obtain ⟨ρ, hρ⟩ := anticomm_singles_lb_measurable (2 * n) (by omega) hε0 hε1 hδ0 hδ1 prot' hterm' hfin' hsucc'
    refine ⟨ρ.relabel eQ.symm, ?_⟩
    have hcop : prot'.expectedCopies ρ = prot.expectedCopies (ρ.relabel eQ.symm) := by
      unfold MeasurableAdaptiveProtocol.expectedCopies MeasurableAdaptiveProtocol.expectedCopiesSupply
        MeasurableAdaptiveProtocol.expectedCopiesENN
      rw [MeasurableAdaptiveProtocol.reindex_pathMeasure, batchSupplyRelabel_iid]; rfl
    rw [hcop, hcast] at hρ
    have hrew : (1 / (3 * 10 ^ 6 : ℝ)) * (2 * (n : ℝ)) * ε ^ (-2 : ℤ) * paperLog (1 / δ) =
        2 * ((1 / (3 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ)) := by ring
    rw [hrew] at hρ
    have hnn : 0 ≤ (1 / (3 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) := by positivity
    linarith only [hρ, hnn]
  · intro M hterm hfin hsucc
    let M' := M.reindex eQ
    have hterm' : ∀ ρ, M'.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) := fun ρ => by
      filter_upwards [hterm (ρ.relabel eQ.symm)] with ξ hξ
      dsimp only [M', MixNonadaptiveSchedule.reindex]
      unfold MeasurableAdaptiveProtocol.terminatesAS
      rw [MeasurableNonadaptiveProtocol.reindex_pathMeasure, batchSupplyRelabel_iid]
      exact hξ
    have hfin' : ∀ ρ, M'.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ) := fun ρ => by
      unfold MixNonadaptiveSchedule.hasFiniteCopies MixNonadaptiveSchedule.expectedCopiesENN
      dsimp only [M', MixNonadaptiveSchedule.reindex]
      have heq : (fun ξ => ((M.sched ξ).reindex eQ).toAdaptive.expectedCopiesENN (AdaptiveBatchProtocol.iidSupply ρ)) =
          (fun ξ => (M.sched ξ).toAdaptive.expectedCopiesENN (AdaptiveBatchProtocol.iidSupply (ρ.relabel eQ.symm))) := by
        funext ξ; unfold MeasurableAdaptiveProtocol.expectedCopiesENN
        rw [MeasurableNonadaptiveProtocol.reindex_pathMeasure, batchSupplyRelabel_iid]; rfl
      rw [heq]; exact hfin (ρ.relabel eQ.symm)
    have hsucc' : ∀ ρ, 1 - δ ≤ M'.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
        {v | pauliEstSuccess (blockPauli (2 * n)) ε ρ v} := fun ρ => by
      unfold MixNonadaptiveSchedule.eventProb
      dsimp only [M', MixNonadaptiveSchedule.reindex]
      have heq : (fun ξ => ((M.sched ξ).reindex eQ).toAdaptive.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
            {v | pauliEstSuccess (blockPauli (2 * n)) ε ρ v}) =
          (fun ξ => (M.sched ξ).toAdaptive.eventProb (AdaptiveBatchProtocol.iidSupply (ρ.relabel eQ.symm))
            {v | pauliEstSuccess P ε (ρ.relabel eQ.symm) v}) := by
        funext ξ; unfold MeasurableAdaptiveProtocol.eventProb
        rw [MeasurableNonadaptiveProtocol.reindex_pathMeasure, batchSupplyRelabel_iid, hset_eq ρ]; rfl
      rw [heq]; exact hsucc (ρ.relabel eQ.symm)
    obtain ⟨ρ, hρ⟩ := anticomm_mix_nonadaptive_pairs_lb (2 * n) (by omega) hε0 hε1 hδ0 hδ1 M' hterm' hfin' hsucc'
    refine ⟨ρ.relabel eQ.symm, ?_⟩
    have hcop : M'.expectedCopies ρ = M.expectedCopies (ρ.relabel eQ.symm) := by
      have henn : M'.expectedCopiesENN (AdaptiveBatchProtocol.iidSupply ρ) =
          M.expectedCopiesENN (AdaptiveBatchProtocol.iidSupply (ρ.relabel eQ.symm)) := by
        unfold MixNonadaptiveSchedule.expectedCopiesENN
        refine lintegral_congr fun ξ => ?_
        change ((M.sched ξ).reindex eQ).toAdaptive.expectedCopiesENN (AdaptiveBatchProtocol.iidSupply ρ) = _
        unfold MeasurableAdaptiveProtocol.expectedCopiesENN
        rw [MeasurableNonadaptiveProtocol.reindex_pathMeasure, batchSupplyRelabel_iid]; rfl
      exact congrArg ENNReal.toReal henn
    rw [hcop, hcast] at hρ
    have hrew : (1 / (10 ^ 6 : ℝ)) * (2 * (n : ℝ)) * ε ^ (-2 : ℤ) * paperLog (1 / δ) =
        2 * ((1 / (10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ)) := by ring
    rw [hrew] at hρ
    have hnn : 0 ≤ (1 / (10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) := by positivity
    linarith only [hρ, hnn]


private lemma threeBoundsList_apply_aux (n : ℕ) (hn : 16 ≤ n) (r : Fin (Nat.sqrt n / 2 + 1))
    (j : Fin (threeBoundsMs n r)) (a : Fin n) :
    threeBoundsList n hn (finProdFinEquiv ((threeBoundsRowEquiv n hn).symm ⟨r, j⟩, a)) =
      embedBlockColPauli (fun r' => (threeBoundsMs n r' + 1) / 2) (Nat.clog 2 n) r
        (blockPauli (threeBoundsMs n r) j) (diagPauliOfNat (Nat.clog 2 n) a.val) := by
  unfold threeBoundsList
  dsimp only
  rw [Equiv.symm_apply_apply]
  dsimp only
  rw [Equiv.apply_symm_apply]

private lemma threeBounds_ub_finite_meas (n : ℕ) (hn : 16 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let q := Nat.sqrt n / 2
    let nCol := Nat.clog 2 n
    let nTot := (∑ r : Fin (q + 1), (threeBoundsMs n r + 1) / 2) + nCol
    ∃ Q : AdaptiveBatchProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 2,
      ∀ ρ : MState (QubitVec nTot),
        1 - δ ≤ @protocolEventProb _ _ _ _ 2 Q ρ (pauliEstSuccess (threeBoundsList n hn) ε ρ) (Classical.decPred _) ∧
        Q.expectedCopies ρ ≤ 4000 * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) := by
  intro q nCol nTot
  obtain ⟨hq2, h4q2, _, hms1, hms_le, _, _⟩ := threeBounds_params hn
  have hq2' : 2 ≤ q := hq2
  have h4q2' : 4 * q ^ 2 ≤ n := h4q2
  let ms := threeBoundsMs n
  let qs : Fin (q + 1) → ℕ := fun r => (ms r + 1) / 2
  let eRow := threeBoundsRowEquiv n hn
  let L := threeBoundsList n hn
  let mBig : ℕ := n - 2 * q ^ 2
  have hε2_eq : 1 / ε ^ 2 = ε ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
  have hε2_ge16 : (16 : ℝ) ≤ ε ^ (-2 : ℤ) := by
    rw [← hε2_eq, le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith only [hε0, hε1]
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnd48 : (48 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; linarith only [hn16, hδ1]
  by_cases hnle : (n : ℝ) ≤ ε ^ (-2 : ℤ)
  · rw [min_eq_left hnle]
    classical
    have hlog_le_paper : Real.log ((n : ℝ) / δ) ≤ paperLog ((n : ℝ) / δ) := by
      rw [paperLog_eq_logb (by linarith only [hnd48]), Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
      have hnn : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg (by linarith only [hnd48])
      nlinarith only [hnn, log_two_le_one]
    have hlog2n2 : Real.log (2 * ((n * n : ℕ) : ℝ) / δ) ≤ 4 * paperLog ((n : ℝ) / δ) := by
      have h1 : 2 * ((n * n : ℕ) : ℝ) / δ ≤ ((n : ℝ) / δ) ^ 4 := by
        rw [Nat.cast_mul]
        have hsub : 2 * ((n : ℝ) * (n : ℝ)) / δ = (2 / (n : ℝ) ^ 2 * δ ^ 3) * ((n : ℝ) / δ) ^ 4 := by
          field_simp [hδ0.ne', (show (n : ℝ) ≠ 0 by positivity)]
        rw [hsub]
        have h4 : 2 / (n : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hn16]
        have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le (by linarith only [hδ1])
        have hfac : 2 / (n : ℝ) ^ 2 * δ ^ 3 ≤ 1 := by
          nlinarith only [h4, hδ3, show (0 : ℝ) ≤ 2 / (n : ℝ) ^ 2 by positivity, show (0 : ℝ) ≤ δ ^ 3 by positivity]
        nlinarith only [hfac, show (0 : ℝ) ≤ ((n : ℝ) / δ) ^ 4 by positivity]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      simp only [Nat.cast_ofNat] at h2
      linarith only [h2, hlog_le_paper]
    let eParOut : Fin (Fintype.card ((Fin (q + 1) → Fin 2) × QubitVec nCol)) ≃
        ((Fin (q + 1) → Fin 2) × QubitVec nCol) := (Fintype.equivFin _).symm
    let mPar : ℕ := Fintype.card ((Fin (q + 1) → Fin 2) × QubitVec nCol)
    have hmPar : 0 < mPar := Fintype.card_pos_iff.mpr ⟨(fun _ => 0, fun _ => 0)⟩
    let selRound : Fin mBig → (∀ r : Fin (q + 1), Fin (ms r)) := fun s r =>
      ⟨min s.val (ms r - 1), by have : 1 ≤ ms r := hms1 r; omega⟩
    let Λs : Fin mBig → POVM (Fin mPar) (Fin 1 → QubitVec nTot) := fun s =>
      povmSingleCopy (povmReindexOut (povmBlockCol ms nCol (selRound s)) eParOut)
    let T : ℕ := Nat.ceil ((2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ)) + 1
    have hT_pos : 0 < T := Nat.succ_pos _
    have hT_ge : (2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ) ≤ (T : ℝ) := by
      have hceil := Nat.le_ceil ((2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ))
      have hT_cast : (T : ℝ) = (Nat.ceil ((2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ)) : ℝ) + 1 := by
        dsimp only [T]; exact Nat.cast_succ _
      linarith only [hceil, hT_cast]
    let decode : (Fin mBig → Fin T → Fin mPar) → (Fin (n * n) → ℝ) := fun out idx =>
      let ia := finProdFinEquiv.symm idx
      let p := eRow ia.1
      let sIdx : Fin mBig := ⟨p.2.val, lt_of_lt_of_le p.2.isLt (hms_le p.1)⟩
      (T : ℝ)⁻¹ * ∑ t : Fin T, parPayoff nCol p.1 ia.2.val (eParOut (out sIdx t))
    let baseProt := seqMeasureList (B := 2) (by norm_num : 1 ≤ 2) hmPar mBig Λs T
    refine ⟨protocolMapOut decode baseProt, fun ρ => ?_⟩
    obtain ⟨hlaw_s, hcop_s⟩ := seqMeasureList_law_and_copies (B := 2) (by norm_num : 1 ≤ 2) hmPar mBig Λs T ρ
    have hmap := @protocolMapOut_event_and_copies _ _ _ _ _ 2 decode baseProt ρ
      (pauliEstSuccess L ε ρ) (Classical.decPred _)
    have hcop_eq : (protocolMapOut decode baseProt).expectedCopies ρ = (mBig : ℝ) * (T : ℝ) := by
      rw [hmap.2, hcop_s]; ring
    constructor
    · rw [hmap.1, protocolEventProb_eq_protocolLaw, hlaw_s]
      set π := probProdPi fun s : Fin mBig => probProdPi fun _ : Fin T => (Λs s).measure (ρ ⊗ᴹ^ 1)
      have hcomp : @probEvent _ _ π (fun out => pauliEstSuccess L ε ρ (decode out)) (Classical.decPred _) =
          1 - probEvent π (fun out => ∃ idx : Fin (n * n), ε < |decode out idx - ρ.exp_val (pauliHerm (L idx))|) :=
        @probEvent_eq_one_sub_of_iff_not _ _ π _ _ (Classical.decPred _) _ fun out => by simp [pauliEstSuccess, not_le]
      rw [hcomp]
      have hnn_pos : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by positivity
      have hper : ∀ idx : Fin (n * n),
          probEvent π (fun out => ε < |decode out idx - ρ.exp_val (pauliHerm (L idx))|) ≤ δ / ((n * n : ℕ) : ℝ) := by
        intro idx
        set ia := finProdFinEquiv.symm idx
        set p := eRow ia.1
        set sIdx : Fin mBig := ⟨p.2.val, lt_of_lt_of_le p.2.isLt (hms_le p.1)⟩
        have hsel_eq : selRound sIdx p.1 = p.2 := Fin.ext (by
          dsimp only [selRound, sIdx, ms]; exact Nat.min_eq_left (by have := p.2.isLt; omega))
        rw [probEvent_eval_probProdPi
          (π := fun s' : Fin mBig => probProdPi fun _ : Fin T => (Λs s').measure (ρ ⊗ᴹ^ 1)) sIdx
          (E := fun y => ε < |((T : ℝ)⁻¹ * ∑ t : Fin T, parPayoff nCol p.1 ia.2.val (eParOut (y t))) -
            ρ.exp_val (pauliHerm (L idx))|)]
        have hmean : probExpect ((Λs sIdx).measure (ρ ⊗ᴹ^ 1))
            (fun y => parPayoff nCol p.1 ia.2.val (eParOut y)) = ρ.exp_val (pauliHerm (L idx)) := by
          dsimp only [Λs]
          rw [povmSingleCopy_measure, probExpect_povmReindexOut _ eParOut ρ _, povmBlockCol_expect, hsel_eq]
          have hL_idx : L idx = embedBlockColPauli qs nCol p.1 (blockPauli (ms p.1) p.2) (diagPauliOfNat nCol ia.2.val) := by
            have h1 := threeBoundsList_apply_aux n hn p.1 p.2 ia.2
            have hp_sym : (threeBoundsRowEquiv n hn).symm p = ia.1 := Equiv.symm_apply_apply eRow ia.1
            have hia_sym : finProdFinEquiv (ia.1, ia.2) = idx := Equiv.apply_symm_apply finProdFinEquiv idx
            rw [hp_sym, hia_sym] at h1
            exact h1
          rw [hL_idx]
        have hmono := probEvent_mono (probProdPi fun _ : Fin T => (Λs sIdx).measure (ρ ⊗ᴹ^ 1))
          (fun y (hy : ε < |((T : ℝ)⁻¹ * ∑ t : Fin T, parPayoff nCol p.1 ia.2.val (eParOut (y t))) -
            ρ.exp_val (pauliHerm (L idx))|) => le_of_lt hy)
        have hμ : (T : ℝ)⁻¹ * ∑ _t : Fin T,
            probExpect ((Λs sIdx).measure (ρ ⊗ᴹ^ 1))
              (fun y => parPayoff nCol p.1 ia.2.val (eParOut y)) = ρ.exp_val (pauliHerm (L idx)) := by
          simp [hmean, Finset.sum_const, hT_pos.ne']
        have hh := hoeffding_avg hT_pos (fun _ : Fin T => (Λs sIdx).measure (ρ ⊗ᴹ^ 1))
          (fun _ y => parPayoff nCol p.1 ia.2.val (eParOut y))
          (a := -1) (b := 1) (by norm_num)
          (fun _ y => parPayoff_bounds nCol p.1 ia.2.val (eParOut y)) hε0.le
        simp only [hμ] at hh
        have harg : -2 * (T : ℝ) * ε ^ 2 / (1 - -1) ^ 2 ≤ Real.log (δ / (2 * ((n * n : ℕ) : ℝ))) := by
          have hneg : Real.log (δ / (2 * ((n * n : ℕ) : ℝ))) = -Real.log (2 * ((n * n : ℕ) : ℝ) / δ) := by
            rw [← Real.log_inv, inv_div]
          rw [hneg]
          have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
          have hmul := mul_le_mul_of_nonneg_right hT_ge hε2.le
          have hlhs : (2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ) * ε ^ 2 =
              2 * Real.log (2 * ((n * n : ℕ) : ℝ) / δ) := by field_simp [hε2.ne']
          linarith only [hmul, hlhs]
        have hexp_le : 2 * Real.exp (-2 * (T : ℝ) * ε ^ 2 / (1 - -1) ^ 2) ≤ δ / ((n * n : ℕ) : ℝ) := by
          calc 2 * Real.exp (-2 * (T : ℝ) * ε ^ 2 / (1 - -1) ^ 2)
              ≤ 2 * Real.exp (Real.log (δ / (2 * ((n * n : ℕ) : ℝ)))) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
            _ = 2 * (δ / (2 * ((n * n : ℕ) : ℝ))) := by rw [Real.exp_log (by positivity)]
            _ = δ / ((n * n : ℕ) : ℝ) := by field_simp [hnn_pos.ne']
        exact hmono.trans (hh.trans hexp_le)
      have hunion : probEvent π (fun out => ∃ idx : Fin (n * n), ε < |decode out idx - ρ.exp_val (pauliHerm (L idx))|) ≤
          ∑ idx : Fin (n * n), probEvent π (fun out => ε < |decode out idx - ρ.exp_val (pauliHerm (L idx))|) :=
        probEvent_exists_le_sum π _
      have hsum_le : ∑ idx : Fin (n * n), probEvent π (fun out => ε < |decode out idx - ρ.exp_val (pauliHerm (L idx))|) ≤ δ := by
        calc ∑ idx : Fin (n * n), _ ≤ ∑ _idx : Fin (n * n), (δ / ((n * n : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun idx _ => hper idx
          _ = δ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_div_cancel₀ _ hnn_pos.ne']
      linarith only [hunion, hsum_le]
    · rw [hcop_eq]
      have hmBig_le : (mBig : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n (2 * q ^ 2))
      have hp_ge1 : (1 : ℝ) ≤ paperLog ((n : ℝ) / δ) := by
        rw [paperLog_eq_logb (by linarith only [hnd48]), Real.logb, one_le_div (Real.log_pos one_lt_two)]
        exact Real.log_le_log (by norm_num) (by linarith only [hnd48])
      have hT_le : (T : ℝ) ≤ 10 * ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ) := by
        have harg_nn : 0 ≤ (2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ) := by
          refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
          rw [one_le_div hδ0, Nat.cast_mul]; nlinarith only [hn16, hδ1]
        have hceil : (Nat.ceil ((2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ)) : ℝ) ≤
            (2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ) + 1 :=
          (Nat.ceil_lt_add_one harg_nn).le
        have h2 : (2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ) ≤
            8 * ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ) := by
          rw [show 2 / ε ^ 2 = 2 * ε ^ (-2 : ℤ) by rw [← hε2_eq]; ring]
          nlinarith only [hlog2n2, hε2_ge16]
        have hT_cast : (T : ℝ) = (Nat.ceil ((2 / ε ^ 2) * Real.log (2 * ((n * n : ℕ) : ℝ) / δ)) : ℝ) + 1 := by
          dsimp only [T]; exact Nat.cast_succ _
        nlinarith only [hceil, h2, hT_cast, hε2_ge16, hp_ge1]
      calc (mBig : ℝ) * (T : ℝ) ≤ (n : ℝ) * (10 * ε ^ (-2 : ℤ) * paperLog ((n : ℝ) / δ)) :=
            mul_le_mul hmBig_le hT_le (by positivity) (by positivity)
        _ ≤ 4000 * ε ^ (-2 : ℤ) * (n : ℝ) * paperLog ((n : ℝ) / δ) := by
            have hnn : 0 ≤ ε ^ (-2 : ℤ) * (n : ℝ) * paperLog ((n : ℝ) / δ) := by positivity
            nlinarith only [hnn]
  · push Not at hnle
    rw [min_eq_right hnle.le]
    have hM2 : 2 ≤ n * n := by nlinarith
    obtain ⟨_, hub2, _⟩ := cor_pair_benchmark (n * n) hM2 hε0 hε1 hδ0 (by linarith)
    obtain ⟨Q, hQ⟩ := hub2 nTot L
    refine ⟨Q, fun ρ => ⟨(hQ ρ).1, ?_⟩⟩
    have hmin_eq : min (((n * n : ℕ) : ℝ)) (ε ^ (-2 : ℤ)) = ε ^ (-2 : ℤ) := by
      apply min_eq_right
      have hn_le_sq : (n : ℝ) ≤ ((n * n : ℕ) : ℝ) := by rw [Nat.cast_mul]; nlinarith only [hn16]
      linarith only [hnle, hn_le_sq]
    have hplog : paperLog (((n * n : ℕ) : ℝ) / δ) ≤ 2 * paperLog ((n : ℝ) / δ) := by
      have hnd_sq : ((n * n : ℕ) : ℝ) / δ ≤ ((n : ℝ) / δ) ^ 2 := by
        rw [Nat.cast_mul]
        have h1 : (n : ℝ) * (n : ℝ) / δ = δ * ((n : ℝ) / δ) ^ 2 := by field_simp [hδ0.ne']
        rw [h1]
        have hδ1' : δ ≤ 1 := by linarith only [hδ1]
        nlinarith only [hδ1', sq_nonneg ((n : ℝ) / δ)]
      have hge2 : (2 : ℝ) ≤ ((n * n : ℕ) : ℝ) / δ := by
        have : (n : ℝ) / δ ≤ ((n * n : ℕ) : ℝ) / δ :=
          div_le_div_of_nonneg_right (by rw [Nat.cast_mul]; nlinarith only [hn16]) hδ0.le
        linarith only [hnd48, this]
      rw [paperLog_eq_logb hge2, paperLog_eq_logb (by linarith only [hnd48]), Real.logb, Real.logb]
      have hlog := Real.log_le_log (by positivity) hnd_sq
      rw [Real.log_pow] at hlog; simp only [Nat.cast_ofNat] at hlog
      have hl2 := Real.log_pos one_lt_two
      rw [div_le_iff₀ hl2]
      have hmul : 2 * (Real.log ((n : ℝ) / δ) / Real.log 2) * Real.log 2 = 2 * Real.log ((n : ℝ) / δ) := by
        field_simp [hl2.ne']
      linarith only [hlog, hmul]
    have hle := (hQ ρ).2
    rw [hmin_eq] at hle
    have hfac_nn : 0 ≤ ε ^ (-2 : ℤ) * ε ^ (-2 : ℤ) := by positivity
    nlinarith only [hle, hplog, hfac_nn]

private lemma threeBounds_lb_const_aux (n : ℕ) (hn : 16 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let q := Nat.sqrt n / 2
    let dNat : ℕ := min (n - 2 * q ^ 2) (Nat.floor (1 / (16 * ε ^ 2)))
    1 ≤ dNat ∧ dNat ≤ n - 2 * q ^ 2 ∧ (dNat : ℝ) * (2 * ε) ^ 2 ≤ 1 / 4 ∧
    ∀ (M' : ℕ), q ≤ M' →
      (1 / (10 ^ 10 : ℝ)) * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) ≤
      (1 / (216 * 8896 : ℝ)) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) /
        ((2 * ε) ^ 2 * min ((2 : ℕ) : ℝ) (dNat : ℝ)) := by
  intro q dNat
  obtain ⟨hq2, h4q2, hnq6, _, _, _, _⟩ := threeBounds_params hn
  have hq2' : 2 ≤ q := hq2
  have h4q2' : 4 * q ^ 2 ≤ n := h4q2
  have hnq6' : n ≤ q ^ 6 := hnq6
  have hε2_eq : 1 / ε ^ 2 = ε ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
  have hε2_ge16 : (16 : ℝ) ≤ ε ^ (-2 : ℤ) := by
    rw [← hε2_eq, le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith only [hε0, hε1]
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnd48 : (48 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; linarith only [hn16, hδ1]
  have h16_ge : (1 : ℝ) ≤ 1 / (16 * ε ^ 2) := by rw [one_le_div (by positivity)]; nlinarith only [hε0, hε1]
  have hfl_ge1 : 1 ≤ Nat.floor (1 / (16 * ε ^ 2)) := Nat.le_floor (by simpa using h16_ge)
  have hq2pos : 1 ≤ q ^ 2 := by nlinarith only [hq2']
  have hd_ge1 : 1 ≤ dNat := le_min (by omega) hfl_ge1
  have hd_big : dNat ≤ n - 2 * q ^ 2 := min_le_left _ _
  have hdb_single : (dNat : ℝ) * (2 * ε) ^ 2 ≤ 1 / 4 := by
    have hfl : (Nat.floor (1 / (16 * ε ^ 2)) : ℝ) ≤ 1 / (16 * ε ^ 2) := Nat.floor_le (by positivity)
    have hd_le : (dNat : ℝ) ≤ 1 / (16 * ε ^ 2) := (by exact_mod_cast min_le_right _ _ : (dNat : ℝ) ≤ _).trans hfl
    have hmul := mul_le_mul_of_nonneg_right hd_le (show (0 : ℝ) ≤ (2 * ε) ^ 2 by positivity)
    have hsimp : (1 / (16 * ε ^ 2)) * (2 * ε) ^ 2 = 1 / 4 := by field_simp [hε0.ne']; ring
    linarith only [hmul, hsimp]
  refine ⟨hd_ge1, hd_big, hdb_single, fun M' hqM' => ?_⟩
  have hd_lb : (1 / 32 : ℝ) * min (n : ℝ) (ε ^ (-2 : ℤ)) ≤ (dNat : ℝ) := by
    have hfl_ge : (1 / 32 : ℝ) * ε ^ (-2 : ℤ) ≤ (Nat.floor (1 / (16 * ε ^ 2)) : ℝ) := by
      have h1 := Nat.lt_floor_add_one (1 / (16 * ε ^ 2))
      have h2 : (1 : ℝ) ≤ (Nat.floor (1 / (16 * ε ^ 2)) : ℝ) := by exact_mod_cast hfl_ge1
      have h16eq : 1 / (16 * ε ^ 2) = (1 / 16 : ℝ) * ε ^ (-2 : ℤ) := by rw [← hε2_eq]; ring
      linarith only [h1, h2, h16eq]
    have hbig_ge : (n : ℝ) / 2 ≤ ((n - 2 * q ^ 2 : ℕ) : ℝ) := by
      have hr : (n : ℝ) ≤ 2 * ((n - 2 * q ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (n - 2 * q ^ 2) by omega)
      linarith only [hr]
    dsimp only [dNat]; rw [Nat.cast_min]; apply le_min
    · have : min (n : ℝ) (ε ^ (-2 : ℤ)) ≤ (n : ℝ) := min_le_left _ _
      linarith only [this, hbig_ge, hn16]
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans hfl_ge
  have hlog_q : (1 / 12 : ℝ) * paperLog ((n : ℝ) / δ) ≤ Real.log ((q : ℝ) / δ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hpow : (n : ℝ) / δ ≤ ((q : ℝ) / δ) ^ 6 := by
      have hn_le_q6 : (n : ℝ) ≤ (q : ℝ) ^ 6 := by exact_mod_cast hnq6'
      have hδ5 : δ ^ 5 ≤ 1 := pow_le_one₀ hδ0.le (by linarith only [hδ1])
      have hrew : ((q : ℝ) / δ) ^ 6 = ((q : ℝ) ^ 6 / δ) * (1 / δ ^ 5) := by field_simp [hδ0.ne']
      rw [hrew]
      have h1 : (n : ℝ) / δ ≤ (q : ℝ) ^ 6 / δ := div_le_div_of_nonneg_right hn_le_q6 hδ0.le
      have h2 : 1 ≤ 1 / δ ^ 5 := (one_le_div (by positivity)).mpr hδ5
      nlinarith only [h1, h2, show (0 : ℝ) ≤ (q : ℝ) ^ 6 / δ by positivity]
    have hlog6 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog6; norm_num at hlog6
    have hhalf := half_paperLog_le_log (by linarith only [hnd48] : (2 : ℝ) ≤ (n : ℝ) / δ)
    linarith only [hlog6, hhalf]
  have hlog_M' : (1 / 12 : ℝ) * paperLog ((n : ℝ) / δ) ≤ Real.log ((M' : ℝ) / δ) :=
    hlog_q.trans (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hqM') hδ0.le))
  have hd_pos : (0 : ℝ) < (dNat : ℝ) := by positivity
  have hp_pos : 0 < paperLog ((n : ℝ) / δ) := paperLog_pos _
  have hmin_pos : 0 < min ((2 : ℕ) : ℝ) (dNat : ℝ) := lt_min (by positivity) hd_pos
  have hmin_le2 : min ((2 : ℕ) : ℝ) (dNat : ℝ) ≤ 2 := (min_le_left _ _).trans_eq Nat.cast_ofNat
  have hstep1 : (1 / (8 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) ≤
      (1 / (216 * 8896 : ℝ)) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) /
        ((2 * ε) ^ 2 * min ((2 : ℕ) : ℝ) (dNat : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hlog_nn : 0 ≤ Real.log ((M' : ℝ) / δ) := le_trans (mul_nonneg (by norm_num) hp_pos.le) hlog_M'
    have hlhs : (1 / (8 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) *
        ((2 * ε) ^ 2 * min ((2 : ℕ) : ℝ) (dNat : ℝ)) =
        (1 / (216 * 8896 : ℝ)) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) *
          (min ((2 : ℕ) : ℝ) (dNat : ℝ) / 2) := by
      rw [← hε2_eq]; field_simp [hε0.ne']; ring
    rw [hlhs]
    have hfac : min ((2 : ℕ) : ℝ) (dNat : ℝ) / 2 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hmin_le2
    nlinarith only [hfac, show 0 ≤ (1 / (216 * 8896 : ℝ)) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) by positivity]
  have hε2_pos : 0 < ε ^ (-2 : ℤ) := by linarith only [hε2_ge16]
  have hmin_nn : 0 ≤ min (n : ℝ) (ε ^ (-2 : ℤ)) := le_min (by positivity) hε2_pos.le
  have hstep2 : (1 / (8 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) *
        ((1 / 32 : ℝ) * min (n : ℝ) (ε ^ (-2 : ℤ))) * ((1 / 12 : ℝ) * paperLog ((n : ℝ) / δ)) ≤
      (1 / (8 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) * (dNat : ℝ) * Real.log ((M' : ℝ) / δ) := by gcongr
  have hconst : (1 / (10 ^ 10 : ℝ)) ≤ (1 / (8 * 216 * 8896 : ℝ)) * (1 / 32) * (1 / 12) := by norm_num
  have hfac_nn : 0 ≤ ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) :=
    mul_nonneg (mul_nonneg hε2_pos.le hmin_nn) hp_pos.le
  calc (1 / (10 ^ 10 : ℝ)) * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ)
      = (1 / (10 ^ 10 : ℝ)) * (ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ)) := by ring
    _ ≤ ((1 / (8 * 216 * 8896 : ℝ)) * (1 / 32) * (1 / 12)) *
        (ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ)) :=
        mul_le_mul_of_nonneg_right hconst hfac_nn
    _ = (1 / (8 * 216 * 8896 : ℝ)) * ε ^ (-2 : ℤ) *
        ((1 / 32 : ℝ) * min (n : ℝ) (ε ^ (-2 : ℤ))) * ((1 / 12 : ℝ) * paperLog ((n : ℝ) / δ)) := by ring
    _ ≤ _ := hstep2.trans hstep1

private lemma pauliRelabel_exp_val {n₁ n₂ : ℕ} (ePerm : Fin n₁ ≃ Fin n₂)
    (ρ : MState (QubitVec n₁)) (Q : PauliString n₂) :
    let eQ : QubitVec n₁ ≃ QubitVec n₂ := Equiv.arrowCongr ePerm (Equiv.refl Qubit)
    (ρ.relabel eQ.symm).exp_val (pauliHerm Q) = ρ.exp_val (pauliHerm fun j => Q (ePerm j)) := by
  intro eQ
  rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  congr 1
  simp only [MState.relabel_M, HermitianMat.mat_reindex, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← Equiv.sum_comp eQ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp eQ]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.symm_apply_apply]; congr 1
  change pauliMat Q (eQ y) (eQ x) = pauliMat (fun j => Q (ePerm j)) y x
  simp only [pauliMat_apply]
  exact Fintype.prod_equiv ePerm.symm _ _ fun c => by simp [eQ, Equiv.arrowCongr]

private lemma threeBounds_lb_finite_meas (n : ℕ) (hn : 16 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let q := Nat.sqrt n / 2
    let nCol := Nat.clog 2 n
    let nTot := (∑ r : Fin (q + 1), (threeBoundsMs n r + 1) / 2) + nCol
    ∃ (Msub : ℕ) (ρs : (Fin Msub → Bool) → MState (QubitVec nTot)),
      (∀ s₁ s₂ Q, |(ρs s₁).exp_val (pauliHerm Q)| = |(ρs s₂).exp_val (pauliHerm Q)|) ∧
      ∀ prot_fin : AdaptiveBatchProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 2,
        (∀ s, 1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot_fin (ρs s)
          (pauliEstSuccess (threeBoundsList n hn) ε (ρs s)) (Classical.decPred _)) →
        ∃ s, (1 / (10 ^ 10 : ℝ)) * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) *
          paperLog ((n : ℝ) / δ) ≤ prot_fin.expectedCopies (ρs s) := by
  classical
  intro q nCol nTot
  obtain ⟨hq2, h4q2, _, _, _, _, _⟩ := threeBounds_params hn
  have hq2' : 2 ≤ q := hq2
  have h4q2' : 4 * q ^ 2 ≤ n := h4q2
  obtain ⟨hd_ge1, hd_big, hdb_single, hconst_combine⟩ := threeBounds_lb_const_aux n hn hε0 hε1 hδ0 hδ1
  let dNat : ℕ := min (n - 2 * q ^ 2) (Nat.floor (1 / (16 * ε ^ 2)))
  let ms := threeBoundsMs n
  have hms_def : ∀ r : Fin (q + 1), ms r = if r.val < q then 2 * q else n - 2 * q ^ 2 := fun _ => rfl
  let qs : Fin (q + 1) → ℕ := fun r => (ms r + 1) / 2
  let eRow := threeBoundsRowEquiv n hn
  let L := threeBoundsList n hn
  let eTot : ((Σ r : Fin (q + 1), Fin (qs r)) ⊕ Fin nCol) ≃ Fin nTot :=
    (Equiv.sumCongr (finSumEquiv qs).symm (Equiv.refl _)).trans finSumFinEquiv
  by_cases hd_small : dNat ≤ 2 * q
  · -- Subcase A (`dNat ≤ 2q`): `q` small blocks, first `dNat` rows each, column `0`.
    let msSub : Fin q → ℕ := fun _ => dNat
    let qsSub : Fin q → ℕ := fun _ => (dNat + 1) / 2
    have hqsSub_le : (dNat + 1) / 2 ≤ q := by omega
    let isAct : Fin nTot → Prop := fun idx =>
      match eTot.symm idx with
      | Sum.inl ⟨r, k⟩ => r.val < q ∧ k.val < (dNat + 1) / 2
      | Sum.inr _ => False
    let nExtraSub : ℕ := Fintype.card {idx : Fin nTot // ¬ isAct idx}
    have hms_small : ∀ r : Fin q, ms r.castSucc = 2 * q := fun r => by rw [hms_def]; simp [r.isLt]
    have hqs_small : ∀ r : Fin q, qs r.castSucc = q := fun r => by dsimp only [qs]; rw [hms_small r]; omega
    let toAct : Fin (∑ r : Fin q, qsSub r) → {idx : Fin nTot // isAct idx} := fun a =>
      let p := finSumEquiv qsSub a
      ⟨eTot (Sum.inl ⟨p.1.castSucc, ⟨p.2.val, by rw [hqs_small p.1]; exact lt_of_lt_of_le p.2.isLt hqsSub_le⟩⟩),
       by
         have hk : p.2.val < (dNat + 1) / 2 := p.2.isLt
         simp only [isAct, Equiv.symm_apply_apply]; exact ⟨p.1.isLt, hk⟩⟩
    let invAct : {idx : Fin nTot // isAct idx} → Fin (∑ r : Fin q, qsSub r) := fun ⟨idx, hidx⟩ =>
      match he : eTot.symm idx with
      | Sum.inl ⟨r, k⟩ =>
          have hact : r.val < q ∧ k.val < (dNat + 1) / 2 := by simpa [isAct, he] using hidx
          (finSumEquiv qsSub).symm ⟨⟨r.val, hact.1⟩, ⟨k.val, hact.2⟩⟩
      | Sum.inr _ => False.elim (by simp [isAct, he] at hidx)
    have hinvAct : ∀ (idx : Fin nTot) (hidx : isAct idx) (r : Fin (q + 1)) (k : Fin (qs r))
        (he : eTot.symm idx = Sum.inl ⟨r, k⟩),
        invAct ⟨idx, hidx⟩ =
          let hact : r.val < q ∧ k.val < (dNat + 1) / 2 := by simpa [isAct, he] using hidx
          (finSumEquiv qsSub).symm ⟨⟨r.val, hact.1⟩, ⟨k.val, hact.2⟩⟩ := by
      intro idx hidx r k he; dsimp only [invAct]; split
      · rename_i r' k' he'; rw [he] at he'; cases he'; rfl
      · rename_i c he'; rw [he] at he'; cases he'
    let eAct : Fin (∑ r : Fin q, qsSub r) ≃ {idx : Fin nTot // isAct idx} :=
      { toFun := toAct
        invFun := invAct
        left_inv := fun a => by
          dsimp only [toAct]
          have hmem : isAct (eTot (Sum.inl ⟨(finSumEquiv qsSub a).1.castSucc,
              ⟨(finSumEquiv qsSub a).2.val, by rw [hqs_small _]; exact lt_of_lt_of_le (finSumEquiv qsSub a).2.isLt hqsSub_le⟩⟩)) := by
            have hk : (finSumEquiv qsSub a).2.val < (dNat + 1) / 2 := (finSumEquiv qsSub a).2.isLt
            simp only [isAct, Equiv.symm_apply_apply]; exact ⟨(finSumEquiv qsSub a).1.isLt, hk⟩
          rw [hinvAct _ hmem _ _ (Equiv.symm_apply_apply eTot _)]
          simp
        right_inv := fun ⟨idx, hidx⟩ => by
          cases he : eTot.symm idx with
          | inr c => exact False.elim (by simp [isAct, he] at hidx)
          | inl rk =>
              rcases rk with ⟨r, k⟩
              rw [hinvAct idx hidx r k he]; apply Subtype.ext; dsimp only [toAct]
              rw [Equiv.apply_symm_apply]
              have hact : r.val < q ∧ k.val < (dNat + 1) / 2 := by simpa [isAct, he] using hidx
              have hr_eq : (⟨r.val, hact.1⟩ : Fin q).castSucc = r := Fin.ext rfl
              have hpair : (⟨(⟨r.val, hact.1⟩ : Fin q).castSucc,
                  ⟨k.val, by rw [hqs_small ⟨r.val, hact.1⟩]; exact lt_of_lt_of_le hact.2 hqsSub_le⟩⟩ :
                  Σ r' : Fin (q + 1), Fin (qs r')) = ⟨r, k⟩ := by
                cases hr_eq; rfl
              rw [hpair, ← he, Equiv.apply_symm_apply] }
    let ePermA : Fin ((∑ r : Fin q, qsSub r) + nExtraSub) ≃ Fin nTot :=
      finSumFinEquiv.symm.trans
        ((Equiv.sumCongr eAct (Fintype.equivFin {idx : Fin nTot // ¬ isAct idx}).symm).trans (Equiv.sumCompl isAct))
    let eQA : QubitVec ((∑ r : Fin q, qsSub r) + nExtraSub) ≃ QubitVec nTot :=
      Equiv.arrowCongr ePermA (Equiv.refl Qubit)
    let hbmA : ∀ r : Fin q, (msSub r : ℝ) * (2 * ε) ^ 2 ≤ 1 / 4 := fun _ => hdb_single
    let MsubA : ℕ := ∑ r : Fin q, msSub r
    let ρsA : (Fin MsubA → Bool) → MState (QubitVec nTot) :=
      fun s => (multiBlockSignState msSub nExtraSub hbmA s).relabel eQA.symm
    have hMsubA_eq : MsubA = q * dNat := by simp [MsubA, msSub]
    have hMsubA_ge_q : q ≤ MsubA := by rw [hMsubA_eq]; exact Nat.le_mul_of_pos_right q hd_ge1
    have hMsubA_ge2 : 2 ≤ MsubA := le_trans hq2' hMsubA_ge_q
    obtain ⟨hmagA, hlbA⟩ := multiBlock_sign_kl_lb (R := q) (by omega) msSub nExtraSub (d := dNat)
      (fun _ => hd_ge1) (fun _ => le_rfl) hMsubA_ge2 hε0 hbmA hδ0 (by linarith)
    let idxA : Fin MsubA → Fin (n * n) := fun i =>
      let p := finSumEquiv msSub i
      have hlt : p.2.val < ms p.1.castSucc := by
        rw [hms_small p.1]; exact lt_of_lt_of_le p.2.isLt hd_small
      finProdFinEquiv (eRow.symm ⟨p.1.castSucc, ⟨p.2.val, hlt⟩⟩, ⟨0, by omega⟩)
    have hpauli_A : ∀ i : Fin MsubA,
        (fun j => L (idxA i) (ePermA j)) = multiBlockPauli msSub nExtraSub i := by
      intro i; funext j
      rcases hp : finSumEquiv msSub i with ⟨r₂, j₂⟩
      have hj₂_lt : j₂.val < ms r₂.castSucc := by
        rw [hms_small r₂]; exact lt_of_lt_of_le j₂.isLt hd_small
      have hL_eq : L (idxA i) =
          embedBlockPauli qs nCol r₂.castSucc (blockPauli (ms r₂.castSucc) ⟨j₂.val, hj₂_lt⟩) := by
        have hpair : (⟨(finSumEquiv msSub i).1.castSucc,
            ⟨(finSumEquiv msSub i).2.val, by
              rw [hms_small (finSumEquiv msSub i).1]
              exact lt_of_lt_of_le (finSumEquiv msSub i).2.isLt hd_small⟩⟩ :
            Σ r : Fin (q + 1), Fin (ms r)) = ⟨r₂.castSucc, ⟨j₂.val, hj₂_lt⟩⟩ := by
          refine Sigma.ext (congrArg (fun x => x.1.castSucc) hp) ?_
          refine (Fin.heq_ext_iff (congrArg (fun x => ms x.1.castSucc) hp)).mpr ?_
          exact congrArg (fun x => x.2.val) hp
        dsimp only [L, idxA, eRow]
        rw [hpair, threeBoundsList_apply_aux n hn r₂.castSucc ⟨j₂.val, hj₂_lt⟩ ⟨0, by omega⟩]
        exact embedBlockColPauli_id_col qs nCol r₂.castSucc _
      rw [hL_eq]; unfold multiBlockPauli embedBlockPauli
      cases hj : finSumFinEquiv.symm j with
      | inr b =>
          have hc_not : ¬ isAct (ePermA j) := by
            have hc_eq : ePermA j = ((Fintype.equivFin {idx : Fin nTot // ¬ isAct idx}).symm b).1 := by
              simp [ePermA, hj]
            rw [hc_eq]; exact ((Fintype.equivFin {idx : Fin nTot // ¬ isAct idx}).symm b).2
          cases he : eTot.symm (ePermA j) with
          | inr c =>
              have hfs : finSumFinEquiv.symm (ePermA j) = Sum.inr c := by
                have := congrArg eTot he
                rw [Equiv.apply_symm_apply] at this
                rw [this]; simp [eTot]
              rw [hfs]
          | inl rk =>
              rcases rk with ⟨r, k⟩
              have hfs : finSumFinEquiv.symm (ePermA j) = Sum.inl ((finSumEquiv qs).symm ⟨r, k⟩) := by
                have := congrArg eTot he
                rw [Equiv.apply_symm_apply] at this
                rw [this]; simp [eTot]
              rw [hfs]
              dsimp only
              rw [(finSumEquiv qs).apply_symm_apply]
              dsimp only
              by_cases hr : r = r₂.castSucc
              · subst hr
                have hge : (dNat + 1) / 2 ≤ k.val := by
                  simp only [isAct, he, Fin.val_castSucc, r₂.isLt, true_and, not_lt] at hc_not
                  exact hc_not
                have hgt : j₂.val / 2 < k.val := by
                  have : j₂.val < dNat := j₂.isLt; omega
                simp only [↓reduceDIte, blockPauli, majoranaPauli]
                have hne1 : ¬ k.val < j₂.val / 2 := by omega
                have hne2 : k.val ≠ j₂.val / 2 := by omega
                simp [hne1, hne2]
              · simp [hr]
      | inl a =>
          rcases hrk : finSumEquiv qsSub a with ⟨r₁, k₁⟩
          have hrk' : finSumEquiv (fun r => (msSub r + 1) / 2) a = ⟨r₁, k₁⟩ := hrk
          have hperm : ePermA j = eTot (Sum.inl ⟨r₁.castSucc, ⟨k₁.val, by rw [hqs_small r₁]; have := k₁.isLt; dsimp only [qsSub] at this; omega⟩⟩) := by
            have hact : (eAct a).1 = eTot (Sum.inl ⟨r₁.castSucc, ⟨k₁.val, by rw [hqs_small r₁]; have := k₁.isLt; dsimp only [qsSub] at this; omega⟩⟩) := by
              change eTot (Sum.inl ⟨(finSumEquiv qsSub a).1.castSucc,
                ⟨(finSumEquiv qsSub a).2.val, by rw [hqs_small _]; exact lt_of_lt_of_le (finSumEquiv qsSub a).2.isLt hqsSub_le⟩⟩) = _
              generalize hx : finSumEquiv qsSub a = x at hrk ⊢
              subst hrk
              rfl
            simp [ePermA, hj, hact]
          rw [hperm]
          simp only [eTot, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
          rw [(finSumEquiv qs).apply_symm_apply, hrk', hp]
          dsimp only
          by_cases hr : r₁ = r₂
          · subst hr
            simp only [↓reduceDIte, blockPauli, majoranaPauli]
          · have hne : r₁.castSucc ≠ r₂.castSucc := fun h => hr (Fin.castSucc_injective q h)
            simp only [hr, hne, ↓reduceDIte]
    refine ⟨MsubA, ρsA, fun s₁ s₂ Q => by rw [pauliRelabel_exp_val ePermA, pauliRelabel_exp_val ePermA]; exact hmagA s₁ s₂ _, ?_⟩
    intro prot_fin hsucc_fin
    let prot' := protocolMapOut (fun (v : Fin (n * n) → ℝ) (i : Fin MsubA) => v (idxA i)) (protocolReindex prot_fin eQA)
    have hsucc' : ∀ s : Fin MsubA → Bool,
        1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot' (multiBlockSignState msSub nExtraSub hbmA s)
          (pauliEstSuccess (multiBlockPauli msSub nExtraSub) ε (multiBlockSignState msSub nExtraSub hbmA s))
          (Classical.decPred _) := by
      intro s
      have h1 := (protocolMapOut_event_and_copies (fun (v : Fin (n * n) → ℝ) (i : Fin MsubA) => v (idxA i))
        (protocolReindex prot_fin eQA) (multiBlockSignState msSub nExtraSub hbmA s)
        (pauliEstSuccess (multiBlockPauli msSub nExtraSub) ε (multiBlockSignState msSub nExtraSub hbmA s))).1
      have h2 := (protocolReindex_event_and_copies prot_fin eQA (multiBlockSignState msSub nExtraSub hbmA s)
        (fun v => pauliEstSuccess (multiBlockPauli msSub nExtraSub) ε (multiBlockSignState msSub nExtraSub hbmA s)
          (fun i => v (idxA i)))).1
      have h1' : @protocolEventProb _ _ _ _ 2 prot' (multiBlockSignState msSub nExtraSub hbmA s)
            (pauliEstSuccess (multiBlockPauli msSub nExtraSub) ε (multiBlockSignState msSub nExtraSub hbmA s))
            (Classical.decPred _) =
          protocolEventProb prot_fin (ρsA s)
            (fun v => pauliEstSuccess (multiBlockPauli msSub nExtraSub) ε (multiBlockSignState msSub nExtraSub hbmA s)
              (fun i => v (idxA i))) := by
        rw [← h2]; convert h1
      rw [h1']
      refine (by convert hsucc_fin s : 1 - δ ≤ protocolEventProb prot_fin (ρsA s) (pauliEstSuccess L ε (ρsA s))).trans
        (probEvent_mono _ fun τ hτ i => ?_)
      have hi := hτ (idxA i)
      have hexp_i : (ρsA s).exp_val (pauliHerm (L (idxA i))) =
          (multiBlockSignState msSub nExtraSub hbmA s).exp_val (pauliHerm (multiBlockPauli msSub nExtraSub i)) := by
        rw [pauliRelabel_exp_val ePermA, hpauli_A i]
      rwa [hexp_i] at hi
    obtain ⟨_, s, hs⟩ := hlbA 2 prot' hsucc'
    refine ⟨s, ?_⟩
    have hcop : prot'.expectedCopies (multiBlockSignState msSub nExtraSub hbmA s) = prot_fin.expectedCopies (ρsA s) := by
      rw [(protocolMapOut_event_and_copies _ _ _ (fun _ => True)).2,
        (protocolReindex_event_and_copies _ _ _ (fun _ => True)).2]
    rw [hcop] at hs
    have hdiv_eq : ((MsubA : ℕ) : ℝ) / (q : ℝ) = (dNat : ℝ) := by
      rw [hMsubA_eq]; push_cast; field_simp [show (q : ℝ) ≠ 0 by positivity]
    rw [hdiv_eq] at hs
    exact (hconst_combine MsubA hMsubA_ge_q).trans hs
  · -- Subcase B (`2q < dNat`): single big block `Fin.last q`, first `dNat` rows, column `0`.
    push Not at hd_small
    let mBig : ℕ := n - 2 * q ^ 2
    have hms_big : ms (Fin.last q) = mBig := by rw [hms_def]; simp [mBig]
    have hqs_big : qs (Fin.last q) = (mBig + 1) / 2 := by dsimp only [qs]; rw [hms_big]
    let msB : Fin 1 → ℕ := fun _ => dNat
    let qsB : Fin 1 → ℕ := fun _ => (dNat + 1) / 2
    have hqsB_le : (dNat + 1) / 2 ≤ qs (Fin.last q) := by
      rw [hqs_big]; exact Nat.div_le_div_right (Nat.add_le_add_right hd_big 1)
    let isActB : Fin nTot → Prop := fun idx =>
      match eTot.symm idx with
      | Sum.inl ⟨r, k⟩ => r = Fin.last q ∧ k.val < (dNat + 1) / 2
      | Sum.inr _ => False
    let nExtraB : ℕ := Fintype.card {idx : Fin nTot // ¬ isActB idx}
    let eActB : Fin (∑ r : Fin 1, qsB r) ≃ {idx : Fin nTot // isActB idx} :=
      (finSumEquiv qsB).trans
        { toFun := fun ⟨_, k⟩ =>
            ⟨eTot (Sum.inl ⟨Fin.last q, ⟨k.val, lt_of_lt_of_le k.isLt hqsB_le⟩⟩), by
              simp only [isActB, Equiv.symm_apply_apply]; exact ⟨trivial, k.isLt⟩⟩
          invFun := fun ⟨idx, hidx⟩ =>
            match he : eTot.symm idx with
            | Sum.inl ⟨r, k⟩ =>
                have h' : r = Fin.last q ∧ k.val < (dNat + 1) / 2 := by simpa [isActB, he] using hidx
                ⟨0, ⟨k.val, h'.2⟩⟩
            | Sum.inr _ => False.elim (by simp [isActB, he] at hidx)
          left_inv := fun ⟨r, k⟩ => by
            fin_cases r; dsimp only; split
            · rename_i r' k' he; rw [Equiv.symm_apply_apply] at he; cases he; rfl
            · rename_i c he; rw [Equiv.symm_apply_apply] at he; cases he
          right_inv := fun ⟨idx, hidx⟩ => by
            apply Subtype.ext; dsimp only; split
            · rename_i r k he
              have h' : r = Fin.last q ∧ k.val < (dNat + 1) / 2 := by simpa [isActB, he] using hidx
              rcases h' with ⟨hr, _⟩; subst hr
              have hidx_eq : eTot (Sum.inl ⟨Fin.last q, k⟩) = idx := by rw [← he, Equiv.apply_symm_apply]
              simpa using hidx_eq
            · rename_i c he; simp [isActB, he] at hidx }
    let ePermB : Fin ((∑ r : Fin 1, qsB r) + nExtraB) ≃ Fin nTot :=
      finSumFinEquiv.symm.trans
        ((Equiv.sumCongr eActB (Fintype.equivFin {idx : Fin nTot // ¬ isActB idx}).symm).trans (Equiv.sumCompl isActB))
    let eQB : QubitVec ((∑ r : Fin 1, qsB r) + nExtraB) ≃ QubitVec nTot :=
      Equiv.arrowCongr ePermB (Equiv.refl Qubit)
    let hbmB : ∀ r : Fin 1, (msB r : ℝ) * (2 * ε) ^ 2 ≤ 1 / 4 := fun _ => hdb_single
    let MsubB : ℕ := ∑ r : Fin 1, msB r
    let ρsB : (Fin MsubB → Bool) → MState (QubitVec nTot) :=
      fun s => (multiBlockSignState msB nExtraB hbmB s).relabel eQB.symm
    have hMsubB_eq : MsubB = dNat := by simp [MsubB, msB]
    have hMsubB_ge_q : q ≤ MsubB := by rw [hMsubB_eq]; omega
    have hMsubB_ge2 : 2 ≤ MsubB := le_trans hq2' hMsubB_ge_q
    obtain ⟨hmagB, hlbB⟩ := multiBlock_sign_kl_lb (R := 1) le_rfl msB nExtraB (d := dNat)
      (fun _ => hd_ge1) (fun _ => le_rfl) hMsubB_ge2 hε0 hbmB hδ0 (by linarith)
    let idxB : Fin MsubB → Fin (n * n) := fun i =>
      let p := finSumEquiv msB i
      have hlt : p.2.val < ms (Fin.last q) := by rw [hms_big]; exact lt_of_lt_of_le p.2.isLt hd_big
      finProdFinEquiv (eRow.symm ⟨Fin.last q, ⟨p.2.val, hlt⟩⟩, ⟨0, by omega⟩)
    have hpauli_B : ∀ i : Fin MsubB,
        (fun j => L (idxB i) (ePermB j)) = multiBlockPauli msB nExtraB i := by
      intro i; funext j
      rcases hp : finSumEquiv msB i with ⟨r₂, j₂⟩
      have hj₂_lt : j₂.val < ms (Fin.last q) := by rw [hms_big]; exact lt_of_lt_of_le j₂.isLt hd_big
      have hL_eq : L (idxB i) =
          embedBlockPauli qs nCol (Fin.last q) (blockPauli (ms (Fin.last q)) ⟨j₂.val, hj₂_lt⟩) := by
        have hfin : (⟨(finSumEquiv msB i).2.val, by
            rw [hms_big]; exact lt_of_lt_of_le (finSumEquiv msB i).2.isLt hd_big⟩ :
            Fin (ms (Fin.last q))) = ⟨j₂.val, hj₂_lt⟩ :=
          Fin.ext (congrArg (fun x => x.2.val) hp)
        dsimp only [L, idxB, eRow]
        rw [hfin, threeBoundsList_apply_aux n hn (Fin.last q) ⟨j₂.val, hj₂_lt⟩ ⟨0, by omega⟩]
        exact embedBlockColPauli_id_col qs nCol (Fin.last q) _
      rw [hL_eq]; unfold multiBlockPauli embedBlockPauli
      cases hj : finSumFinEquiv.symm j with
      | inr b =>
          have hc_not : ¬ isActB (ePermB j) := by
            have hc_eq : ePermB j = ((Fintype.equivFin {idx : Fin nTot // ¬ isActB idx}).symm b).1 := by
              simp [ePermB, hj]
            rw [hc_eq]; exact ((Fintype.equivFin {idx : Fin nTot // ¬ isActB idx}).symm b).2
          cases he : eTot.symm (ePermB j) with
          | inr c =>
              have hfs : finSumFinEquiv.symm (ePermB j) = Sum.inr c := by
                have := congrArg eTot he
                rw [Equiv.apply_symm_apply] at this
                rw [this]; simp [eTot]
              rw [hfs]
          | inl rk =>
              rcases rk with ⟨r, k⟩
              have hfs : finSumFinEquiv.symm (ePermB j) = Sum.inl ((finSumEquiv qs).symm ⟨r, k⟩) := by
                have := congrArg eTot he
                rw [Equiv.apply_symm_apply] at this
                rw [this]; simp [eTot]
              rw [hfs]; dsimp only; rw [(finSumEquiv qs).apply_symm_apply]; dsimp only
              by_cases hr : r = Fin.last q
              · subst hr
                have hge : (dNat + 1) / 2 ≤ k.val := by
                  simp only [isActB, he, true_and, not_lt] at hc_not; exact hc_not
                have hgt : j₂.val / 2 < k.val := by have : j₂.val < dNat := j₂.isLt; omega
                simp only [↓reduceDIte, blockPauli, majoranaPauli]
                have hne1 : ¬ k.val < j₂.val / 2 := by omega
                have hne2 : k.val ≠ j₂.val / 2 := by omega
                simp [hne1, hne2]
              · simp [hr]
      | inl a =>
          rcases hrk : finSumEquiv qsB a with ⟨r₁, k₁⟩
          have hrk' : finSumEquiv (fun r => (msB r + 1) / 2) a = ⟨r₁, k₁⟩ := hrk
          have hr12 : r₁ = r₂ := Subsingleton.elim _ _
          subst hr12
          have hperm : ePermB j = eTot (Sum.inl ⟨Fin.last q, ⟨k₁.val, lt_of_lt_of_le k₁.isLt hqsB_le⟩⟩) := by
            simp [ePermB, hj, eActB]
            exact congrArg (fun x => x.2.val) hrk
          rw [hperm]
          simp only [eTot, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
          rw [(finSumEquiv qs).apply_symm_apply, hrk', hp]
          simp only [↓reduceDIte, blockPauli, majoranaPauli]
    refine ⟨MsubB, ρsB, fun s₁ s₂ Q => by rw [pauliRelabel_exp_val ePermB, pauliRelabel_exp_val ePermB]; exact hmagB s₁ s₂ _, ?_⟩
    intro prot_fin hsucc_fin
    let prot' := protocolMapOut (fun (v : Fin (n * n) → ℝ) (i : Fin MsubB) => v (idxB i)) (protocolReindex prot_fin eQB)
    have hsucc' : ∀ s : Fin MsubB → Bool,
        1 - δ ≤ @protocolEventProb _ _ _ _ 2 prot' (multiBlockSignState msB nExtraB hbmB s)
          (pauliEstSuccess (multiBlockPauli msB nExtraB) ε (multiBlockSignState msB nExtraB hbmB s))
          (Classical.decPred _) := by
      intro s
      have h1 := (protocolMapOut_event_and_copies (fun (v : Fin (n * n) → ℝ) (i : Fin MsubB) => v (idxB i))
        (protocolReindex prot_fin eQB) (multiBlockSignState msB nExtraB hbmB s)
        (pauliEstSuccess (multiBlockPauli msB nExtraB) ε (multiBlockSignState msB nExtraB hbmB s))).1
      have h2 := (protocolReindex_event_and_copies prot_fin eQB (multiBlockSignState msB nExtraB hbmB s)
        (fun v => pauliEstSuccess (multiBlockPauli msB nExtraB) ε (multiBlockSignState msB nExtraB hbmB s)
          (fun i => v (idxB i)))).1
      have h1' : @protocolEventProb _ _ _ _ 2 prot' (multiBlockSignState msB nExtraB hbmB s)
            (pauliEstSuccess (multiBlockPauli msB nExtraB) ε (multiBlockSignState msB nExtraB hbmB s))
            (Classical.decPred _) =
          protocolEventProb prot_fin (ρsB s)
            (fun v => pauliEstSuccess (multiBlockPauli msB nExtraB) ε (multiBlockSignState msB nExtraB hbmB s)
              (fun i => v (idxB i))) := by
        rw [← h2]; convert h1
      rw [h1']
      refine (by convert hsucc_fin s : 1 - δ ≤ protocolEventProb prot_fin (ρsB s) (pauliEstSuccess L ε (ρsB s))).trans
        (probEvent_mono _ fun τ hτ i => ?_)
      have hi := hτ (idxB i)
      have hexp_i : (ρsB s).exp_val (pauliHerm (L (idxB i))) =
          (multiBlockSignState msB nExtraB hbmB s).exp_val (pauliHerm (multiBlockPauli msB nExtraB i)) := by
        rw [pauliRelabel_exp_val ePermB, hpauli_B i]
      rwa [hexp_i] at hi
    obtain ⟨_, s, hs⟩ := hlbB 2 prot' hsucc'
    refine ⟨s, ?_⟩
    have hcop : prot'.expectedCopies (multiBlockSignState msB nExtraB hbmB s) = prot_fin.expectedCopies (ρsB s) := by
      rw [(protocolMapOut_event_and_copies _ _ _ (fun _ => True)).2,
        (protocolReindex_event_and_copies _ _ _ (fun _ => True)).2]
    rw [hcop] at hs
    have hdiv_eq : ((MsubB : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = (dNat : ℝ) := by rw [hMsubB_eq]; simp
    rw [hdiv_eq] at hs
    exact (hconst_combine MsubB hMsubB_ge_q).trans hs

/-- **10b. Single-List Three-Way Separation (Measurable Adaptive + Private-Randomized Nonadaptive Pairs,
    `app_signs.tex:136–165`):**
    The explicit list `L = threeBoundsList n hn` of `n²` Paulis on `nTot = ⌈n/2⌉ + ⌈log₂ n⌉` qubits (`n ≥ 16`)
    simultaneously achieves:
    (1) `B = 2` measurable adaptive upper bound `O(ε⁻² min(n, ε⁻²) paperLog (n / δ))`;
    (2) `B = 2` measurable adaptive lower bound `Ω(ε⁻² min(n, ε⁻²) paperLog (n / δ))` even given all exact magnitudes;
    (3) `B = 1` measurable adaptive lower bound `Ω(n ε⁻² paperLog (1 / δ))`;
    (4) `B = 2` private-randomized nonadaptive (`MixNonadaptiveSchedule`) lower bound `Ω(n ε⁻² paperLog (1 / δ))`! -/
theorem single_list_three_bounds_measurable (n : ℕ) (hn : 16 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let q := Nat.sqrt n / 2
    let nCol := Nat.clog 2 n
    let nTot := (∑ r : Fin (q + 1), (threeBoundsMs n r + 1) / 2) + nCol
    let L : Fin (n * n) → PauliString nTot := threeBoundsList n hn
    -- (0) Exact qubit count `nTot = ⌈n/2⌉ + ⌈log₂ n⌉`.
    nTot = (n + 1) / 2 + nCol ∧
    -- (1) Adaptive pairs upper bound (`B = 2`, given only the list `L`, for ALL states `ρ`).
    (∃ prot : MeasurableAdaptiveProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 2,
      ∀ ρ : MState (QubitVec nTot),
        prot.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) ∧
        prot.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ) ∧
        1 - δ ≤ prot.eventProb (AdaptiveBatchProtocol.iidSupply ρ) {v | pauliEstSuccess L ε ρ v} ∧
        prot.expectedCopies ρ ≤ 4000 * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) *
          paperLog ((n : ℝ) / δ)) ∧
    -- (2) Matching adaptive pairs lower bound (`B = 2`, even given ALL exact Pauli magnitudes!).
    (∃ (Msub : ℕ) (ρs : (Fin Msub → Bool) → MState (QubitVec nTot)),
      (∀ s₁ s₂ Q, |(ρs s₁).exp_val (pauliHerm Q)| = |(ρs s₂).exp_val (pauliHerm Q)|) ∧
      ∀ prot : MeasurableAdaptiveProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 2,
        (∀ s, prot.terminatesAS (AdaptiveBatchProtocol.iidSupply (ρs s))) →
        (∀ s, prot.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (ρs s))) →
        (∀ s, 1 - δ ≤ prot.eventProb (AdaptiveBatchProtocol.iidSupply (ρs s))
          {v | pauliEstSuccess L ε (ρs s) v}) →
        ∃ s, (1 / (3 * 10 ^ 10 : ℝ)) * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) *
          paperLog ((n : ℝ) / δ) ≤ prot.expectedCopies (ρs s)) ∧
    -- (3) Adaptive singles lower bound (`B = 1`): `Ω(n ε⁻² paperLog (1 / δ))`.
    (∀ prot : MeasurableAdaptiveProtocol (QubitVec nTot) (Fin (n * n) → ℝ) 1,
      (∀ ρ : MState (QubitVec nTot), prot.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ)) →
      (∀ ρ : MState (QubitVec nTot), prot.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ)) →
      (∀ ρ : MState (QubitVec nTot),
        1 - δ ≤ prot.eventProb (AdaptiveBatchProtocol.iidSupply ρ) {v | pauliEstSuccess L ε ρ v}) →
      ∃ ρ : MState (QubitVec nTot),
        (1 / (6 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ prot.expectedCopies ρ) ∧
    -- (4) Private-randomized nonadaptive pairs lower bound (`B = 2`, `MixNonadaptiveSchedule`): `Ω(n ε⁻² paperLog (1 / δ))`.
    (∀ M : MixNonadaptiveSchedule (QubitVec nTot) (Fin (n * n) → ℝ) 2,
      (∀ ρ : MState (QubitVec nTot), M.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ)) →
      (∀ ρ : MState (QubitVec nTot), M.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ)) →
      (∀ ρ : MState (QubitVec nTot),
        1 - δ ≤ M.eventProb (AdaptiveBatchProtocol.iidSupply ρ) {v | pauliEstSuccess L ε ρ v}) →
      ∃ ρ : MState (QubitVec nTot),
        (1 / (2 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) ≤ M.expectedCopies ρ) := by
  intro q nCol nTot L
  obtain ⟨hq2, h4q2, _, _, _, _, hnTot_eq⟩ := threeBounds_params hn
  have hq2' : 2 ≤ q := hq2
  have h4q2' : 4 * q ^ 2 ≤ n := h4q2
  let ms := threeBoundsMs n
  have hms_def : ∀ r : Fin (q + 1), ms r = if r.val < q then 2 * q else n - 2 * q ^ 2 := fun _ => rfl
  let qs : Fin (q + 1) → ℕ := fun r => (ms r + 1) / 2
  let eRow := threeBoundsRowEquiv n hn
  let mBig : ℕ := n - 2 * q ^ 2
  have hmBig_ge : n ≤ 2 * mBig := by dsimp only [mBig]; omega
  have hmBig_ge1 : 1 ≤ mBig := by omega
  have hms_big : ms (Fin.last q) = mBig := by rw [hms_def]; simp [mBig]
  have hqs_big : qs (Fin.last q) = (mBig + 1) / 2 := by dsimp only [qs]; rw [hms_big]
  let eTot : ((Σ r : Fin (q + 1), Fin (qs r)) ⊕ Fin nCol) ≃ Fin nTot :=
    (Equiv.sumCongr (finSumEquiv qs).symm (Equiv.refl _)).trans finSumFinEquiv
  let isBig : Fin nTot → Prop := fun idx =>
    match eTot.symm idx with
    | Sum.inl ⟨r, _⟩ => r = Fin.last q
    | Sum.inr _ => False
  let _ : DecidablePred isBig := Classical.decPred isBig
  let nRest : ℕ := Fintype.card {idx : Fin nTot // ¬ isBig idx}
  let toBig : Fin ((mBig + 1) / 2) → {idx : Fin nTot // isBig idx} := fun k =>
    ⟨eTot (Sum.inl ⟨Fin.last q, ⟨k.val, by rw [hqs_big]; exact k.isLt⟩⟩), by simp [isBig]⟩
  let invBig : {idx : Fin nTot // isBig idx} → Fin ((mBig + 1) / 2) := fun ⟨idx, hidx⟩ =>
    match he : eTot.symm idx with
    | Sum.inl ⟨r, k⟩ =>
        have hr : r = Fin.last q := by simpa [isBig, he] using hidx
        ⟨k.val, by rw [← hqs_big, ← hr]; exact k.isLt⟩
    | Sum.inr _ => False.elim (by simp [isBig, he] at hidx)
  have hinvBig : ∀ (idx : Fin nTot) (hidx : isBig idx) (r : Fin (q + 1)) (k : Fin (qs r))
      (he : eTot.symm idx = Sum.inl ⟨r, k⟩),
      invBig ⟨idx, hidx⟩ =
        ⟨k.val, by have hr : r = Fin.last q := (by simpa [isBig, he] using hidx); rw [← hqs_big, ← hr]; exact k.isLt⟩ := by
    intro idx hidx r k he; dsimp only [invBig]; split
    · rename_i r' k' he'; rw [he] at he'; cases he'; rfl
    · rename_i c he'; rw [he] at he'; cases he'
  let eBig : Fin ((mBig + 1) / 2) ≃ {idx : Fin nTot // isBig idx} :=
    { toFun := toBig
      invFun := invBig
      left_inv := fun k => by
        dsimp only [toBig]
        rw [hinvBig _ (by simp [isBig]) (Fin.last q) ⟨k.val, by rw [hqs_big]; exact k.isLt⟩ (Equiv.symm_apply_apply eTot _)]
      right_inv := fun ⟨idx, hidx⟩ => by
        cases he : eTot.symm idx with
        | inr c => exact False.elim (by simp [isBig, he] at hidx)
        | inl rk =>
            rcases rk with ⟨r, k⟩
            rw [hinvBig idx hidx r k he]; apply Subtype.ext; dsimp only [toBig]
            have hr : r = Fin.last q := by simpa [isBig, he] using hidx
            subst hr; rw [Fin.eta, ← he, Equiv.apply_symm_apply] }
  let ePerm : (Fin ((mBig + 1) / 2) ⊕ Fin nRest) ≃ Fin nTot :=
    (Equiv.sumCongr eBig (Fintype.equivFin {idx : Fin nTot // ¬ isBig idx}).symm).trans (Equiv.sumCompl isBig)
  let eQ : (QubitVec ((mBig + 1) / 2) × QubitVec nRest) ≃ QubitVec nTot :=
    (Equiv.sumArrowEquivProdArrow _ _ Qubit).symm.trans (Equiv.arrowCongr ePerm (Equiv.refl Qubit))
  let idxMap : Fin mBig → Fin (n * n) := fun j =>
    finProdFinEquiv (eRow.symm ⟨Fin.last q, ⟨j.val, by change j.val < ms (Fin.last q); rw [hms_big]; exact j.isLt⟩⟩, ⟨0, by omega⟩)
  have hexp_big : ∀ (ρ : MState (QubitVec ((mBig + 1) / 2))) (j : Fin mBig),
      ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm).exp_val (pauliHerm (L (idxMap j))) =
        ρ.exp_val (pauliHerm (blockPauli mBig j)) := by
    intro ρ j
    have hj_lt : j.val < ms (Fin.last q) := by rw [hms_big]; exact j.isLt
    have hL_eq : L (idxMap j) = embedBlockPauli qs nCol (Fin.last q) (blockPauli (ms (Fin.last q)) ⟨j.val, hj_lt⟩) := by
      dsimp only [L, idxMap, eRow]
      rw [threeBoundsList_apply_aux n hn (Fin.last q) ⟨j.val, hj_lt⟩ ⟨0, by omega⟩]
      exact embedBlockColPauli_id_col qs nCol (Fin.last q) _
    have hQ_sub : (pauliMat (L (idxMap j))).submatrix eQ eQ =
        Matrix.kronecker (pauliMat (blockPauli mBig j)) (1 : Matrix (QubitVec nRest) (QubitVec nRest) ℂ) := by
      ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
      simp only [Matrix.submatrix_apply, pauliMat_apply]
      change ∏ i : Fin nTot, pauli1Mat (L (idxMap j) i) (eQ (x₁, x₂) i) (eQ (y₁, y₂) i) =
        (∏ k : Fin ((mBig + 1) / 2), pauli1Mat (blockPauli mBig j k) (x₁ k) (y₁ k)) *
          (1 : Matrix (QubitVec nRest) (QubitVec nRest) ℂ) x₂ y₂
      rw [Fintype.prod_equiv ePerm.symm _
        (fun s : Fin ((mBig + 1) / 2) ⊕ Fin nRest => pauli1Mat (L (idxMap j) (ePerm s)) (eQ (x₁, x₂) (ePerm s)) (eQ (y₁, y₂) (ePerm s)))
        (fun i => by simp)]
      rw [Fintype.prod_sum_type]
      have hleft : ∏ k : Fin ((mBig + 1) / 2),
            pauli1Mat (L (idxMap j) (ePerm (Sum.inl k))) (eQ (x₁, x₂) (ePerm (Sum.inl k))) (eQ (y₁, y₂) (ePerm (Sum.inl k))) =
          ∏ k : Fin ((mBig + 1) / 2), pauli1Mat (blockPauli mBig j k) (x₁ k) (y₁ k) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        have hx : eQ (x₁, x₂) (ePerm (Sum.inl k)) = x₁ k := by simp [eQ, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
        have hy : eQ (y₁, y₂) (ePerm (Sum.inl k)) = y₁ k := by simp [eQ, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
        have hp : L (idxMap j) (ePerm (Sum.inl k)) = blockPauli mBig j k := by
          rw [hL_eq]; unfold embedBlockPauli
          have he : ePerm (Sum.inl k) = eTot (Sum.inl ⟨Fin.last q, ⟨k.val, by rw [hqs_big]; exact k.isLt⟩⟩) := rfl
          rw [he]
          simp only [eTot, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
          rw [(finSumEquiv qs).apply_symm_apply]
          simp only [↓reduceDIte, blockPauli, majoranaPauli]
        rw [hx, hy, hp]
      have hright : ∏ k : Fin nRest,
            pauli1Mat (L (idxMap j) (ePerm (Sum.inr k))) (eQ (x₁, x₂) (ePerm (Sum.inr k))) (eQ (y₁, y₂) (ePerm (Sum.inr k))) =
          (1 : Matrix (QubitVec nRest) (QubitVec nRest) ℂ) x₂ y₂ := by
        have hI : ∀ k : Fin nRest, L (idxMap j) (ePerm (Sum.inr k)) = .I := by
          intro k
          have hnot : ¬ isBig (ePerm (Sum.inr k)) := ((Fintype.equivFin {idx : Fin nTot // ¬ isBig idx}).symm k).2
          rw [hL_eq]; unfold embedBlockPauli
          cases he : finSumFinEquiv.symm (ePerm (Sum.inr k)) with
          | inr c => rfl
          | inl a =>
              have hne : (finSumEquiv qs a).1 ≠ Fin.last q := by
                intro heq; apply hnot
                change match eTot.symm (ePerm (Sum.inr k)) with | Sum.inl ⟨r, _⟩ => r = Fin.last q | Sum.inr _ => False
                have hsym : eTot.symm (ePerm (Sum.inr k)) = Sum.inl (finSumEquiv qs a) := by simp [eTot, he]
                rw [hsym]; exact heq
              simp only [hne, ↓reduceDIte]
        have hterm : ∀ k : Fin nRest,
            pauli1Mat (L (idxMap j) (ePerm (Sum.inr k))) (eQ (x₁, x₂) (ePerm (Sum.inr k))) (eQ (y₁, y₂) (ePerm (Sum.inr k))) =
              if x₂ k = y₂ k then (1 : ℂ) else 0 := by
          intro k
          have hx : eQ (x₁, x₂) (ePerm (Sum.inr k)) = x₂ k := by simp [eQ, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
          have hy : eQ (y₁, y₂) (ePerm (Sum.inr k)) = y₂ k := by simp [eQ, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
          rw [hI k, hx, hy]; simp [pauli1Mat, Matrix.one_apply]
        simp_rw [hterm]
        by_cases hxy : x₂ = y₂
        · subst hxy; simp
        · rw [Matrix.one_apply, ite_eq_right hxy]
          obtain ⟨k, hk⟩ : ∃ k : Fin nRest, x₂ k ≠ y₂ k := by
            by_contra hall; push Not at hall; exact hxy (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      rw [hleft, hright]
    rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
    congr 1
    simp only [MState.relabel_M, HermitianMat.mat_reindex, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [← Equiv.sum_comp eQ]
    simp only [Equiv.symm_apply_apply]
    have htr_sub : ∑ x : QubitVec ((mBig + 1) / 2) × QubitVec nRest,
        ∑ y : QubitVec nTot, (ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).m x (eQ.symm y) *
          (pauliHerm (L (idxMap j))).mat y (eQ x) =
        ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).m * (pauliMat (L (idxMap j))).submatrix eQ eQ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp eQ]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Equiv.symm_apply_apply]; rfl
    change (∑ x : QubitVec ((mBig + 1) / 2) × QubitVec nRest,
        ∑ y : QubitVec nTot, (ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).m x (eQ.symm y) *
          (pauliHerm (L (idxMap j))).mat y (eQ x)) = _
    have htr_u : (MState.uniform : MState (QubitVec nRest)).m.trace = 1 := by
      have hH : (MState.uniform : MState (QubitVec nRest)).mᴴ = (MState.uniform : MState (QubitVec nRest)).m :=
        (MState.uniform : MState (QubitVec nRest)).M.H.eq
      have hre : (MState.uniform : MState (QubitVec nRest)).m.trace.re = 1 := by
        have h := (MState.uniform : MState (QubitVec nRest)).tr
        rwa [HermitianMat.trace_eq_re_trace] at h
      have him : (MState.uniform : MState (QubitVec nRest)).m.trace.im = 0 := by
        have hconj : star (MState.uniform : MState (QubitVec nRest)).m.trace =
            (MState.uniform : MState (QubitVec nRest)).m.trace := by
          rw [← Matrix.trace_conjTranspose, hH]
        have := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith only [this]
      exact Complex.ext hre him
    rw [htr_sub, hQ_sub]
    change (Matrix.kroneckerMap (· * ·) ρ.m (MState.uniform : MState (QubitVec nRest)).m *
      Matrix.kroneckerMap (· * ·) (pauliMat (blockPauli mBig j)) (1 : Matrix (QubitVec nRest) (QubitVec nRest) ℂ)).trace = _
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker, htr_u, mul_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rfl
  let gProj : (Fin (n * n) → ℝ) → (Fin mBig → ℝ) := fun v j => v (idxMap j)
  have hgProj_meas : Measurable gProj := measurable_pi_iff.mpr fun j => measurable_pi_apply (idxMap j)
  have hpre_big : ∀ ρ : MState (QubitVec ((mBig + 1) / 2)),
      {v : Fin (n * n) → ℝ | pauliEstSuccess L ε ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm) v} ⊆
        gProj ⁻¹' {w : Fin mBig → ℝ | pauliEstSuccess (blockPauli mBig) ε ρ w} := by
    intro ρ v hv j
    have h1 := hv (idxMap j)
    rwa [hexp_big ρ j] at h1
  have hε2_pos : 0 < ε ^ (-2 : ℤ) := by rw [_root_.zpow_neg, zpow_two]; positivity
  have hfac_pos : 0 < ε ^ (-2 : ℤ) * paperLog (1 / δ) := mul_pos hε2_pos (paperLog_pos _)
  refine ⟨congrArg (· + nCol) hnTot_eq, ?_, ?_, ?_, ?_⟩
  · -- Part (1): Adaptive pairs (`B = 2`) measurable upper bound via `finiteToMeasurable`.
    obtain ⟨Q, hQ⟩ := threeBounds_ub_finite_meas n hn hε0 hε1 hδ0 hδ1
    refine ⟨finiteToMeasurable (fun _ => 0) Q, fun ρ => ?_⟩
    obtain ⟨hterm, hfin, hcop, hev⟩ := finiteToMeasurable_props (fun _ => 0) Q (AdaptiveBatchProtocol.iidSupply ρ)
    refine ⟨hterm, hfin, ?_, ?_⟩
    · rw [hev (measurableSet_pauliEstSuccess L ε ρ)]; exact (hQ ρ).1
    · change (finiteToMeasurable (fun _ => 0) Q).expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply ρ) ≤ _
      rw [hcop]; exact (hQ ρ).2
  · -- Part (2): Matching adaptive pairs (`B = 2`) measurable lower bound via `threeBounds_lb_finite_meas`!
    obtain ⟨Msub, ρs, hmag, hfin_lb⟩ := threeBounds_lb_finite_meas n hn hε0 hε1 hδ0 hδ1
    refine ⟨Msub, ρs, hmag, fun prot hterm hfin hsucc => ?_⟩
    set LB : ℝ := (1 / (10 ^ 10 : ℝ)) * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ)
    obtain ⟨s, hs⟩ := exists_ge_div_three_of_forall_eta (fun s => prot.expectedCopies (ρs s)) LB fun η hη => by
      obtain ⟨Q, hQ_acc, hQ_cop⟩ := lift_finite_vector_lb prot ρs (fun s idx => (ρs s).exp_val (pauliHerm (L idx)))
        hδ0 (by linarith) hterm hfin hsucc hη
      obtain ⟨s, hs⟩ := hfin_lb Q hQ_acc
      exact ⟨s, hs.trans (hQ_cop s)⟩
    refine ⟨s, ?_⟩
    have : (1 / (3 * 10 ^ 10 : ℝ)) * ε ^ (-2 : ℤ) * min (n : ℝ) (ε ^ (-2 : ℤ)) * paperLog ((n : ℝ) / δ) = LB / 3 := by
      dsimp only [LB]; ring
    rwa [this]
  · -- Part (3): Adaptive singles (`B = 1`) measurable lower bound via `anticomm_singles_lb_measurable`!
    intro prot hterm hfin hsucc
    let prot' := ((prot.reindex eQ).absorbRight (MState.uniform : MState (QubitVec nRest))).mapOut gProj hgProj_meas
    have hpath' : ∀ ρ : MState (QubitVec ((mBig + 1) / 2)),
        prot'.pathMeasure (AdaptiveBatchProtocol.iidSupply ρ) =
          prot.pathMeasure (AdaptiveBatchProtocol.iidSupply ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm)) := fun ρ => by
      change ((prot.reindex eQ).absorbRight _).pathMeasure _ = _
      rw [MeasurableAdaptiveProtocol.absorbRight_pathMeasure, batchSupplyTensorRight_iid,
        MeasurableAdaptiveProtocol.reindex_pathMeasure, batchSupplyRelabel_iid]
    have hterm' : ∀ ρ, prot'.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) := fun ρ => by
      unfold MeasurableAdaptiveProtocol.terminatesAS; rw [hpath' ρ]; exact hterm _
    have hfin' : ∀ ρ, prot'.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ) := fun ρ => by
      unfold MeasurableAdaptiveProtocol.hasFiniteCopies MeasurableAdaptiveProtocol.expectedCopiesENN
      rw [hpath' ρ]; exact hfin _
    have hsucc' : ∀ ρ, 1 - δ ≤ prot'.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
        {w | pauliEstSuccess (blockPauli mBig) ε ρ w} := fun ρ => by
      rw [(((prot.reindex eQ).absorbRight _).mapOut_props gProj hgProj_meas _).2.2.2.2.2]
      unfold MeasurableAdaptiveProtocol.eventProb
      rw [MeasurableAdaptiveProtocol.absorbRight_pathMeasure, batchSupplyTensorRight_iid,
        MeasurableAdaptiveProtocol.reindex_pathMeasure, batchSupplyRelabel_iid]
      refine (hsucc ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm)).trans ?_
      unfold MeasurableAdaptiveProtocol.eventProb
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω ⟨h1, h2⟩ => ⟨h1, hpre_big ρ h2⟩)
    obtain ⟨ρ, hρ⟩ := anticomm_singles_lb_measurable mBig hmBig_ge1 hε0 hε1 hδ0 hδ1 prot' hterm' hfin' hsucc'
    refine ⟨(ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm, ?_⟩
    have hcop : prot'.expectedCopies ρ = prot.expectedCopies ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm) := by
      unfold MeasurableAdaptiveProtocol.expectedCopies MeasurableAdaptiveProtocol.expectedCopiesSupply
        MeasurableAdaptiveProtocol.expectedCopiesENN
      rw [hpath' ρ]; rfl
    rw [hcop] at hρ
    have hmBig_r : (n : ℝ) ≤ 2 * (mBig : ℝ) := by exact_mod_cast hmBig_ge
    have hstep : (1 / (6 * 10 ^ 6 : ℝ)) * (n : ℝ) * (ε ^ (-2 : ℤ) * paperLog (1 / δ)) ≤
        (1 / (3 * 10 ^ 6 : ℝ)) * (mBig : ℝ) * (ε ^ (-2 : ℤ) * paperLog (1 / δ)) := by
      nlinarith only [hmBig_r, hfac_pos]
    have hrew1 : (1 / (6 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) =
        (1 / (6 * 10 ^ 6 : ℝ)) * (n : ℝ) * (ε ^ (-2 : ℤ) * paperLog (1 / δ)) := by ring
    have hrew2 : (1 / (3 * 10 ^ 6 : ℝ)) * (mBig : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) =
        (1 / (3 * 10 ^ 6 : ℝ)) * (mBig : ℝ) * (ε ^ (-2 : ℤ) * paperLog (1 / δ)) := by ring
    linarith only [hρ, hstep, hrew1, hrew2]
  · -- Part (4): Private-randomized nonadaptive pairs (`B = 2`, `MixNonadaptiveSchedule`) lower bound!
    intro M hterm hfin hsucc
    let M' := ((M.reindex eQ).absorbRight (MState.uniform : MState (QubitVec nRest))).mapOut gProj hgProj_meas
    have hpath' : ∀ (ξ : M.Ξ) (ρ : MState (QubitVec ((mBig + 1) / 2))),
        (M'.sched ξ).toAdaptive.pathMeasure (AdaptiveBatchProtocol.iidSupply ρ) =
          (M.sched ξ).toAdaptive.pathMeasure (AdaptiveBatchProtocol.iidSupply ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm)) :=
      fun ξ ρ => by
        change (((M.sched ξ).reindex eQ).absorbRight _).toAdaptive.pathMeasure _ = _
        rw [MeasurableNonadaptiveProtocol.absorbRight_pathMeasure, batchSupplyTensorRight_iid,
          MeasurableNonadaptiveProtocol.reindex_pathMeasure, batchSupplyRelabel_iid]
    have hterm' : ∀ ρ, M'.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) := fun ρ => by
      filter_upwards [hterm ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm)] with ξ hξ
      unfold MeasurableAdaptiveProtocol.terminatesAS; rw [hpath' ξ ρ]; exact hξ
    have hfin' : ∀ ρ, M'.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ) := fun ρ => by
      unfold MixNonadaptiveSchedule.hasFiniteCopies MixNonadaptiveSchedule.expectedCopiesENN
      have heq : (fun ξ => (M'.sched ξ).toAdaptive.expectedCopiesENN (AdaptiveBatchProtocol.iidSupply ρ)) =
          (fun ξ => (M.sched ξ).toAdaptive.expectedCopiesENN (AdaptiveBatchProtocol.iidSupply
            ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm))) := by
        funext ξ; unfold MeasurableAdaptiveProtocol.expectedCopiesENN; rw [hpath' ξ ρ]; rfl
      rw [heq]; exact hfin _
    have hsucc' : ∀ ρ, 1 - δ ≤ M'.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
        {w | pauliEstSuccess (blockPauli mBig) ε ρ w} := by
      intro ρ
      let ρLift := (ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm
      have hpt : ∀ ξ : M.Ξ,
          (M.sched ξ).toAdaptive.eventProb (AdaptiveBatchProtocol.iidSupply ρLift) {v | pauliEstSuccess L ε ρLift v} ≤
            (M'.sched ξ).toAdaptive.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
              {w | pauliEstSuccess (blockPauli mBig) ε ρ w} := by
        intro ξ
        have hmap := (((((M.sched ξ).reindex eQ).absorbRight (MState.uniform : MState (QubitVec nRest))).toAdaptive).mapOut_props
          gProj hgProj_meas (AdaptiveBatchProtocol.iidSupply ρ)).2.2.2.2.2 {w | pauliEstSuccess (blockPauli mBig) ε ρ w}
        change _ ≤ (((((M.sched ξ).reindex eQ).absorbRight (MState.uniform : MState (QubitVec nRest))).toAdaptive).mapOut gProj hgProj_meas).eventProb _ _
        rw [hmap]
        unfold MeasurableAdaptiveProtocol.eventProb
        rw [MeasurableNonadaptiveProtocol.absorbRight_pathMeasure, batchSupplyTensorRight_iid,
          MeasurableNonadaptiveProtocol.reindex_pathMeasure, batchSupplyRelabel_iid]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω ⟨h1, h2⟩ => ⟨h1, hpre_big ρ h2⟩)
      have hint1 : Integrable (fun ξ => (M.sched ξ).toAdaptive.eventProb (AdaptiveBatchProtocol.iidSupply ρLift)
          {v | pauliEstSuccess L ε ρLift v}) M.seedMeasure :=
        Integrable.of_bound (M.measurable_eventProb _ _ (measurableSet_pauliEstSuccess L ε ρLift)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ξ => by
            rw [Real.norm_eq_abs, abs_of_nonneg ((M.sched ξ).toAdaptive.eventProb_nonneg _ _)]
            exact (M.sched ξ).toAdaptive.eventProb_le_one _ _)
      have hint2 : Integrable (fun ξ => (M'.sched ξ).toAdaptive.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
          {w | pauliEstSuccess (blockPauli mBig) ε ρ w}) M'.seedMeasure :=
        Integrable.of_bound (M'.measurable_eventProb _ _ (measurableSet_pauliEstSuccess (blockPauli mBig) ε ρ)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ξ => by
            rw [Real.norm_eq_abs, abs_of_nonneg ((M'.sched ξ).toAdaptive.eventProb_nonneg _ _)]
            exact (M'.sched ξ).toAdaptive.eventProb_le_one _ _)
      exact (hsucc ρLift).trans (integral_mono hint1 hint2 hpt)
    obtain ⟨ρ, hρ⟩ := anticomm_mix_nonadaptive_pairs_lb mBig hmBig_ge1 hε0 hε1 hδ0 hδ1 M' hterm' hfin' hsucc'
    refine ⟨(ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm, ?_⟩
    have hcop : M'.expectedCopies ρ = M.expectedCopies ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm) := by
      have henn : M'.expectedCopiesENN (AdaptiveBatchProtocol.iidSupply ρ) =
          M.expectedCopiesENN (AdaptiveBatchProtocol.iidSupply
            ((ρ ⊗ᴹ (MState.uniform : MState (QubitVec nRest))).relabel eQ.symm)) := by
        unfold MixNonadaptiveSchedule.expectedCopiesENN
        refine lintegral_congr fun ξ => ?_
        unfold MeasurableAdaptiveProtocol.expectedCopiesENN; rw [hpath' ξ ρ]; rfl
      exact congrArg ENNReal.toReal henn
    rw [hcop] at hρ
    have hmBig_r : (n : ℝ) ≤ 2 * (mBig : ℝ) := by exact_mod_cast hmBig_ge
    have hstep : (1 / (2 * 10 ^ 6 : ℝ)) * (n : ℝ) * (ε ^ (-2 : ℤ) * paperLog (1 / δ)) ≤
        (1 / (10 ^ 6 : ℝ)) * (mBig : ℝ) * (ε ^ (-2 : ℤ) * paperLog (1 / δ)) := by
      nlinarith only [hmBig_r, hfac_pos]
    have hrew1 : (1 / (2 * 10 ^ 6 : ℝ)) * (n : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) =
        (1 / (2 * 10 ^ 6 : ℝ)) * (n : ℝ) * (ε ^ (-2 : ℤ) * paperLog (1 / δ)) := by ring
    have hrew2 : (1 / (10 ^ 6 : ℝ)) * (mBig : ℝ) * ε ^ (-2 : ℤ) * paperLog (1 / δ) =
        (1 / (10 ^ 6 : ℝ)) * (mBig : ℝ) * (ε ^ (-2 : ℤ) * paperLog (1 / δ)) := by ring
    linarith only [hρ, hstep, hrew1, hrew2]

end PauliSignsMeasurable

/-! ## Section 4: Lifted Symmetric Transfer, Fixed-Accuracy Weyl, Prop. I.4, & Cor. J.1 (#4, #5, #6, #7) -/

section SymmetricWeylInteriorMeasurable

open scoped Classical

private lemma probEvent_randPhaseTranscriptLaw {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (Q : AdaptiveBatchProtocol d Out B) (ρ : MState d) (E : AdaptiveBatchProtocol.Transcript Q → Prop)
    [DecidablePred E] :
    probEvent (randPhaseTranscriptLaw Q ρ) E =
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => probEvent (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s))) E) := by
  unfold probEvent randPhaseTranscriptLaw probExpect
  simp only [Finset.sum_filter]
  change ∑ τ : AdaptiveBatchProtocol.Transcript Q,
      (if E τ then ∑ s : d → Bool, (ProbDistribution.uniform (α := d → Bool) s : ℝ) *
        (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) τ : ℝ) else 0) = _
  have hpush : ∀ τ : AdaptiveBatchProtocol.Transcript Q,
      (if E τ then ∑ s : d → Bool, (ProbDistribution.uniform (α := d → Bool) s : ℝ) *
        (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) τ : ℝ) else 0) =
      ∑ s : d → Bool, (ProbDistribution.uniform (α := d → Bool) s : ℝ) *
        (if E τ then (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) τ : ℝ) else 0) := by
    intro τ; split_ifs <;> simp
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]

private lemma probEvent_ensembleTranscriptLaw {d Out Ω : Type} [Fintype d] [DecidableEq d]
    [Fintype Ω] {B : ℕ}
    (Q : AdaptiveBatchProtocol d Out B) (μ : ProbDistribution Ω) (ψ : Ω → Ket d)
    (E : AdaptiveBatchProtocol.Transcript Q → Prop) [DecidablePred E] :
    probEvent (ensembleTranscriptLaw Q μ ψ) E =
      probExpect μ
        (fun ω => probEvent (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω)))) E) := by
  unfold probEvent ensembleTranscriptLaw probExpect
  simp only [Finset.sum_filter]
  change ∑ τ : AdaptiveBatchProtocol.Transcript Q,
      (if E τ then ∑ ω : Ω, (μ ω : ℝ) *
        (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) τ : ℝ) else 0) = _
  have hpush : ∀ τ : AdaptiveBatchProtocol.Transcript Q,
      (if E τ then ∑ ω : Ω, (μ ω : ℝ) *
        (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) τ : ℝ) else 0) =
      ∑ ω : Ω, (μ ω : ℝ) *
        (if E τ then (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ ω))) τ : ℝ) else 0) := by
    intro τ; split_ifs <;> simp
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => by rw [← Finset.mul_sum]

/-- **4a. Lemma I.3 — Symmetric-State Transfer (Measurable Adaptive Protocols, `app_symmetric.tex`):**
    For ANY `MeasurableAdaptiveProtocol d Out B` with total copies `≤ m` along every trajectory and
    ANY measurable output event `E : Set Out`, the averaged output probability under the random-phase
    pure states `randPhaseState ρ s` differs from the symmetric-state output probability by AT MOST
    the EXACT zero-slack paper constant `(1 / 2) m² h + (exp (m² h / 2) - 1)` (`h = ‖ρ.m‖`). -/
theorem lem_sym_transfer_measurable {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B m : ℕ}
    (ρ : MState d)
    (P : MeasurableAdaptiveProtocol d Out B)
    (hterm_sym : P.terminatesAS (symSupply ρ))
    (hterm_pure : ∀ s : d → Bool,
      P.terminatesAS (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)))
    (hcap : ∀ ω : Path P.Ω, P.totalCopies ω ≤ (m : ENNReal)) :
    let h := ‖ρ.m‖
    (∀ A : HermitianMat d ℂ, ‖A.mat‖ ≤ 1 →
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => (randPhaseState ρ s).exp_val A) = ρ.exp_val A ∧
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => ((randPhaseState ρ s).exp_val A - ρ.exp_val A) ^ 2) ≤ 2 * h) ∧
    ∀ {E : Set Out}, MeasurableSet E →
      |probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => P.eventProb (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) E) -
        P.eventProb (symSupply ρ) E| ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1) := by
  intro h
  refine ⟨(lem_sym_transfer (m := 0) ρ (.halt PUnit.unit : AdaptiveBatchProtocol d PUnit 0)
      (fun _ => Nat.zero_le 0)).1, ?_⟩
  intro E hE
  classical
  apply le_of_forall_pos_le_add
  intro ε hε
  set η : ℝ := ε / 2
  have hη : 0 < η := by positivity
  let S : Option (d → Bool) → AdaptiveBatchProtocol.BatchSupply d B
    | none => symSupply ρ
    | some s => AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)
  have hterm_all : ∀ i : Option (d → Bool), P.terminatesAS (S i) := by
    rintro (_ | s)
    · exact hterm_sym
    · exact hterm_pure s
  obtain ⟨Q, hQ_cap, hQ_ev⟩ := P.measurable_to_finite_transfer_bounded S (fun _ => E) (fun _ => hE)
    hterm_all hcap hη
  let EvQ : AdaptiveBatchProtocol.Transcript Q → Prop := fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E
  have htv := (lem_sym_transfer ρ Q hQ_cap).2
  have hdiff_Q : |probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)))
          EvQ (Classical.decPred _)) -
      @probEvent _ _ (Q.transcriptLaw (symSupply ρ)) EvQ (Classical.decPred _)| ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1) := by
    have heq := @probEvent_randPhaseTranscriptLaw d Out _ _ B Q ρ EvQ (Classical.decPred _)
    rw [← heq]
    exact (@abs_event_diff_le_tvDist _ _ (randPhaseTranscriptLaw Q ρ) (Q.transcriptLaw (symSupply ρ))
      EvQ (Classical.decPred _)).trans htv
  have havg_err : |probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => P.eventProb (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) E) -
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)))
          EvQ (Classical.decPred _))| ≤ η := by
    rw [← probExpect_sub]
    calc |probExpect (ProbDistribution.uniform (α := d → Bool))
            (fun s => P.eventProb (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) E -
              @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)))
                EvQ (Classical.decPred _))|
        ≤ probExpect (ProbDistribution.uniform (α := d → Bool))
            (fun s => |P.eventProb (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) E -
              @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)))
                EvQ (Classical.decPred _)|) := by
            unfold probExpect
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
            rw [abs_mul, abs_of_nonneg (prob_nonneg _ _)]
      _ ≤ probExpect (ProbDistribution.uniform (α := d → Bool)) (fun _ => η) :=
            probExpect_mono _ fun s => by rw [abs_sub_comm]; exact hQ_ev (some s)
      _ = η := probExpect_const _ η
  have hsym_err : |@probEvent _ _ (Q.transcriptLaw (symSupply ρ)) EvQ (Classical.decPred _) -
      P.eventProb (symSupply ρ) E| ≤ η := hQ_ev none
  have htri : |probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => P.eventProb (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) E) -
      P.eventProb (symSupply ρ) E| ≤
      |probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => P.eventProb (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) E) -
        probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)))
            EvQ (Classical.decPred _))| +
      |probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)))
            EvQ (Classical.decPred _)) -
        @probEvent _ _ (Q.transcriptLaw (symSupply ρ)) EvQ (Classical.decPred _)| +
      |@probEvent _ _ (Q.transcriptLaw (symSupply ρ)) EvQ (Classical.decPred _) -
        P.eventProb (symSupply ρ) E| := by
    have h1 := abs_sub_le
      (probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => P.eventProb (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)) E))
      (probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)))
          EvQ (Classical.decPred _)))
      (P.eventProb (symSupply ρ) E)
    have h2 := abs_sub_le
      (probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s)))
          EvQ (Classical.decPred _)))
      (@probEvent _ _ (Q.transcriptLaw (symSupply ρ)) EvQ (Classical.decPred _))
      (P.eventProb (symSupply ρ) E)
    linarith only [h1, h2]
  have hη_eq : η + η = ε := by dsimp only [η]; ring
  linarith only [htri, havg_err, hdiff_Q, hsym_err, hη_eq]

/-- **4b. Lemma I.3 (Real-Eigenbasis Version) — Measurable Adaptive Protocols:**
    Exact zero-slack measurable transfer for real symmetric states `ρ` (`IsRealMatrix ρ.m`) and
    real random-phase pure states `realRandPhaseKet ρ hreal s`. -/
theorem lem_sym_transfer_real_measurable {d Out : Type} [Fintype d] [DecidableEq d]
    [MeasurableSpace Out] {B m : ℕ}
    (ρ : MState d) (hreal : IsRealMatrix ρ.m)
    (P : MeasurableAdaptiveProtocol d Out B)
    (hterm_sym : P.terminatesAS (symSupply ρ))
    (hterm_pure : ∀ s : d → Bool,
      P.terminatesAS (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))))
    (hcap : ∀ ω : Path P.Ω, P.totalCopies ω ≤ (m : ENNReal)) :
    let h := ‖ρ.m‖
    (∀ s : d → Bool, IsRealKet (realRandPhaseKet ρ hreal s)) ∧
    (∀ A : HermitianMat d ℂ, ‖A.mat‖ ≤ 1 →
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => (MState.pure (realRandPhaseKet ρ hreal s)).exp_val A) = ρ.exp_val A ∧
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => ((MState.pure (realRandPhaseKet ρ hreal s)).exp_val A - ρ.exp_val A) ^ 2) ≤ 2 * h) ∧
    ∀ {E : Set Out}, MeasurableSet E →
      |probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => P.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))) E) -
        P.eventProb (symSupply ρ) E| ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1) := by
  intro h
  have hbase := lem_sym_transfer_real (m := 0) ρ hreal (.halt PUnit.unit : AdaptiveBatchProtocol d PUnit 0)
    (fun _ => Nat.zero_le 0)
  refine ⟨hbase.1, hbase.2.1, ?_⟩
  intro E hE
  classical
  apply le_of_forall_pos_le_add
  intro ε hε
  set η : ℝ := ε / 2
  have hη : 0 < η := by positivity
  let S : Option (d → Bool) → AdaptiveBatchProtocol.BatchSupply d B
    | none => symSupply ρ
    | some s => AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))
  have hterm_all : ∀ i : Option (d → Bool), P.terminatesAS (S i) := by
    rintro (_ | s)
    · exact hterm_sym
    · exact hterm_pure s
  obtain ⟨Q, hQ_cap, hQ_ev⟩ := P.measurable_to_finite_transfer_bounded S (fun _ => E) (fun _ => hE)
    hterm_all hcap hη
  let EvQ : AdaptiveBatchProtocol.Transcript Q → Prop := fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E
  have htv := (lem_sym_transfer_real ρ hreal Q hQ_cap).2.2
  have hdiff_Q : |probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))))
          EvQ (Classical.decPred _)) -
      @probEvent _ _ (Q.transcriptLaw (symSupply ρ)) EvQ (Classical.decPred _)| ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * h + (Real.exp ((m : ℝ) ^ 2 * h / 2) - 1) := by
    have heq := @probEvent_ensembleTranscriptLaw d Out (d → Bool) _ _ _ B Q
      (ProbDistribution.uniform (α := d → Bool)) (realRandPhaseKet ρ hreal) EvQ (Classical.decPred _)
    rw [← heq]
    exact (@abs_event_diff_le_tvDist _ _
      (ensembleTranscriptLaw Q (ProbDistribution.uniform (α := d → Bool)) (realRandPhaseKet ρ hreal))
      (Q.transcriptLaw (symSupply ρ)) EvQ (Classical.decPred _)).trans htv
  have havg_err : |probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => P.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))) E) -
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))))
          EvQ (Classical.decPred _))| ≤ η := by
    rw [← probExpect_sub]
    calc |probExpect (ProbDistribution.uniform (α := d → Bool))
            (fun s => P.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))) E -
              @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))))
                EvQ (Classical.decPred _))|
        ≤ probExpect (ProbDistribution.uniform (α := d → Bool))
            (fun s => |P.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))) E -
              @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))))
                EvQ (Classical.decPred _)|) := by
            unfold probExpect
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
            rw [abs_mul, abs_of_nonneg (prob_nonneg _ _)]
      _ ≤ probExpect (ProbDistribution.uniform (α := d → Bool)) (fun _ => η) :=
            probExpect_mono _ fun s => by rw [abs_sub_comm]; exact hQ_ev (some s)
      _ = η := probExpect_const _ η
  have hsym_err : |@probEvent _ _ (Q.transcriptLaw (symSupply ρ)) EvQ (Classical.decPred _) -
      P.eventProb (symSupply ρ) E| ≤ η := hQ_ev none
  have htri : |probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => P.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))) E) -
      P.eventProb (symSupply ρ) E| ≤
      |probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => P.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))) E) -
        probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))))
            EvQ (Classical.decPred _))| +
      |probExpect (ProbDistribution.uniform (α := d → Bool))
          (fun s => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))))
            EvQ (Classical.decPred _)) -
        @probEvent _ _ (Q.transcriptLaw (symSupply ρ)) EvQ (Classical.decPred _)| +
      |@probEvent _ _ (Q.transcriptLaw (symSupply ρ)) EvQ (Classical.decPred _) -
        P.eventProb (symSupply ρ) E| := by
    have h1 := abs_sub_le
      (probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => P.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))) E))
      (probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))))
          EvQ (Classical.decPred _)))
      (P.eventProb (symSupply ρ) E)
    have h2 := abs_sub_le
      (probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => @probEvent _ _ (Q.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (realRandPhaseKet ρ hreal s))))
          EvQ (Classical.decPred _)))
      (@probEvent _ _ (Q.transcriptLaw (symSupply ρ)) EvQ (Classical.decPred _))
      (P.eventProb (symSupply ρ) E)
    linarith only [h1, h2]
  have hη_eq : η + η = ε := by dsimp only [η]; ring
  linarith only [htri, havg_err, hdiff_Q, hsym_err, hη_eq]

/-- **5. Fixed-Accuracy Weyl Batch Lower Bound (Measurable Adaptive Protocols, `app_batch.tex:23–60`):**
    Black-box 3-run median lift of `weyl_fixed_accuracy_batch_lb` to arbitrary
    `MeasurableAdaptiveProtocol (ZMod p) ((ZMod p × {b : ZMod p // b ≠ 0}) → ℝ × ℝ) B`. -/
theorem weyl_fixed_accuracy_batch_lb_measurable {M : ℕ} (hM : 9 ≤ M) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (hp_odd : p ≠ 2),
      Real.sqrt (M : ℝ) / 2 < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (M : ℝ) ∧ p ^ 2 - 1 ≤ M ∧
      ∀ (B : ℕ) (_hB : 1 ≤ B)
        (P : MeasurableAdaptiveProtocol (ZMod p) ((ZMod p × {b : ZMod p // b ≠ 0}) → ℝ × ℝ) B),
        P.terminatesAS (AdaptiveBatchProtocol.iidSupply (MState.uniform (d := ZMod p))) →
        P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (MState.uniform (d := ZMod p))) →
        (∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
          P.terminatesAS (AdaptiveBatchProtocol.iidSupply (weylAltState p hp_odd ab.1 ab.2)) ∧
          P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (weylAltState p hp_odd ab.1 ab.2))) →
        (2 / 3 : ℝ) ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (MState.uniform (d := ZMod p)))
          {v | ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
            |(v ab).1 - (MState.uniform (d := ZMod p)).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
            |(v ab).2 - (MState.uniform (d := ZMod p)).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10} →
        (∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
          (2 / 3 : ℝ) ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (weylAltState p hp_odd ab.1 ab.2))
            {v | |(v ab).1 - (weylAltState p hp_odd ab.1 ab.2).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
                 |(v ab).2 - (weylAltState p hp_odd ab.1 ab.2).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10}) →
        p ≤ B ∨
          (2 / 27 : ℝ) ≤ P.expectedCopies (MState.uniform (d := ZMod p)) *
            ((B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ)) / ((p : ℝ) - 1)) := by
  classical
  obtain ⟨p, hp_fact, hp_odd, hgt, hle, hsq, hbase⟩ := weyl_fixed_accuracy_batch_lb hM
  refine ⟨p, hp_fact, hp_odd, hgt, hle, hsq, ?_⟩
  intro B hB P hterm0 hfin0 htfW hsucc0 hsuccW
  by_cases hBp : p ≤ B
  · exact Or.inl hBp
  · right
    let idxT := ZMod p × {b : ZMod p // b ≠ 0}
    let C_fac : ℝ := (B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ)) / ((p : ℝ) - 1)
    have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by
      have hp2 : 2 ≤ p := hp_fact.out.two_le
      have : 3 ≤ p := by omega
      exact_mod_cast this
    have hC_nn : 0 ≤ C_fac := by
      dsimp only [C_fac]
      exact div_nonneg (by positivity) (by linarith only [hp_ge3])
    apply le_of_forall_pos_le_add
    intro ε_sl hε_sl
    let η : ℝ := ε_sl / (C_fac + 1)
    have hη : 0 < η := div_pos hε_sl (by linarith only [hC_nn])
    obtain ⟨η₀, hη₀, hboost⟩ := threeRun_boost_exists_eta (δ := 1 / 3) (by norm_num) (by norm_num)
    let η' : ℝ := min η η₀
    have hη' : 0 < η' := lt_min hη hη₀
    let S : Option idxT → AdaptiveBatchProtocol.BatchSupply (ZMod p) B
      | none => AdaptiveBatchProtocol.iidSupply (MState.uniform (d := ZMod p))
      | some ab => AdaptiveBatchProtocol.iidSupply (weylAltState p hp_odd ab.1 ab.2)
    let E_ab : idxT → MState (ZMod p) → Set (idxT → ℝ × ℝ) := fun ab σ =>
      {v | |(v ab).1 - σ.exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
           |(v ab).2 - σ.exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10}
    have hE_ab_meas : ∀ ab σ, MeasurableSet (E_ab ab σ) := fun ab σ => by
      have h1 : Measurable (fun v : idxT → ℝ × ℝ => |(v ab).1 - σ.exp_val (weylReHerm p ab.1 ab.2.1)|) :=
        continuous_abs.measurable.comp ((measurable_fst.comp (measurable_pi_apply ab)).sub measurable_const)
      have h2 : Measurable (fun v : idxT → ℝ × ℝ => |(v ab).2 - σ.exp_val (weylImHerm p ab.1 ab.2.1)|) :=
        continuous_abs.measurable.comp ((measurable_snd.comp (measurable_pi_apply ab)).sub measurable_const)
      exact (h1 measurableSet_Iic).inter (h2 measurableSet_Iic)
    let E : Option idxT → Set (idxT → ℝ × ℝ)
      | none => ⋂ ab : idxT, E_ab ab (MState.uniform (d := ZMod p))
      | some ab => E_ab ab (weylAltState p hp_odd ab.1 ab.2)
    have hE_meas : ∀ i : Option idxT, MeasurableSet (E i) := by
      rintro (_ | ab)
      · exact MeasurableSet.iInter fun ab => hE_ab_meas ab _
      · exact hE_ab_meas ab _
    have hterm_all : ∀ i : Option idxT, P.terminatesAS (S i) := by
      rintro (_ | ab); exacts [hterm0, (htfW ab).1]
    have hfin_all : ∀ i : Option idxT, P.hasFiniteCopies (S i) := by
      rintro (_ | ab); exacts [hfin0, (htfW ab).2]
    obtain ⟨Q, hQ⟩ := P.measurable_to_finite_transfer S E hE_meas hterm_all hfin_all hη'
    let comb : (idxT → ℝ × ℝ) → (idxT → ℝ × ℝ) → (idxT → ℝ × ℝ) → (idxT → ℝ × ℝ) :=
      fun v₁ v₂ v₃ ab => (median3Real (v₁ ab).1 (v₂ ab).1 (v₃ ab).1, median3Real (v₁ ab).2 (v₂ ab).2 (v₃ ab).2)
    let Q3 := repeatThreeProtocol Q comb
    have hboost_ev : ∀ (i : Option idxT),
        (2 / 3 : ℝ) ≤ P.eventProb (S i) (E i) →
        (2 / 3 : ℝ) ≤ probEvent (Q3.transcriptLaw (S i))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) := by
      intro i hsi
      have hp_ge : 1 - (1 / 3 : ℝ) - η₀ ≤ @probEvent _ _ (Q.transcriptLaw (S i))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) := by
        have h1 := (abs_le.mp (hQ i).1).1
        have h3 : η' ≤ η₀ := min_le_right _ _
        linarith only [h1, hsi, h3]
      have hp_le1 : @probEvent _ _ (Q.transcriptLaw (S i))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) ≤ 1 :=
        @probEvent_le_one _ _ _ _ (Classical.decPred _)
      have hmaj : ∀ v₁ v₂ v₃ : idxT → ℝ × ℝ,
          ((v₁ ∈ E i ∧ v₂ ∈ E i) ∨ (v₁ ∈ E i ∧ v₃ ∈ E i) ∨ (v₂ ∈ E i ∧ v₃ ∈ E i)) →
          comb v₁ v₂ v₃ ∈ E i := by
        intro v₁ v₂ v₃ h
        cases i with
        | none =>
            refine Set.mem_iInter.mpr fun ab => ⟨?_, ?_⟩
            · apply median3Real_mem_interval
              rcases h with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
              · exact Or.inl ⟨(Set.mem_iInter.mp h1 ab).1, (Set.mem_iInter.mp h2 ab).1⟩
              · exact Or.inr (Or.inl ⟨(Set.mem_iInter.mp h1 ab).1, (Set.mem_iInter.mp h3 ab).1⟩)
              · exact Or.inr (Or.inr ⟨(Set.mem_iInter.mp h2 ab).1, (Set.mem_iInter.mp h3 ab).1⟩)
            · apply median3Real_mem_interval
              rcases h with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
              · exact Or.inl ⟨(Set.mem_iInter.mp h1 ab).2, (Set.mem_iInter.mp h2 ab).2⟩
              · exact Or.inr (Or.inl ⟨(Set.mem_iInter.mp h1 ab).2, (Set.mem_iInter.mp h3 ab).2⟩)
              · exact Or.inr (Or.inr ⟨(Set.mem_iInter.mp h2 ab).2, (Set.mem_iInter.mp h3 ab).2⟩)
        | some ab =>
            refine ⟨?_, ?_⟩
            · apply median3Real_mem_interval
              rcases h with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
              · exact Or.inl ⟨h1.1, h2.1⟩
              · exact Or.inr (Or.inl ⟨h1.1, h3.1⟩)
              · exact Or.inr (Or.inr ⟨h2.1, h3.1⟩)
            · apply median3Real_mem_interval
              rcases h with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
              · exact Or.inl ⟨h1.2, h2.2⟩
              · exact Or.inr (Or.inl ⟨h1.2, h3.2⟩)
              · exact Or.inr (Or.inr ⟨h2.2, h3.2⟩)
      have hrep := repeatThreeProtocol_event_ge Q comb (S i) (fun v => v ∈ E i) hmaj
      have hcongr : @probEvent _ _ (Q.transcriptLaw (S i))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) (Classical.decPred _) =
        probEvent (Q.transcriptLaw (S i)) (fun τ => AdaptiveBatchProtocol.transcriptOut τ ∈ E i) := by
        unfold probEvent; congr 1
      rw [hcongr] at hp_ge hp_le1
      have hbi := hboost _ hp_ge hp_le1
      have h23 : (2 / 3 : ℝ) = 1 - 1 / 3 := by norm_num
      rw [h23]
      exact hbi.trans (by convert hrep)
    have hE0_eq : E none = {v | ∀ ab : idxT,
        |(v ab).1 - (MState.uniform (d := ZMod p)).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
        |(v ab).2 - (MState.uniform (d := ZMod p)).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10} := by
      ext v; simp [E, E_ab]
    have hQ3_0 : (2 / 3 : ℝ) ≤ probEvent (Q3.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.uniform (d := ZMod p))))
        (fun τ => ∀ ab : idxT,
          |(AdaptiveBatchProtocol.transcriptOut τ ab).1 -
            (MState.uniform (d := ZMod p)).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
          |(AdaptiveBatchProtocol.transcriptOut τ ab).2 -
            (MState.uniform (d := ZMod p)).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10) := by
      have h1 := hboost_ev none (by rwa [hE0_eq])
      refine h1.trans (probEvent_mono _ fun τ hτ ab => ?_)
      exact Set.mem_iInter.mp hτ ab
    have hQ3_W : ∀ ab : idxT, (2 / 3 : ℝ) ≤ probEvent
        (Q3.transcriptLaw (AdaptiveBatchProtocol.iidSupply (weylAltState p hp_odd ab.1 ab.2)))
        (fun τ =>
          |(AdaptiveBatchProtocol.transcriptOut τ ab).1 -
            (weylAltState p hp_odd ab.1 ab.2).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
          |(AdaptiveBatchProtocol.transcriptOut τ ab).2 -
            (weylAltState p hp_odd ab.1 ab.2).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10) := fun ab => by
      have h1 := hboost_ev (some ab) (hsuccW ab)
      exact h1.trans (by
        convert @probEvent_mono _ _ _ _ _ (Classical.decPred _) (Classical.decPred _) fun τ hτ => hτ
        dsimp only [E, E_ab]; exact Iff.rfl)
    have hres := (hbase B hB Q3 hQ3_0 hQ3_W).resolve_left hBp
    have hcop3 : Q3.expectedCopies (MState.uniform (d := ZMod p)) ≤
        3 * (P.expectedCopies (MState.uniform (d := ZMod p)) + η) := by
      change Q3.expectedCopiesSupply (S none) ≤ 3 * (P.expectedCopiesSupply (S none) + η)
      rw [repeatThreeProtocol_expectedCopies]
      have hη_le : η' ≤ η := min_le_left _ _
      linarith only [(hQ none).2, hη_le]
    have hmul : Q3.expectedCopies (MState.uniform (d := ZMod p)) * C_fac ≤
        3 * (P.expectedCopies (MState.uniform (d := ZMod p)) + η) * C_fac :=
      mul_le_mul_of_nonneg_right hcop3 hC_nn
    have hηC : η * C_fac ≤ ε_sl := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hC_nn])]
      nlinarith only [hε_sl, hC_nn]
    have hres' : (2 / 9 : ℝ) ≤ 3 * (P.expectedCopies (MState.uniform (d := ZMod p)) + η) * C_fac :=
      hres.trans hmul
    linarith only [hres', hηC]

/-- Private finite-family helper for Proposition I.4 (mixed case): identical to `prop_weyl_mixed_for_list`,
    requiring accuracy ONLY on the finite family `{uniform} ∪ {involutionAltState (cs i) (±3ε)}`. -/
private lemma prop_weyl_mixed_finite_for_list {M : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hR : Real.exp 100 ≤ (M : ℝ) * ε ^ 2 / Real.log (M : ℝ))
    (wp : WeylParamBounds M ε)
    (cs : Fin M → Fin (4 * (2 * Nat.floor (Real.log ((M : ℝ) * ε ^ 2 / Real.log (M : ℝ)) / (360 * ε ^ 2)))) →
      GaloisField 2 (Nat.clog 2 (M ^ 6)))
    (hgood_pos :
      let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
      let T := R ^ (1 / 4 : ℝ)
      let η := R ^ (-(2 / 5 : ℝ))
      (M : ℝ)⁻¹ • (∑ i : Fin M, cappedSquare wp.l_pos (3 * ε) T (cs i)) ≤
        phaseMomentOp wp.l_pos (3 * ε) +
          (η / 8) • (1 + phaseMomentOp wp.l_pos (2 * (3 * ε) / (1 + (3 * ε) ^ 2))))
    (hgood_neg :
      let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
      let T := R ^ (1 / 4 : ℝ)
      let η := R ^ (-(2 / 5 : ℝ))
      (M : ℝ)⁻¹ • (∑ i : Fin M, cappedSquare wp.l_pos (-(3 * ε)) T (cs i)) ≤
        phaseMomentOp wp.l_pos (-(3 * ε)) +
          (η / 8) • (1 + phaseMomentOp wp.l_pos (2 * (-(3 * ε)) / (1 + (-(3 * ε)) ^ 2))))
    (ha_le : ∀ b : Bool, |if b then 3 * ε else -(3 * ε)| ≤ 1) :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let l := Nat.clog 2 (M ^ 6)
    let B := Nat.floor (Real.log R / (360 * ε ^ 2))
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    ∀ (P : AdaptiveBatchProtocol (GaloisField 2 l) (Fin M → ℝ) B),
      (1 - δ ≤ @probEvent _ _ (AdaptiveBatchProtocol.transcriptLaw P
          (AdaptiveBatchProtocol.iidSupply (MState.uniform (d := GaloisField 2 l))))
        (fun τ => ∀ i : Fin M,
          |AdaptiveBatchProtocol.transcriptOut τ i -
            (MState.uniform (d := GaloisField 2 l)).exp_val (realInvolution wp.l_pos (cs i))| ≤ ε)
        (Classical.decPred _)) →
      (∀ ib : Fin M × Bool,
        let ρi := involutionAltState wp.l_pos (cs ib.1) (if ib.2 then 3 * ε else -(3 * ε)) (ha_le ib.2)
        1 - δ ≤ @probEvent _ _ (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρi))
          (fun τ => ∀ i : Fin M,
            |AdaptiveBatchProtocol.transcriptOut τ i - ρi.exp_val (realInvolution wp.l_pos (cs i))| ≤ ε)
          (Classical.decPred _)) →
      (1 / 300000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) ≤
        AdaptiveBatchProtocol.expectedCopies P (MState.uniform (d := GaloisField 2 l)) := by
  classical
  intro R l B P hsucc0 hsuccAlt
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  have hM_pos : 0 < M := by have := wp.M_ge_three; omega
  have : Nonempty (Fin M × Bool) := ⟨(⟨0, hM_pos⟩, true)⟩
  have hB_pos : 0 < B := Nat.lt_of_lt_of_le (by norm_num) wp.B_ge_4
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR
  set T : ℝ := R ^ (1 / 4 : ℝ)
  set η : ℝ := R ^ (-(2 / 5 : ℝ))
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hR_pos _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hR_pos _
  have hlogR_pos : 0 < Real.log R := by linarith only [wp.logR_bounds.1]
  have ha_pos_lt : |3 * ε| < 1 := by rw [abs_of_pos (by linarith only [hε0])]; linarith only [hε1]
  have ha_neg_lt : |-(3 * ε)| < 1 := by rwa [abs_neg]
  let ρ₀ := MState.uniform (d := GaloisField 2 l)
  let signVal : Bool → ℝ := fun b => if b then 3 * ε else -(3 * ε)
  have hsign_lt : ∀ b : Bool, |signVal b| < 1 := fun b => by cases b <;> simpa [signVal] using ha_pos_lt
  let alt : Fin M × Bool → MState (GaloisField 2 l) := fun ib =>
    involutionAltState wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le
  let μ : ProbDistribution (Fin M × Bool) := ProbDistribution.uniform
  have h2B : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → GaloisField 2 l)),
      probExpect μ (fun ib =>
        klDiv (Λ.measure (ρ₀ ⊗ᴹ^ (2 * B))) (Λ.measure (alt ib ⊗ᴹ^ (2 * B)))) ≤
      19 * η * Real.log R := by
    intro m Λ
    rw [probExpect_uniform_fin_bool hM_pos]
    have hpos := mixed_batch_kl_le wp.l_pos hM_pos hR ha_pos_lt hT_pos cs hgood_pos
      wp.contraction_le wp.gentle_restore_le wp.pow4_tail_le wp.inv_moment_le Λ
    have hneg_pow4 : (T ^ 3)⁻¹ * (1 + 6 * (-(3 * ε)) ^ 2 + (-(3 * ε)) ^ 4) ^ (2 * B) ≤ η := by
      have hsq : (-(3 * ε)) ^ 2 = (3 * ε) ^ 2 := neg_sq _
      have h4 : (-(3 * ε)) ^ 4 = (3 * ε) ^ 4 := by ring
      rw [hsq, h4]; exact wp.pow4_tail_le
    have hneg_inv : ((1 - (-(3 * ε)) ^ 2) ^ (2 * B))⁻¹ ≤ R := by
      rw [neg_sq]; exact wp.inv_moment_le
    have hneg := mixed_batch_kl_le wp.l_pos hM_pos hR ha_neg_lt hT_pos cs hgood_neg
      wp.contraction_le wp.gentle_restore_le hneg_pow4 hneg_inv Λ
    dsimp only [ρ₀, alt, signVal, η]
    simp only [↓reduceIte, Bool.false_eq_true]
    linarith only [hpos, hneg]
  have hac_step : ∀ (ib : Fin M × Bool) (k : ℕ) (_hk : k ≤ B) (m : ℕ)
      (Λ : POVM (Fin m) (Fin k → GaloisField 2 l)),
      AbsCont (Λ.measure (ρ₀ ⊗ᴹ^ k)) (Λ.measure (alt ib ⊗ᴹ^ k)) :=
    fun ib k _ m Λ => involutionAltState_absCont_npow wp.l_pos (cs ib.1) (hsign_lt ib.2) Λ
  have hkl_upper := adaptive_batch_kl_reduction hB_pos P ρ₀ μ alt hac_step (by positivity) h2B
  let E : (Fin M × Bool) → AdaptiveBatchProtocol.Transcript P → Prop := fun ib τ =>
    ε < |AdaptiveBatchProtocol.transcriptOut τ ib.1 - signVal ib.2|
  have hac_tr : ∀ ib : Fin M × Bool,
      AbsCont (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀))
        (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib))) :=
    fun ib => AdaptiveBatchProtocol.transcriptLaw_absCont P _ _ (fun k hk m Λ => hac_step ib k hk m Λ)
  have hjoint := avg_klDiv_ge_binaryKL_and_pinsker μ
    (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀))
    (fun ib => AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib)))
    hac_tr E
  set pE : ℝ := probExpect μ (fun ib =>
    probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) (E ib))
  set qE : ℝ := probExpect μ (fun ib =>
    probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib))) (E ib))
  have hpE_ge : 1 - δ / 2 ≤ pE := by
    let succ0 : AdaptiveBatchProtocol.Transcript P → Prop := fun τ =>
      ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ₀.exp_val (realInvolution wp.l_pos (cs i))| ≤ ε
    have hpt : ∀ (i : Fin M) (τ : AdaptiveBatchProtocol.Transcript P),
        (1 : ℝ) + (if succ0 τ then 1 else 0) ≤
          (if E (i, true) τ then (1 : ℝ) else 0) + (if E (i, false) τ then 1 else 0) := by
      intro i τ
      set x := AdaptiveBatchProtocol.transcriptOut τ i
      have hnot_both : ¬ (|x - 3 * ε| ≤ ε ∧ |x - -(3 * ε)| ≤ ε) := by
        rintro ⟨h1, h2⟩
        have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
        linarith only [h1'.1, h2'.2, hε0]
      by_cases hs : succ0 τ
      · have h0 : |x| ≤ ε := by
          have := hs i
          rwa [uniform_exp_val_realInvolution wp.l_pos (cs i), sub_zero] at this
        have hx := abs_le.mp h0
        have ht : E (i, true) τ := by
          dsimp only [E, signVal]; rw [ite_eq_left rfl, lt_abs]; right; linarith only [hx.2, hε0]
        have hf : E (i, false) τ := by
          dsimp only [E, signVal]; rw [ite_eq_right Bool.false_ne_true, lt_abs]; left; linarith only [hx.1, hε0]
        simp [hs, ht, hf]
      · simp only [hs, ↓reduceIte, add_zero]
        by_cases ht : E (i, true) τ
        · simp only [ht, ↓reduceIte]; split_ifs <;> norm_num
        · have hf : E (i, false) τ := by
            by_contra hnf; apply hnot_both
            exact ⟨not_lt.mp (by simpa [E, signVal] using ht), not_lt.mp (by simpa [E, signVal] using hnf)⟩
          simp [ht, hf]
    have havg_i : ∀ i : Fin M,
        1 - δ / 2 ≤
          (1 / 2 : ℝ) * probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) (E (i, true)) +
          (1 / 2 : ℝ) * probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) (E (i, false)) := by
      intro i
      have hexp := probExpect_mono (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) (hpt i)
      rw [probExpect_add, probExpect_const, probExpect_add, ← probEvent_eq_expect,
        ← probEvent_eq_expect, ← probEvent_eq_expect] at hexp
      have hs0 : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) succ0 := by
        convert hsucc0
      linarith only [hexp, hs0]
    dsimp only [pE]
    rw [probExpect_uniform_fin_bool hM_pos]
    have hsum_le : (M : ℝ) * (1 - δ / 2) ≤
        ∑ i : Fin M,
          ((1 / 2 : ℝ) * probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) (E (i, true)) +
           (1 / 2 : ℝ) * probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) (E (i, false))) := by
      calc (M : ℝ) * (1 - δ / 2) = ∑ _i : Fin M, (1 - δ / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => havg_i i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hM_posR.le)
    rw [← mul_assoc, inv_mul_cancel₀ hM_posR.ne', one_mul] at hmul
    linarith only [hmul]
  have hqE_le : qE ≤ δ := by
    have hper : ∀ ib : Fin M × Bool,
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib))) (E ib) ≤ δ := by
      intro ib
      have hs : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib)))
          (fun τ => ∀ j : Fin M,
            |AdaptiveBatchProtocol.transcriptOut τ j - (alt ib).exp_val (realInvolution wp.l_pos (cs j))| ≤ ε) := by
        convert hsuccAlt ib
      have hcompl : probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib))) (E ib) ≤
          1 - probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib)))
            (fun τ => ∀ j : Fin M,
              |AdaptiveBatchProtocol.transcriptOut τ j - (alt ib).exp_val (realInvolution wp.l_pos (cs j))| ≤ ε) := by
        rw [← probEvent_compl]
        refine probEvent_mono _ fun τ hE hall => ?_
        have hi := hall ib.1
        rw [involutionAltState_exp_val wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le] at hi
        exact not_le.mpr hE hi
      linarith only [hs, hcompl]
    exact (probExpect_mono μ hper).trans (probExpect_const μ δ).le
  have hpE_le1 : pE ≤ 1 := (probExpect_mono μ fun _ => probEvent_le_one _ _).trans (probExpect_const μ 1).le
  have hpE_pos : 0 < pE := by linarith only [hpE_ge, hδ1]
  have hqE_pos : 0 < qE := hjoint.1 hpE_pos
  have hkl_lower : (1 / 32 : ℝ) * Real.log (1 / δ) ≤
      probExpect μ (fun ib =>
        klDiv (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀))
              (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib)))) := by
    by_cases hδ16 : δ ≤ 1 / 16
    · have hbin := binaryKL_ge_mul_log_inv hpE_pos.le hpE_le1 hqE_pos (by linarith only [hqE_le, hδ1])
      have hlog_inv : Real.log (1 / δ) ≤ Real.log (1 / qE) :=
        Real.log_le_log (one_div_pos.mpr hδ0) (one_div_le_one_div_of_le hqE_pos hqE_le)
      have hlog16 : 4 * Real.log 2 ≤ Real.log (1 / δ) := by
        have h16 : (16 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ16]
        have hlog := Real.log_le_log (by norm_num) h16
        have h24 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith only [hlog, h24]
      have hpE_31 : (31 / 32 : ℝ) ≤ pE := by linarith only [hpE_ge, hδ16]
      have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith only [hδ1])
      have hmul : (31 / 32 : ℝ) * Real.log (1 / δ) ≤ pE * Real.log (1 / qE) :=
        mul_le_mul hpE_31 hlog_inv hlogδ_nn hpE_pos.le
      dsimp only at hjoint
      linarith only [hjoint.2.1, hbin, hmul, hlog16, hlogδ_nn]
    · push Not at hδ16
      have hdiff : (1 / 4 : ℝ) ≤ pE - qE := by linarith only [hpE_ge, hqE_le, hδ16, hδ1]
      have hsq : (1 / 8 : ℝ) ≤ 2 * (pE - qE) ^ 2 := by nlinarith only [hdiff]
      have hlog_lt : Real.log (1 / δ) < 4 := by
        have h16 : 1 / δ < 16 := by rw [div_lt_iff₀ hδ0]; linarith only [hδ16]
        have hlog := Real.log_lt_log (one_div_pos.mpr hδ0) h16
        have h24 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith only [hlog, h24, log_two_lt_one]
      dsimp only at hjoint
      linarith only [hjoint.2.2, hsq, hlog_lt]
  have hrate_le : 19 * η * Real.log R / (B : ℝ) ≤ 9120 * ε ^ 2 * η := by
    have hB_lo := wp.B_bounds.1
    have hdiv_pos : 0 < Real.log R / (480 * ε ^ 2) := by positivity
    calc 19 * η * Real.log R / (B : ℝ)
        ≤ 19 * η * Real.log R / (Real.log R / (480 * ε ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hdiv_pos hB_lo
      _ = 9120 * ε ^ 2 * η := by field_simp [hlogR_pos.ne', hε0.ne']; ring
  have hN_nn : 0 ≤ AdaptiveBatchProtocol.expectedCopies P ρ₀ :=
    probExpect_nonneg _ fun _ => Nat.cast_nonneg _
  have hcomb : (1 / 32 : ℝ) * Real.log (1 / δ) ≤
      9120 * ε ^ 2 * η * AdaptiveBatchProtocol.expectedCopies P ρ₀ := by
    have hstep := mul_le_mul_of_nonneg_right hrate_le hN_nn
    linarith only [hkl_lower, hkl_upper, hstep]
  have hη_inv : η⁻¹ = R ^ (2 / 5 : ℝ) := by
    dsimp only [η]
    rw [Real.rpow_def_of_pos hR_pos, Real.rpow_def_of_pos hR_pos, ← Real.exp_neg]
    congr 1; ring
  have hmul_inv := mul_le_mul_of_nonneg_left hcomb
    (by positivity : (0 : ℝ) ≤ (9120 * ε ^ 2 * η)⁻¹)
  have hrhs_eq : (9120 * ε ^ 2 * η)⁻¹ *
      (9120 * ε ^ 2 * η * AdaptiveBatchProtocol.expectedCopies P ρ₀) =
      AdaptiveBatchProtocol.expectedCopies P ρ₀ := by
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hlhs_eq : (9120 * ε ^ 2 * η)⁻¹ * ((1 / 32 : ℝ) * Real.log (1 / δ)) =
      (1 / 291840 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) := by
    rw [mul_inv, mul_inv, hη_inv, inv_pow]; ring
  rw [hrhs_eq, hlhs_eq] at hmul_inv
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith only [hδ1])
  have hfactor_nn : 0 ≤ ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) := by positivity
  linarith only [hmul_inv, hfactor_nn]

/-- Private finite-family helper for Proposition I.4 (real pure case): identical to
    `prop_weyl_real_pure_for_list`, requiring accuracy ONLY on the finite family
    `{realNullKet s} ∪ {realAltKet (cs i) (±3ε) s}`. -/
private lemma prop_weyl_real_pure_finite_for_list {M : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδM : 1 / (M : ℝ) ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hR : Real.exp 100 ≤ (M : ℝ) * ε ^ 2 / Real.log (M : ℝ))
    (wp : WeylParamBounds M ε)
    (cs : Fin M → Fin (4 * (2 * Nat.floor (Real.log ((M : ℝ) * ε ^ 2 / Real.log (M : ℝ)) / (360 * ε ^ 2)))) →
      GaloisField 2 (Nat.clog 2 (M ^ 6)))
    (hgood_pos :
      let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
      let T := R ^ (1 / 4 : ℝ)
      let η := R ^ (-(2 / 5 : ℝ))
      (M : ℝ)⁻¹ • (∑ i : Fin M, cappedSquare wp.l_pos (3 * ε) T (cs i)) ≤
        phaseMomentOp wp.l_pos (3 * ε) +
          (η / 8) • (1 + phaseMomentOp wp.l_pos (2 * (3 * ε) / (1 + (3 * ε) ^ 2))))
    (hgood_neg :
      let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
      let T := R ^ (1 / 4 : ℝ)
      let η := R ^ (-(2 / 5 : ℝ))
      (M : ℝ)⁻¹ • (∑ i : Fin M, cappedSquare wp.l_pos (-(3 * ε)) T (cs i)) ≤
        phaseMomentOp wp.l_pos (-(3 * ε)) +
          (η / 8) • (1 + phaseMomentOp wp.l_pos (2 * (-(3 * ε)) / (1 + (-(3 * ε)) ^ 2))))
    (ha_le : ∀ b : Bool, |if b then 3 * ε else -(3 * ε)| ≤ 1) :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let l := Nat.clog 2 (M ^ 6)
    let B := Nat.floor (Real.log R / (360 * ε ^ 2))
    ∀ (P : AdaptiveBatchProtocol (GaloisField 2 l) (Fin M → ℝ) B),
      (∀ s : GaloisField 2 l → Bool,
        let ψ := realNullKet wp.l_pos s
        1 - δ ≤ @probEvent _ _ (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (MState.pure ψ)))
          (fun τ => ∀ i : Fin M,
            |AdaptiveBatchProtocol.transcriptOut τ i - (MState.pure ψ).exp_val (realInvolution wp.l_pos (cs i))| ≤ ε)
          (Classical.decPred _)) →
      (∀ (ib : Fin M × Bool) (s : GaloisField 2 l → Bool),
        let ψ := realAltKet wp.l_pos (cs ib.1) (if ib.2 then 3 * ε else -(3 * ε)) (ha_le ib.2) s
        1 - δ ≤ @probEvent _ _ (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (MState.pure ψ)))
          (fun τ => ∀ i : Fin M,
            |AdaptiveBatchProtocol.transcriptOut τ i - (MState.pure ψ).exp_val (realInvolution wp.l_pos (cs i))| ≤ ε)
          (Classical.decPred _)) →
      (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) ≤
        probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
          (fun s => AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s))) := by
  classical
  intro R l B P hsuccNull hsuccAlt
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  have hM3 : 3 ≤ M := wp.M_ge_three
  have hM_pos : 0 < M := by omega
  have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have : Nonempty (Fin M × Bool) := ⟨(⟨0, hM_pos⟩, true)⟩
  have hB_pos : 0 < B := Nat.lt_of_lt_of_le (by norm_num) wp.B_ge_4
  have hδ0 : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr hM_posR) hδM
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR
  have hR_gt1 : 1 < R := by linarith only [hR, Real.add_one_le_exp (100 : ℝ)]
  have hlogR_ge : 100 ≤ Real.log R := wp.logR_bounds.1
  have hlogM_ge : 100 ≤ Real.log (M : ℝ) := wp.logM_ge_100
  have hlogδ_ge1 : 1 ≤ Real.log (1 / δ) := by
    have h3 : (3 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ3]
    have hlt : Real.exp 1 < 1 / δ := lt_of_lt_of_le exp_one_lt_three h3
    have hlog := Real.log_lt_log (Real.exp_pos 1) hlt
    rw [Real.log_exp] at hlog; exact hlog.le
  have hlogδ_le_logM : Real.log (1 / δ) ≤ Real.log (M : ℝ) := by
    have hle : 1 / δ ≤ (M : ℝ) := by
      rw [div_le_iff₀ hδ0]
      have := (div_le_iff₀ hM_posR).mp hδM
      linarith only [this]
    exact Real.log_le_log (one_div_pos.mpr hδ0) hle
  set T : ℝ := R ^ (1 / 4 : ℝ)
  set η : ℝ := R ^ (-(2 / 5 : ℝ))
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hR_pos _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hR_pos _
  set N₀ : ℝ := (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ)
  have hN₀_pos : 0 < N₀ := by positivity
  by_contra hN_lt
  push Not at hN_lt
  have hN₀_le_M : N₀ ≤ (M : ℝ) / 40000000 := by
    have hMR : ε⁻¹ ^ 2 * Real.log (M : ℝ) = (M : ℝ) / R := by
      dsimp only [R]; field_simp [hε0.ne', (show Real.log (M : ℝ) ≠ 0 by linarith only [hlogM_ge])]
    have hR_pow : R ^ (2 / 5 : ℝ) / R ≤ 1 := by
      rw [div_le_one hR_pos]
      calc R ^ (2 / 5 : ℝ) ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR_gt1.le (by norm_num)
        _ = R := Real.rpow_one R
    have h1 : N₀ ≤ (1 / 40000000 : ℝ) * (ε⁻¹ ^ 2 * Real.log (M : ℝ)) * R ^ (2 / 5 : ℝ) := by
      dsimp only [N₀]
      have hmul := mul_le_mul_of_nonneg_left hlogδ_le_logM
        (by positivity : (0 : ℝ) ≤ (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ))
      linarith only [hmul]
    rw [hMR] at h1
    have h2 : (1 / 40000000 : ℝ) * ((M : ℝ) / R) * R ^ (2 / 5 : ℝ) =
        ((M : ℝ) / 40000000) * (R ^ (2 / 5 : ℝ) / R) := by ring
    rw [h2] at h1
    nlinarith only [h1, hR_pow, hM_posR]
  set cap : ℕ := Nat.ceil (24 * N₀)
  have hcap_ge : 24 * N₀ ≤ (cap : ℝ) := Nat.le_ceil _
  have hcap_pos : 0 < cap := by
    have : (0 : ℝ) < (cap : ℝ) := by linarith only [hN₀_pos, hcap_ge]
    exact_mod_cast this
  have hcap_le : (cap : ℝ) ≤ 24 * N₀ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  let P_tr : AdaptiveBatchProtocol (GaloisField 2 l) (Option (Fin M → ℝ)) B := truncateProtocol P cap
  let Q : AdaptiveBatchProtocol (GaloisField 2 l) (Option (Fin M → ℝ)) (2 * B) := groupProtocol hB_pos P_tr
  set m_max : ℕ := 2 * cap + 2 * B
  have hQ_copies : ∀ τ : AdaptiveBatchProtocol.Transcript Q,
      AdaptiveBatchProtocol.transcriptCopies τ ≤ m_max :=
    groupProtocol_copies_le hB_pos P_tr (truncateProtocol_copies_le P cap)
  have hQ_fixed : AllStepsBatchSize (2 * B) Q := groupProtocol_allSteps hB_pos P_tr
  have hM_ge_10000 : (10000 : ℝ) ≤ (M : ℝ) := by
    have h1 : Real.exp 100 ≤ (M : ℝ) := by
      have hlog := Real.exp_le_exp.mpr hlogM_ge
      rwa [Real.exp_log hM_posR] at hlog
    have h2 : (10000 : ℝ) < Real.exp 10 := by
      have h27 : (27 / 10 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
        pow_lt_pow_left₀ two_point_seven_lt_exp_one (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h27
      have : (10000 : ℝ) < (27 / 10 : ℝ) ^ 10 := by norm_num
      linarith only [h27, this]
    have h3 : Real.exp 10 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    linarith only [h1, h2, h3]
  have hm_max_le : (m_max : ℝ) ≤ (M : ℝ) / 100 := by
    have hk_le : ((2 * B : ℕ) : ℝ) ≤ (M : ℝ) / 180 := wp.k_le_M
    have hcast : (m_max : ℝ) = 2 * (cap : ℝ) + ((2 * B : ℕ) : ℝ) := by
      dsimp only [m_max]; push_cast; ring
    rw [hcast]
    linarith only [hcap_le, hN₀_le_M, hk_le, hM_ge_10000]
  have htransfer_err : ∀ h : ℝ, 0 ≤ h → h ≤ 2 / ((2 ^ l : ℕ) : ℝ) →
      (1 / 2 : ℝ) * (m_max : ℝ) ^ 2 * h + (Real.exp ((m_max : ℝ) ^ 2 * h / 2) - 1) ≤ 1 / 1000 ∧
      (1 / 2 : ℝ) * (m_max : ℝ) ^ 2 * h + (Real.exp ((m_max : ℝ) ^ 2 * h / 2) - 1) ≤ δ / 1000 := by
    intro h hh0 hh_le
    have hd_ge : (M : ℝ) ^ 6 ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast wp.d_ge_M6
    have hm2_le : (m_max : ℝ) ^ 2 ≤ ((M : ℝ) / 100) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg m_max) hm_max_le 2
    have hprod : (m_max : ℝ) ^ 2 * h ≤ 1 / (5000 * (M : ℝ) ^ 4) := by
      calc (m_max : ℝ) ^ 2 * h ≤ ((M : ℝ) / 100) ^ 2 * (2 / ((2 ^ l : ℕ) : ℝ)) :=
            mul_le_mul hm2_le hh_le hh0 (by positivity)
        _ ≤ ((M : ℝ) / 100) ^ 2 * (2 / (M : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hd_ge) (by positivity)
        _ = 1 / (5000 * (M : ℝ) ^ 4) := by field_simp [hM_posR.ne']; ring
    have hM4_ge : (1 : ℝ) ≤ (M : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hM_ge_10000])
    have hM3_ge : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hM_ge_10000])
    have hu1 : (m_max : ℝ) ^ 2 * h / 2 ≤ 1 := by
      have : 1 / (5000 * (M : ℝ) ^ 4) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hM4_ge]
      linarith only [hprod, this]
    have hexp := exp_sub_one_le_two_mul (u := (m_max : ℝ) ^ 2 * h / 2) (by positivity) hu1
    have htot : (1 / 2 : ℝ) * (m_max : ℝ) ^ 2 * h + (Real.exp ((m_max : ℝ) ^ 2 * h / 2) - 1) ≤
        3 / (10000 * (M : ℝ) ^ 4) := by
      have h1 : (1 / 2 : ℝ) * (m_max : ℝ) ^ 2 * h + 2 * ((m_max : ℝ) ^ 2 * h / 2) =
          (3 / 2 : ℝ) * ((m_max : ℝ) ^ 2 * h) := by ring
      have h2 : (3 / 2 : ℝ) * (1 / (5000 * (M : ℝ) ^ 4)) = 3 / (10000 * (M : ℝ) ^ 4) := by ring
      linarith only [hprod, hexp, h1, h2]
    have hle_M : 3 / (10000 * (M : ℝ) ^ 4) ≤ (1 / (M : ℝ)) / 1000 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hM_le_M4 : (M : ℝ) ≤ (M : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hM3_ge hM_posR.le
        linarith only [this, show (M : ℝ) * (M : ℝ) ^ 3 = (M : ℝ) ^ 4 by ring]
      linarith only [hM_le_M4, hM_posR]
    have hle_1000 : 3 / (10000 * (M : ℝ) ^ 4) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hM4_ge]
    exact ⟨htot.trans hle_1000, htot.trans (hle_M.trans (div_le_div_of_nonneg_right hδM (by norm_num)))⟩
  have ha_pos_lt : |3 * ε| < 1 := by rw [abs_of_pos (by linarith only [hε0])]; linarith only [hε1]
  have ha_neg_lt : |-(3 * ε)| < 1 := by rwa [abs_neg]
  let ρ₀ := MState.uniform (d := GaloisField 2 l)
  let signVal : Bool → ℝ := fun b => if b then 3 * ε else -(3 * ε)
  have hsign_lt : ∀ b : Bool, |signVal b| < 1 := fun b => by cases b <;> simpa [signVal] using ha_pos_lt
  have hsign_ne0 : ∀ b : Bool, signVal b ≠ 0 := fun b => by cases b <;> simp [signVal] <;> linarith only [hε0]
  let alt : Fin M × Bool → MState (GaloisField 2 l) := fun ib =>
    involutionAltState wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le
  let μ : ProbDistribution (Fin M × Bool) := ProbDistribution.uniform
  have hsym_step : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → GaloisField 2 l)),
      probExpect μ (fun ib =>
        klDiv (Λ.measure (symState (2 * B) ρ₀)) (Λ.measure (symState (2 * B) (alt ib)))) ≤
      (16 * η * Real.log R / (B : ℝ)) * ((2 * B : ℕ) : ℝ) := by
    intro m Λ
    have hB_posR : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos
    have hrhs_eq : (16 * η * Real.log R / (B : ℝ)) * ((2 * B : ℕ) : ℝ) = 32 * η * Real.log R := by
      push_cast; field_simp [hB_posR.ne']; ring
    rw [hrhs_eq, probExpect_uniform_fin_bool hM_pos]
    have hpos := sym_batch_kl_le wp.l_pos hM_pos hR ha_pos_lt hT_pos cs hgood_pos
      wp.contraction_le wp.k2_div_d_le.1 wp.gentle_restore_le wp.pow4_tail_le wp.inv_moment_le Λ
    have hneg_pow4 : (T ^ 3)⁻¹ * (1 + 6 * (-(3 * ε)) ^ 2 + (-(3 * ε)) ^ 4) ^ (2 * B) ≤ η := by
      have hsq : (-(3 * ε)) ^ 2 = (3 * ε) ^ 2 := neg_sq _
      have h4 : (-(3 * ε)) ^ 4 = (3 * ε) ^ 4 := by ring
      rw [hsq, h4]; exact wp.pow4_tail_le
    have hneg_inv : ((1 - (-(3 * ε)) ^ 2) ^ (2 * B))⁻¹ ≤ R := by
      rw [neg_sq]; exact wp.inv_moment_le
    have hneg := sym_batch_kl_le wp.l_pos hM_pos hR ha_neg_lt hT_pos cs hgood_neg
      wp.contraction_le wp.k2_div_d_le.1 wp.gentle_restore_le hneg_pow4 hneg_inv Λ
    dsimp only [ρ₀, alt, signVal, η]
    simp only [↓reduceIte, Bool.false_eq_true]
    linarith only [hpos, hneg]
  have hac_sym : ∀ (ib : Fin M × Bool) (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → GaloisField 2 l)),
      AbsCont (Λ.measure (symState (2 * B) ρ₀)) (Λ.measure (symState (2 * B) (alt ib))) :=
    fun ib m Λ => involutionAltState_absCont_sym wp.l_pos (cs ib.1) (hsign_lt ib.2) Λ
  obtain ⟨hac_Q, hkl_Q_upper⟩ := adaptive_kl_chain_rule_avg_fixed (k₀ := 2 * B) le_rfl μ Q hQ_fixed
    (symSupply ρ₀) (fun ib => symSupply (alt ib)) (16 * η * Real.log R / (B : ℝ)) hac_sym hsym_step
  have hexp_Q_le : AdaptiveBatchProtocol.expectedCopiesSupply Q (symSupply ρ₀) ≤ (m_max : ℝ) :=
    (probExpect_mono _ fun τ => by exact_mod_cast hQ_copies τ).trans (probExpect_const _ _).le
  let E_out : (Fin M × Bool) → Option (Fin M → ℝ) → Prop := fun ib o =>
    ∃ est : Fin M → ℝ, o = some est ∧ ε < |est ib.1 - signVal ib.2|
  let E_tr : (Fin M × Bool) → AdaptiveBatchProtocol.Transcript Q → Prop := fun ib τ =>
    E_out ib (AdaptiveBatchProtocol.transcriptOut τ)
  have hjoint := avg_klDiv_ge_binaryKL_and_pinsker μ
    (AdaptiveBatchProtocol.transcriptLaw Q (symSupply ρ₀))
    (fun ib => AdaptiveBatchProtocol.transcriptLaw Q (symSupply (alt ib)))
    hac_Q E_tr
  set p_sym : ℝ := probExpect μ (fun ib =>
    probEvent (AdaptiveBatchProtocol.transcriptLaw Q (symSupply ρ₀)) (E_tr ib))
  set q_sym : ℝ := probExpect μ (fun ib =>
    probEvent (AdaptiveBatchProtocol.transcriptLaw Q (symSupply (alt ib))) (E_tr ib))
  have hp_sym_ge : 1 - δ - 1 / 24 - 1 / 500 ≤ p_sym := by
    obtain ⟨W₀, hW₀_comm, hW₀_ket⟩ := exists_realNull_intertwiner wp.l_pos
    have hper_ib : ∀ ib : Fin M × Bool,
        1 - δ - 1 / 24 - 1 / 500 ≤
          probEvent (AdaptiveBatchProtocol.transcriptLaw Q (symSupply ρ₀)) (E_tr ib) := by
      intro ib
      have htr := realBasis_sym_transfer ρ₀ W₀ (Equiv.refl _) hW₀_comm (realNullKet wp.l_pos)
        (fun s => by simpa using hW₀_ket s) Q hQ_copies (E_tr ib)
      have herr0 : (1 / 2 : ℝ) * (m_max : ℝ) ^ 2 * ‖ρ₀.m‖ +
          (Real.exp ((m_max : ℝ) ^ 2 * ‖ρ₀.m‖ / 2) - 1) ≤ 1 / 1000 :=
        (htransfer_err ‖ρ₀.m‖ (norm_nonneg _)
          ((uniform_opNorm_galois_le wp.l_pos).trans (by
            rw [div_eq_mul_inv]; linarith only [show (0 : ℝ) ≤ ((2 ^ l : ℕ) : ℝ)⁻¹ by positivity]))).1
      have hdiff_null := (abs_le.mp (htr.trans herr0)).2
      have hgrp_eq : ∀ s : GaloisField 2 l → Bool,
          probEvent (AdaptiveBatchProtocol.transcriptLaw Q
              (AdaptiveBatchProtocol.iidSupply (MState.pure (realNullKet wp.l_pos s)))) (E_tr ib) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw P
              (AdaptiveBatchProtocol.iidSupply (MState.pure (realNullKet wp.l_pos s))))
            (fun τ => AdaptiveBatchProtocol.transcriptCopies τ ≤ cap ∧
              ε < |AdaptiveBatchProtocol.transcriptOut τ ib.1 - signVal ib.2|) := fun s => by
        rw [groupProtocol_event_out hB_pos P_tr _ (E_out ib)]
        exact truncateProtocol_some_event_eq (AdaptiveBatchProtocol.iidSupply (MState.pure (realNullKet wp.l_pos s)))
          (fun est => ε < |est ib.1 - signVal ib.2|) P cap
      have hper_s : ∀ s : GaloisField 2 l → Bool,
          1 - (if ε / 2 < |(MState.pure (realNullKet wp.l_pos s)).exp_val (realInvolution wp.l_pos (cs ib.1))|
                then (1 : ℝ) else 0) -
              δ - AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s)) / (cap : ℝ) ≤
            probEvent (AdaptiveBatchProtocol.transcriptLaw Q
              (AdaptiveBatchProtocol.iidSupply (MState.pure (realNullKet wp.l_pos s)))) (E_tr ib) := by
        intro s
        rw [hgrp_eq s]
        by_cases hbad : ε / 2 < |(MState.pure (realNullKet wp.l_pos s)).exp_val (realInvolution wp.l_pos (cs ib.1))|
        · rw [ite_eq_left hbad]
          have hnn1 : 0 ≤ AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s)) / (cap : ℝ) :=
            div_nonneg (probExpect_nonneg _ fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg cap)
          have hnn2 := probEvent_nonneg (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (realNullKet wp.l_pos s))))
            (fun τ => AdaptiveBatchProtocol.transcriptCopies τ ≤ cap ∧
              ε < |AdaptiveBatchProtocol.transcriptOut τ ib.1 - signVal ib.2|)
          linarith only [hδ0, hnn1, hnn2]
        · rw [ite_eq_right hbad, sub_zero]
          have hgood_s : |(MState.pure (realNullKet wp.l_pos s)).exp_val (realInvolution wp.l_pos (cs ib.1))| ≤ ε / 2 :=
            not_lt.mp hbad
          let pS := AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (realNullKet wp.l_pos s)))
          have hcompl : 1 - probEvent pS (fun τ => AdaptiveBatchProtocol.transcriptCopies τ ≤ cap ∧
                ε < |AdaptiveBatchProtocol.transcriptOut τ ib.1 - signVal ib.2|) ≤
              probEvent pS (fun τ => ¬ AdaptiveBatchProtocol.transcriptCopies τ ≤ cap) +
              probEvent pS (fun τ => ¬ (∀ j : Fin M,
                |AdaptiveBatchProtocol.transcriptOut τ j -
                  (MState.pure (realNullKet wp.l_pos s)).exp_val (realInvolution wp.l_pos (cs j))| ≤ ε)) := by
            rw [← probEvent_compl]
            refine (probEvent_mono pS fun τ hnot => ?_).trans (probEvent_union_le pS _ _)
            by_cases hcp : AdaptiveBatchProtocol.transcriptCopies τ ≤ cap
            · right; intro hall
              apply hnot; refine ⟨hcp, ?_⟩
              have hi := abs_le.mp (hall ib.1)
              have h0 := abs_le.mp hgood_s
              cases hsign : ib.2
              · dsimp only [signVal]; rw [ite_eq_right Bool.false_ne_true, lt_abs]
                left; linarith only [hi.1, h0.1, hε0]
              · dsimp only [signVal]; rw [ite_eq_left rfl, lt_abs]
                right; linarith only [hi.2, h0.2, hε0]
            · left; exact hcp
          have hmark := protocol_copies_markov P (MState.pure (realNullKet wp.l_pos s)) hcap_pos
          have hs_ok : 1 - δ ≤ probEvent pS (fun τ => ∀ j : Fin M,
              |AdaptiveBatchProtocol.transcriptOut τ j -
                (MState.pure (realNullKet wp.l_pos s)).exp_val (realInvolution wp.l_pos (cs j))| ≤ ε) := by
            convert hsuccNull s
          have hs_fail : probEvent pS (fun τ => ¬ (∀ j : Fin M,
              |AdaptiveBatchProtocol.transcriptOut τ j -
                (MState.pure (realNullKet wp.l_pos s)).exp_val (realInvolution wp.l_pos (cs j))| ≤ ε)) ≤ δ := by
            rw [probEvent_compl]; linarith only [hs_ok]
          linarith only [hcompl, hmark, hs_fail]
      have havg_s := probExpect_mono (ProbDistribution.uniform (α := GaloisField 2 l → Bool)) hper_s
      rw [probExpect_sub, probExpect_sub, probExpect_sub, probExpect_const, probExpect_const,
        ← probEvent_eq_expect] at havg_s
      have hdiv_exp : probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
          (fun s => AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s)) / (cap : ℝ)) =
          probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
            (fun s => AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s))) / (cap : ℝ) := by
        simp_rw [div_eq_inv_mul, probExpect_smul]
      rw [hdiv_exp] at havg_s
      have hmark_avg : probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
          (fun s => AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s))) / (cap : ℝ) ≤
          1 / 24 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hcap_pos)]
        linarith only [hN_lt, hcap_ge]
      have hcheb_ib := realNullKet_exp_val_tail wp.l_pos (cs ib.1) (show 0 < ε / 2 by linarith only [hε0])
      have hcheb_le : 2 / (((2 ^ l : ℕ) : ℝ) * (ε / 2) ^ 2) ≤ 1 / 1000 := by
        have hd_ge : (M : ℝ) ^ 6 ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast wp.d_ge_M6
        have hMε2 : 100 ≤ (M : ℝ) * ε ^ 2 := by
          have h1 : (100 : ℝ) ≤ R := by linarith only [hR, Real.add_one_le_exp (100 : ℝ)]
          have h2 : R * Real.log (M : ℝ) = (M : ℝ) * ε ^ 2 := by
            dsimp only [R]; field_simp [(show Real.log (M : ℝ) ≠ 0 by linarith only [hlogM_ge])]
          nlinarith only [h1, h2, hlogM_ge]
        have hden : (8000 : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) * (ε / 2) ^ 2 := by
          have hM5 : (1000 : ℝ) ≤ (M : ℝ) ^ 5 := by
            have h1 : (10 : ℝ) ≤ (M : ℝ) := by linarith only [hM_ge_10000]
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h1 5
            linarith only [this, show (10 : ℝ) ^ 5 = 100000 by norm_num]
          have hprod : (M : ℝ) ^ 5 * ((M : ℝ) * ε ^ 2) = (M : ℝ) ^ 6 * ε ^ 2 := by ring
          have h1 : (100000 : ℝ) ≤ (M : ℝ) ^ 6 * ε ^ 2 := by nlinarith only [hM5, hMε2, hprod]
          have h2 : (M : ℝ) ^ 6 * ε ^ 2 ≤ ((2 ^ l : ℕ) : ℝ) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right hd_ge (sq_nonneg ε)
          nlinarith only [h1, h2]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hden]
      linarith only [hdiff_null, havg_s, hmark_avg, hcheb_ib, hcheb_le]
    exact (probExpect_const μ _).symm.le.trans (probExpect_mono μ hper_ib)
  have hq_sym_le : q_sym ≤ (1001 / 1000 : ℝ) * δ := by
    have hper_ib : ∀ ib : Fin M × Bool,
        probEvent (AdaptiveBatchProtocol.transcriptLaw Q (symSupply (alt ib))) (E_tr ib) ≤
          (1001 / 1000 : ℝ) * δ := by
      intro ib
      obtain ⟨Wi, σi, hWi_comm, hWi_ket⟩ := exists_realAlt_intertwiner wp.l_pos (cs ib.1)
        (hsign_lt ib.2).le (hsign_ne0 ib.2)
      have htr := realBasis_sym_transfer (alt ib) Wi σi hWi_comm
        (realAltKet wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le) hWi_ket Q hQ_copies (E_tr ib)
      have hnorm_alt : ‖(alt ib).m‖ ≤ 2 / ((2 ^ l : ℕ) : ℝ) :=
        (involutionAltState_opNorm_le wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le).trans
          (div_le_div_of_nonneg_right (by linarith only [hsign_lt ib.2]) (by positivity))
      have herr_alt := (htransfer_err ‖(alt ib).m‖ (norm_nonneg _) hnorm_alt).2
      have hdiff_alt := (abs_le.mp (htr.trans herr_alt)).1
      have hper_s : ∀ s : GaloisField 2 l → Bool,
          probEvent (AdaptiveBatchProtocol.transcriptLaw Q
            (AdaptiveBatchProtocol.iidSupply (MState.pure (realAltKet wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le s))))
            (E_tr ib) ≤ δ := by
        intro s
        rw [groupProtocol_event_out hB_pos P_tr _ (E_out ib),
          truncateProtocol_some_event_eq _ (fun est => ε < |est ib.1 - signVal ib.2|) P cap]
        let ψs := realAltKet wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le s
        have hs_ok : 1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (MState.pure ψs)))
            (fun τ => ∀ j : Fin M,
              |AdaptiveBatchProtocol.transcriptOut τ j - (MState.pure ψs).exp_val (realInvolution wp.l_pos (cs j))| ≤ ε) := by
          convert hsuccAlt ib s
        have hcompl : probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (MState.pure ψs)))
            (fun τ => AdaptiveBatchProtocol.transcriptCopies τ ≤ cap ∧
              ε < |AdaptiveBatchProtocol.transcriptOut τ ib.1 - signVal ib.2|) ≤
            1 - probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (MState.pure ψs)))
              (fun τ => ∀ j : Fin M,
                |AdaptiveBatchProtocol.transcriptOut τ j - (MState.pure ψs).exp_val (realInvolution wp.l_pos (cs j))| ≤ ε) := by
          rw [← probEvent_compl]
          refine probEvent_mono _ fun τ ⟨_, hE⟩ hall => ?_
          have hi := hall ib.1
          rw [realAltKet_exp_val wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le s] at hi
          exact not_le.mpr hE hi
        linarith only [hs_ok, hcompl]
      have havg_s := (probExpect_mono (ProbDistribution.uniform (α := GaloisField 2 l → Bool)) hper_s).trans
        (probExpect_const _ δ).le
      linarith only [hdiff_alt, havg_s]
    exact (probExpect_mono μ hper_ib).trans (probExpect_const μ _).le
  have hp_le1 : p_sym ≤ 1 := (probExpect_mono μ fun _ => probEvent_le_one _ _).trans (probExpect_const μ 1).le
  have hp_pos : 0 < p_sym := by linarith only [hp_sym_ge, hδ3]
  have hq_pos : 0 < q_sym := hjoint.1 hp_pos
  have hkl_lower : (1 / 40 : ℝ) * Real.log (1 / δ) ≤
      probExpect μ (fun ib =>
        klDiv (AdaptiveBatchProtocol.transcriptLaw Q (symSupply ρ₀))
              (AdaptiveBatchProtocol.transcriptLaw Q (symSupply (alt ib)))) := by
    by_cases hδ32 : δ ≤ 1 / 32
    · have hbin := binaryKL_ge_mul_log_inv hp_pos.le hp_le1 hq_pos (by linarith only [hq_sym_le, hδ3])
      have hp9 : (9 / 10 : ℝ) ≤ p_sym := by linarith only [hp_sym_ge, hδ32]
      have hlog_q : Real.log (1 / δ) - 1 / 1000 ≤ Real.log (1 / q_sym) := by
        have h1 : Real.log (1 / ((1001 / 1000 : ℝ) * δ)) ≤ Real.log (1 / q_sym) :=
          Real.log_le_log (one_div_pos.mpr (by positivity)) (one_div_le_one_div_of_le hq_pos hq_sym_le)
        have h2 : Real.log (1 / ((1001 / 1000 : ℝ) * δ)) =
            Real.log (1 / δ) - Real.log (1001 / 1000 : ℝ) := by
          rw [show 1 / ((1001 / 1000 : ℝ) * δ) = (1 / δ) / (1001 / 1000 : ℝ) by ring,
            Real.log_div (one_div_pos.mpr hδ0).ne' (by norm_num)]
        have h3 : Real.log (1001 / 1000 : ℝ) ≤ 1 / 1000 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1001 / 1000 by norm_num)
          linarith only [this]
        linarith only [h1, h2, h3]
      have hlog32 : 5 * Real.log 2 ≤ Real.log (1 / δ) := by
        have h32 : (32 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ32]
        have hlog := Real.log_le_log (by norm_num) h32
        have h25 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith only [hlog, h25]
      have hmul : (9 / 10 : ℝ) * (Real.log (1 / δ) - 1 / 1000) ≤ p_sym * Real.log (1 / q_sym) :=
        mul_le_mul hp9 hlog_q (by linarith only [hlogδ_ge1]) hp_pos.le
      dsimp only at hjoint
      linarith only [hjoint.2.1, hbin, hmul, hlog32, hlogδ_ge1]
    · push Not at hδ32
      have hdiff : (1 / 4 : ℝ) ≤ p_sym - q_sym := by linarith only [hp_sym_ge, hq_sym_le, hδ3]
      have hsq : (1 / 8 : ℝ) ≤ 2 * (p_sym - q_sym) ^ 2 := by nlinarith only [hdiff]
      have hlog_lt : Real.log (1 / δ) < 5 := by
        have h32 : 1 / δ < 32 := by rw [div_lt_iff₀ hδ0]; linarith only [hδ32]
        have hlog := Real.log_lt_log (one_div_pos.mpr hδ0) h32
        have h25 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith only [hlog, h25, log_two_lt_one]
      dsimp only at hjoint
      linarith only [hjoint.2.2, hsq, hlog_lt]
  have hB_posR : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos
  have hrate_le : 16 * η * Real.log R / (B : ℝ) ≤ 7680 * ε ^ 2 * η := by
    have hB_lo := wp.B_bounds.1
    have hdiv_pos : 0 < Real.log R / (480 * ε ^ 2) := by positivity
    calc 16 * η * Real.log R / (B : ℝ)
        ≤ 16 * η * Real.log R / (Real.log R / (480 * ε ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hdiv_pos hB_lo
      _ = 7680 * ε ^ 2 * η := by field_simp [(show Real.log R ≠ 0 by linarith only [hlogR_ge]), hε0.ne']; ring
  have hterm1 : (16 * η * Real.log R / (B : ℝ)) * (48 * N₀) ≤ (1 / 100 : ℝ) * Real.log (1 / δ) := by
    have h1 : (7680 * ε ^ 2 * η) * (48 * N₀) = (368640 / 40000000 : ℝ) * Real.log (1 / δ) := by
      dsimp only [N₀, η]
      have hηR : R ^ (-(2 / 5 : ℝ)) * R ^ (2 / 5 : ℝ) = 1 := by
        rw [Real.rpow_def_of_pos hR_pos, Real.rpow_def_of_pos hR_pos, ← Real.exp_add]
        have : Real.log R * -(2 / 5 : ℝ) + Real.log R * (2 / 5 : ℝ) = 0 := by ring
        rw [this, Real.exp_zero]
      have hεc : ε ^ 2 * ε⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hε0.ne', one_pow]
      calc 7680 * ε ^ 2 * R ^ (-(2 / 5 : ℝ)) * (48 * ((1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ)))
          = (368640 / 40000000 : ℝ) * (ε ^ 2 * ε⁻¹ ^ 2) * (R ^ (-(2 / 5 : ℝ)) * R ^ (2 / 5 : ℝ)) * Real.log (1 / δ) := by ring
        _ = (368640 / 40000000 : ℝ) * Real.log (1 / δ) := by rw [hεc, hηR]; ring
    have hmul := mul_le_mul_of_nonneg_right hrate_le (by positivity : (0 : ℝ) ≤ 48 * N₀)
    linarith only [hmul, h1, hlogδ_ge1]
  have hterm2 : (16 * η * Real.log R / (B : ℝ)) * (2 + 2 * (B : ℝ)) ≤ (1 / 100 : ℝ) * Real.log (1 / δ) := by
    have hB4 : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast wp.B_ge_4
    have hfrac : (2 + 2 * (B : ℝ)) / (B : ℝ) ≤ 3 := by rw [div_le_iff₀ hB_posR]; linarith only [hB4]
    have hηlog : η * Real.log R ≤ 1 / 10000 := by
      have h171 := mul_171_lt_exp_of_ge_10 (u := (2 / 5 : ℝ) * Real.log R) (by linarith only [hlogR_ge])
      have h25 : (10000 : ℝ) * Real.log R ≤ Real.exp ((2 / 5 : ℝ) * Real.log R) := by
        have he40 : (10000 : ℝ) * 100 ≤ Real.exp 40 := by
          have h10 : (20000 : ℝ) < Real.exp 10 := by
            have h27 : (27 / 10 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
              pow_lt_pow_left₀ two_point_seven_lt_exp_one (by norm_num) (by norm_num)
            rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h27
            have : (20000 : ℝ) < (27 / 10 : ℝ) ^ 10 := by norm_num
            linarith only [h27, this]
          have h4 : (20000 : ℝ) ^ 4 < (Real.exp 10) ^ 4 := pow_lt_pow_left₀ h10 (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul] at h4
          have hnum : (10000 : ℝ) * 100 < (20000 : ℝ) ^ 4 := by norm_num
          have h40 : ((4 : ℕ) : ℝ) * 10 = 40 := by norm_num
          rw [h40] at h4
          linarith only [h4, hnum]
        have htail : Real.log R / 100 ≤ Real.exp ((2 / 5 : ℝ) * Real.log R - 40) := by
          have := Real.add_one_le_exp ((2 / 5 : ℝ) * Real.log R - 40)
          linarith only [this, hlogR_ge]
        have hmul := mul_le_mul he40 htail (by positivity) (Real.exp_pos 40).le
        rw [← Real.exp_add, show (40 : ℝ) + ((2 / 5 : ℝ) * Real.log R - 40) = (2 / 5 : ℝ) * Real.log R by ring] at hmul
        linarith only [hmul]
      have hη_eq : η = (Real.exp ((2 / 5 : ℝ) * Real.log R))⁻¹ := by
        dsimp only [η]; rw [Real.rpow_def_of_pos hR_pos, ← Real.exp_neg]; congr 1; ring
      rw [hη_eq, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith only [h25, h171]
    have hrew : (16 * η * Real.log R / (B : ℝ)) * (2 + 2 * (B : ℝ)) =
        (16 * (η * Real.log R)) * ((2 + 2 * (B : ℝ)) / (B : ℝ)) := by ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : (0 : ℝ) ≤ 16 * (η * Real.log R))
    linarith only [hmul, hηlog, hlogδ_ge1]
  have hm_split : (m_max : ℝ) ≤ 48 * N₀ + (2 + 2 * (B : ℝ)) := by
    have hcast : (m_max : ℝ) = 2 * (cap : ℝ) + 2 * (B : ℝ) := by dsimp only [m_max]; push_cast; ring
    linarith only [hcast, hcap_le]
  have hkl_tot : (16 * η * Real.log R / (B : ℝ)) *
      AdaptiveBatchProtocol.expectedCopiesSupply Q (symSupply ρ₀) ≤
      (1 / 50 : ℝ) * Real.log (1 / δ) := by
    have h1 := mul_le_mul_of_nonneg_left (hexp_Q_le.trans hm_split)
      (by positivity : (0 : ℝ) ≤ 16 * η * Real.log R / (B : ℝ))
    linarith only [h1, hterm1, hterm2]
  linarith only [hkl_lower, hkl_Q_upper, hkl_tot, hlogδ_ge1]

/-- **6. Proposition I.4 (`prop:weyl`, `app_batch.tex:70–82` — Measurable Adaptive Protocols):**
    Both the mixed-input (`1 / 900000`) AND real-pure (`1 / 120000000`) lower bounds for the
    explicit `M` real symmetric traceless involutions with `RealGate` circuits hold for EVERY
    `MeasurableAdaptiveProtocol (GaloisField 2 l) (Fin M → ℝ) B`! -/
theorem prop_weyl_measurable {M : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hR : Real.exp 100 ≤ (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)) :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let l := Nat.clog 2 (M ^ 6)
    let B := Nat.floor (Real.log R / (360 * ε ^ 2))
    let k := 2 * B
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    ∃ (hl : 0 < l) (cs : Fin M → Fin (4 * k) → GaloisField 2 l),
      (l : ℝ) ≤ 10 * Real.log (M : ℝ) ∧ M ^ 6 ≤ 2 ^ l ∧
      (∀ i : Fin M,
        (realInvolution hl (cs i)).mat = (realInvolution hl (cs i)).matᵀ ∧
        (realInvolution hl (cs i)).mat * (realInvolution hl (cs i)).mat = 1 ∧
        (realInvolution hl (cs i)).trace = 0 ∧
        (∀ x y, ((realInvolution hl (cs i)).mat x y).im = 0) ∧
        ((realInvolutionCircuit hl (cs i)).length : ℝ) ≤ 40 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 ∧
        (∀ x s', evalRealCircuit (realInvolutionCircuit hl (cs i)) s' (embedClean hl x) =
          if (∀ q : Fin (hornerQubits l k), l ≤ q.val → s' q = false) then
            (realInvolution hl (cs i)).mat ((galoisToBits hl).symm (fun r => s' (hqData l k r))) x
          else 0)) ∧
      (∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
        ∀ (P : MeasurableAdaptiveProtocol (GaloisField 2 l) (Fin M → ℝ) B),
          (∀ ρ : MState (GaloisField 2 l), P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ)) →
          (∀ ρ : MState (GaloisField 2 l), P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ)) →
          (∀ ρ : MState (GaloisField 2 l),
            1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
              {v | ∀ i : Fin M, |v i - ρ.exp_val (realInvolution hl (cs i))| ≤ ε}) →
          (1 / 900000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) ≤
            P.expectedCopies (MState.uniform (d := GaloisField 2 l))) ∧
      (∀ (δ : ℝ), 1 / (M : ℝ) ≤ δ → δ ≤ 1 / 3 →
        ∀ (P : MeasurableAdaptiveProtocol (GaloisField 2 l) (Fin M → ℝ) B),
          (∀ ψ : Ket (GaloisField 2 l), IsRealKet ψ → P.terminatesAS (AdaptiveBatchProtocol.iidSupply (MState.pure ψ))) →
          (∀ ψ : Ket (GaloisField 2 l), IsRealKet ψ → P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (MState.pure ψ))) →
          (∀ ψ : Ket (GaloisField 2 l), IsRealKet ψ →
            1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure ψ))
              {v | ∀ i : Fin M, |v i - (MState.pure ψ).exp_val (realInvolution hl (cs i))| ≤ ε}) →
          (1 / 120000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) ≤
            probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
              (fun s => P.expectedCopies (MState.pure (realNullKet hl s))) ∧
          ∃ ψ : Ket (GaloisField 2 l), IsRealKet ψ ∧
            (1 / 120000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) ≤
              P.expectedCopies (MState.pure ψ)) := by
  classical
  intro R l B k
  have wp := weylParams_bounds hε0 hε1 hR
  have hM_pos : 0 < M := by have := wp.M_ge_three; omega
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR
  have ha_le : |3 * ε| ≤ 1 := by rw [abs_of_pos (by linarith only [hε0])]; linarith only [hε1]
  have ha_b : ∀ b : Bool, |if b then 3 * ε else -(3 * ε)| ≤ 1 := fun b => by
    cases b
    · rw [ite_eq_right Bool.false_ne_true, abs_neg, abs_of_pos (by linarith only [hε0])]; linarith only [hε1]
    · rw [ite_eq_left rfl, abs_of_pos (by linarith only [hε0])]; linarith only [hε1]
  obtain ⟨cs, hgood⟩ := exists_good_involution_list wp.l_pos hM_pos ha_le
    (Real.rpow_pos_of_pos hR_pos (1 / 4 : ℝ)) (Real.rpow_pos_of_pos hR_pos (-(2 / 5 : ℝ)))
    wp.bernstein_lt_one
  have hgood_pos := hgood true
  dsimp only at hgood_pos; simp only [↓reduceIte] at hgood_pos
  have hgood_neg := hgood false
  dsimp only at hgood_neg; simp only [Bool.false_eq_true, ↓reduceIte] at hgood_neg
  refine ⟨wp.l_pos, cs, wp.l_le_10logM, wp.d_ge_M6, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(realInvolution_transpose wp.l_pos (cs i)).symm, realInvolution_sq_one wp.l_pos (cs i),
      realInvolution_trace_zero wp.l_pos (cs i), realInvolution_real wp.l_pos (cs i), ?_,
      fun x s' => realInvolutionCircuit_correct wp.l_pos (cs i) x s'⟩
    have hlen : ((realInvolutionCircuit wp.l_pos (cs i)).length : ℝ) ≤
        ((64 * k * l ^ 2 + 16 * k * l + 5 * l + 2 : ℕ) : ℝ) := by
      exact_mod_cast realInvolutionCircuit_length_le wp.l_pos (cs i)
    exact hlen.trans wp.gate_bound
  · -- Mixed-input measurable LB:
    intro δ hδ0 hδ1 P hterm hfin hsucc
    let ρFam : Option (Fin M × Bool) → MState (GaloisField 2 l)
      | none => MState.uniform (d := GaloisField 2 l)
      | some ib => involutionAltState wp.l_pos (cs ib.1) (if ib.2 then 3 * ε else -(3 * ε)) (ha_b ib.2)
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨Q, hQ_acc, hQ_cop⟩ := lift_finite_vector_lb P ρFam
      (fun a i => (ρFam a).exp_val (realInvolution wp.l_pos (cs i)))
      hδ0 hδ1 (fun a => hterm (ρFam a)) (fun a => hfin (ρFam a)) (fun a => hsucc (ρFam a)) hη
    have hlb := prop_weyl_mixed_finite_for_list hε0 hε1 hδ0 hδ1 hR wp cs hgood_pos hgood_neg ha_b Q
      (hQ_acc none) (fun ib => hQ_acc (some ib))
    have hcop0 := hQ_cop none
    linarith only [hlb, hcop0]
  · -- Real-pure measurable LB:
    intro δ hδM hδ3 P hterm hfin hsucc
    have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hδ0 : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr hM_posR) hδM
    let ketFam : (Unit ⊕ (Fin M × Bool)) × (GaloisField 2 l → Bool) → Ket (GaloisField 2 l)
      | (Sum.inl (), s) => realNullKet wp.l_pos s
      | (Sum.inr ib, s) => realAltKet wp.l_pos (cs ib.1) (if ib.2 then 3 * ε else -(3 * ε)) (ha_b ib.2) s
    have hket_real : ∀ a, IsRealKet (ketFam a) := by
      rintro ⟨⟨⟩ | ib, s⟩
      · exact realNullKet_isReal wp.l_pos s
      · exact realAltKet_isReal wp.l_pos (cs ib.1) _ (ha_b ib.2) s
    have havg : (1 / 120000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) ≤
        probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
          (fun s => P.expectedCopies (MState.pure (realNullKet wp.l_pos s))) := by
      apply le_of_forall_pos_le_add
      intro η hη
      obtain ⟨Q, hQ_acc, hQ_cop⟩ := lift_finite_vector_lb P (fun a => MState.pure (ketFam a))
        (fun a i => (MState.pure (ketFam a)).exp_val (realInvolution wp.l_pos (cs i)))
        hδ0 (by linarith only [hδ3])
        (fun a => hterm (ketFam a) (hket_real a))
        (fun a => hfin (ketFam a) (hket_real a))
        (fun a => hsucc (ketFam a) (hket_real a)) hη
      have hlb := prop_weyl_real_pure_finite_for_list hε0 hε1 hδM hδ3 hR wp cs hgood_pos hgood_neg ha_b Q
        (fun s => hQ_acc (Sum.inl (), s)) (fun ib s => hQ_acc (Sum.inr ib, s))
      have hcop_avg : probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
            (fun s => Q.expectedCopies (MState.pure (realNullKet wp.l_pos s))) ≤
          3 * (probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
            (fun s => P.expectedCopies (MState.pure (realNullKet wp.l_pos s))) + η) := by
        calc probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
              (fun s => Q.expectedCopies (MState.pure (realNullKet wp.l_pos s)))
            ≤ probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
                (fun s => 3 * (P.expectedCopies (MState.pure (realNullKet wp.l_pos s)) + η)) :=
              probExpect_mono _ fun s => hQ_cop (Sum.inl (), s)
          _ = 3 * probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
                (fun s => P.expectedCopies (MState.pure (realNullKet wp.l_pos s)) + η) :=
              probExpect_smul _ _ _
          _ = 3 * (probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
                (fun s => P.expectedCopies (MState.pure (realNullKet wp.l_pos s))) + η) := by
              rw [probExpect_add, probExpect_const]
      linarith only [hlb, hcop_avg]
    refine ⟨havg, ?_⟩
    by_contra hnone
    push Not at hnone
    have hlt_all : ∀ s : GaloisField 2 l → Bool,
        P.expectedCopies (MState.pure (realNullKet wp.l_pos s)) <
          (1 / 120000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) :=
      fun s => hnone (realNullKet wp.l_pos s) (realNullKet_isReal wp.l_pos s)
    have hstrict : probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
        (fun s => P.expectedCopies (MState.pure (realNullKet wp.l_pos s))) <
        probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
          (fun _ => (1 / 120000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ)) := by
      unfold probExpect
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => ?_
      have hu_pos : 0 < (ProbDistribution.uniform (α := GaloisField 2 l → Bool) s : ℝ) := by
        rw [ProbDistribution.uniform_def]; positivity
      exact mul_lt_mul_of_pos_left (hlt_all s) hu_pos
    rw [probExpect_const] at hstrict
    linarith only [havg, hstrict]

private lemma log_pow_le_rpow_tenth_local {x : ℝ} (hx : 1 ≤ x) (q : ℕ) :
    (Real.log x) ^ q ≤ (Nat.factorial q : ℝ) * ((10 * (q + 1) : ℕ) : ℝ) ^ q * x ^ (1 / 10 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  let a : ℝ := (10 * (q + 1) : ℕ)
  have ha_pos : 0 < a := by positivity
  let t : ℝ := Real.log x / a
  have ht_nn : 0 ≤ t := div_nonneg hlog_nn ha_pos.le
  have hpow_exp : t ^ q / (Nat.factorial q : ℝ) ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht_nn (q + 1)
    have hmem : q ∈ Finset.range (q + 1) := Finset.mem_range.mpr (Nat.lt_succ_self q)
    exact (Finset.single_le_sum (f := fun i => t ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) hmem).trans hsum
  have hexp_le : Real.exp t ≤ x ^ (1 / 10 : ℝ) := by
    rw [Real.rpow_def_of_pos hx_pos]
    apply Real.exp_le_exp.mpr
    dsimp only [t, a]
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hlog_nn
    rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
    have h10 : (10 : ℝ) ≤ ((10 * (q + 1) : ℕ) : ℝ) := by exact_mod_cast show 10 ≤ 10 * (q + 1) by omega
    linarith only [h10]
  have hfac_pos : (0 : ℝ) < (Nat.factorial q : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have h1 : t ^ q ≤ (Nat.factorial q : ℝ) * x ^ (1 / 10 : ℝ) := by
    have hle := hpow_exp.trans hexp_le
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hle
  have hlog_eq : Real.log x = a * t := by dsimp only [t]; field_simp [ha_pos.ne']
  rw [hlog_eq, mul_pow]
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg ha_pos.le q)
  linarith only [h2, show (Nat.factorial q : ℝ) * a ^ q * x ^ (1 / 10 : ℝ) =
    a ^ q * ((Nat.factorial q : ℝ) * x ^ (1 / 10 : ℝ)) by ring]

/-- **7. Corollary J.1 (`cor:interior`, `app_interior.tex:22–96` — Measurable Adaptive Protocols):**
    For any polylogarithmic copy bound `C * (ln p)^q` (`C > 0`, `q : ℕ`) and minimum length `p_min`,
    there exist `m ≥ 2`, `targetMode`, repetition-free `repCircuit`, full-pool exact-once `fullCircuit`,
    and batch size `B ≥ (1/50) ln p_full` such that NO `MeasurableAdaptiveProtocol` of batch size `B`
    can estimate all interior derivatives of `fullCircuit` (or `repCircuit`) to error `1/10` with
    probability `≥ 2/3` on unknown real half-filled pure trial outputs using `≤ C * (ln p)^q` copies! -/
theorem cor_interior_measurable {C : ℝ} (hC : 0 < C) (q p_min : ℕ) :
    ∃ (m : ℕ) (_hm : 2 ≤ m) (targetMode : Fin (2 * m))
      (repCircuit fullCircuit : List (OccVirExcitation m × ℝ)) (B : ℕ),
      let H_obj : HermitianMat (QubitVec (2 * m)) ℂ :=
        (1 / 2 : ℝ) • pauliHerm (WUP.ADAPTGradients.singleQubitPauli targetMode .Z)
      p_min ≤ repCircuit.length ∧
      repCircuit.length ≤ fullCircuit.length ∧
      (repCircuit.map Prod.fst).Nodup ∧
      (fullCircuit.map Prod.fst).Nodup ∧
      (∀ g : OccVirExcitation m, g ∈ fullCircuit.map Prod.fst) ∧
      fullCircuit.length = Fintype.card (OccVirExcitation m) ∧
      (1 / 50 : ℝ) * Real.log (fullCircuit.length : ℝ) ≤ (B : ℝ) ∧
      (∀ (P : MeasurableAdaptiveProtocol (QubitVec (2 * m)) (Fin fullCircuit.length → ℝ) B),
        (∀ ψ_out : Ket (QubitVec (2 * m)), IsRealKet ψ_out → IsHalfFilledKet ψ_out →
          P.terminatesAS (AdaptiveBatchProtocol.iidSupply (MState.pure ψ_out))) →
        (∀ ψ_out : Ket (QubitVec (2 * m)), IsRealKet ψ_out → IsHalfFilledKet ψ_out →
          P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (MState.pure ψ_out))) →
        (∀ ψ_out : Ket (QubitVec (2 * m)), IsRealKet ψ_out → IsHalfFilledKet ψ_out →
          (2 / 3 : ℝ) ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure ψ_out))
            {v | ∀ idx : Fin fullCircuit.length,
              |v idx - interiorDeriv fullCircuit H_obj (MState.pure ψ_out) idx| ≤ 1 / 10}) →
        ∃ ψ_out : Ket (QubitVec (2 * m)), IsRealKet ψ_out ∧ IsHalfFilledKet ψ_out ∧
          C * (Real.log (fullCircuit.length : ℝ)) ^ q < P.expectedCopies (MState.pure ψ_out)) ∧
      (∀ (P : MeasurableAdaptiveProtocol (QubitVec (2 * m)) (Fin repCircuit.length → ℝ) B),
        (∀ ψ_out : Ket (QubitVec (2 * m)), IsRealKet ψ_out → IsHalfFilledKet ψ_out →
          P.terminatesAS (AdaptiveBatchProtocol.iidSupply (MState.pure ψ_out))) →
        (∀ ψ_out : Ket (QubitVec (2 * m)), IsRealKet ψ_out → IsHalfFilledKet ψ_out →
          P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (MState.pure ψ_out))) →
        (∀ ψ_out : Ket (QubitVec (2 * m)), IsRealKet ψ_out → IsHalfFilledKet ψ_out →
          (2 / 3 : ℝ) ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure ψ_out))
            {v | ∀ idx : Fin repCircuit.length,
              |v idx - interiorDeriv repCircuit H_obj (MState.pure ψ_out) idx| ≤ 1 / 10}) →
        ∃ ψ_out : Ket (QubitVec (2 * m)), IsRealKet ψ_out ∧ IsHalfFilledKet ψ_out ∧
          C * (Real.log (repCircuit.length : ℝ)) ^ q < P.expectedCopies (MState.pure ψ_out)) := by
  let K_poly : ℝ := C * 5 ^ q * (Nat.factorial q : ℝ) * ((10 * (q + 1) : ℕ) : ℝ) ^ q
  have hK_pos : 0 < K_poly := by positivity
  let M_thresh : ℝ := max (Real.exp 220) (max (p_min : ℝ) ((300000000 * K_poly) ^ 10 + 1))
  let M : ℕ := max 3 (Nat.ceil M_thresh)
  have hM_ge3 : 3 ≤ M := le_max_left _ _
  have hM_ge_pmin : p_min ≤ M := by
    have h1 : (p_min : ℝ) ≤ M_thresh := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : M_thresh ≤ (M : ℝ) := (Nat.le_ceil M_thresh).trans (by exact_mod_cast le_max_right 3 _)
    exact_mod_cast h1.trans h2
  have hM_ge_exp220 : Real.exp 220 ≤ (M : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil M_thresh).trans (by exact_mod_cast le_max_right 3 _))
  have hM_ge_K : (300000000 * K_poly) ^ 10 < (M : ℝ) := by
    have h1 : (300000000 * K_poly) ^ 10 + 1 ≤ M_thresh :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : M_thresh ≤ (M : ℝ) := (Nat.le_ceil M_thresh).trans (by exact_mod_cast le_max_right 3 _)
    linarith only [h1, h2]
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by
    have h : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge3
    linarith only [h]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_gt1]
  have hlogM_ge220 : (220 : ℝ) ≤ Real.log (M : ℝ) := by
    rw [← Real.log_exp 220]; exact Real.log_le_log (Real.exp_pos 220) hM_ge_exp220
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM_ge220]
  have hlogM_le_rpow : Real.log (M : ℝ) ≤ 10 * (M : ℝ) ^ (1 / 10 : ℝ) := by
    have hexp : Real.log (M : ℝ) / 10 + 1 ≤ Real.exp (Real.log (M : ℝ) / 10) := Real.add_one_le_exp _
    have hrpow : Real.exp (Real.log (M : ℝ) / 10) = (M : ℝ) ^ (1 / 10 : ℝ) := by
      rw [Real.rpow_def_of_pos hM_pos]; ring_nf
    rw [hrpow] at hexp; linarith only [hexp]
  let ε : ℝ := 1 / 10
  have hε0 : (0 : ℝ) < ε := by norm_num [ε]
  have hε1 : ε ≤ 1 / 4 := by norm_num [ε]
  let R : ℝ := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
  have hR_ge_Mhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ R := by
    have h1000 : (1000 : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by
      have hexp88 : Real.exp 88 ≤ (M : ℝ) ^ (2 / 5 : ℝ) := by
        rw [Real.rpow_def_of_pos hM_pos]; apply Real.exp_le_exp.mpr; linarith only [hlogM_ge220]
      have h88 : (1000 : ℝ) ≤ Real.exp 88 := by
        have h2 : Real.exp 88 = (Real.exp 22) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        have h22 : (23 : ℝ) ≤ Real.exp 22 := by linarith only [Real.add_one_le_exp (22 : ℝ)]
        rw [h2]; have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 23) h22 4; nlinarith only [hpow]
      exact h88.trans hexp88
    have hdenom : 100 * Real.log (M : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : 100 * Real.log (M : ℝ) ≤ 1000 * (M : ℝ) ^ (1 / 10 : ℝ) := by linarith only [hlogM_le_rpow]
      have h2 := mul_le_mul_of_nonneg_right h1000 (Real.rpow_nonneg hM_pos.le (1 / 10 : ℝ))
      have h3 : (M : ℝ) ^ (2 / 5 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      linarith only [h1, h2, h3]
    have hM_split : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    dsimp only [R, ε]; rw [le_div_iff₀ hlogM_pos]
    have hmul := mul_le_mul_of_nonneg_left hdenom (Real.rpow_nonneg hM_pos.le (1 / 2 : ℝ))
    rw [hM_split] at hmul; linarith only [hmul]
  have hR_ge : Real.exp 100 ≤ R := by
    have h1 : Real.exp 100 ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hM_pos]; apply Real.exp_le_exp.mpr; linarith only [hlogM_ge220]
    exact h1.trans hR_ge_Mhalf
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR_ge
  obtain ⟨hl, cs, hl_le, hd_ge, hcs_props, _, hweyl_pure⟩ := prop_weyl_measurable hε0 hε1 hR_ge
  let l := Nat.clog 2 (M ^ 6)
  let B := Nat.floor (Real.log R / (360 * ε ^ 2))
  let k := 2 * B
  let prog := primCircuitOfList (k := k) hl cs
  let m₀ := logicalPairs l k
  let m_tot := m₀ + 4 * prog.length
  let st₀ := WireState.init m₀ m_tot (by dsimp [m_tot]; omega)
  let elimRes := elimRepsAux st₀ prog (by dsimp [m_tot, st₀, WireState.init]; omega)
  let repCircuit := elimRes.1
  let st_final := elimRes.2
  let fullCircuit := padFullPool repCircuit
  have helim := elimRepsAux_props prog st₀ (by dsimp [m_tot, m₀, l, st₀, WireState.init]; omega)
  have hrep_nodup : (repCircuit.map Prod.fst).Nodup := helim.2.2.2.1
  have hfull_nodup : (fullCircuit.map Prod.fst).Nodup := padFullPool_nodup repCircuit hrep_nodup
  have hfull_comp : ∀ g : OccVirExcitation m_tot, g ∈ fullCircuit.map Prod.fst := padFullPool_complete repCircuit
  have hfull_len : fullCircuit.length = Fintype.card (OccVirExcitation m_tot) := padFullPool_length repCircuit hrep_nodup
  have hrep_ge_M : M ≤ repCircuit.length := (primCircuitOfList_length_ge hl cs).trans helim.2.1
  have hrep_ge_pmin : p_min ≤ repCircuit.length := hM_ge_pmin.trans hrep_ge_M
  have hrep_le_full : repCircuit.length ≤ fullCircuit.length := by dsimp only [fullCircuit, padFullPool]; simp
  have hm_ge2 : 2 ≤ m_tot := by dsimp [m_tot, m₀, logicalPairs]; omega
  have hB_le_logM : (B : ℝ) ≤ Real.log (M : ℝ) := by
    have hR_le_M : R ≤ (M : ℝ) := by dsimp only [R, ε]; rw [div_le_iff₀ hlogM_pos]; nlinarith only [hM_pos, hlogM_ge220]
    have hlogR_le := Real.log_le_log hR_pos hR_le_M
    have hfl : (B : ℝ) ≤ Real.log R / (360 * ε ^ 2) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (le_trans (by linarith only [Real.add_one_le_exp (100 : ℝ)]) hR_ge)) (by positivity))
    have hden : 360 * ε ^ 2 = (36 / 10 : ℝ) := by norm_num [ε]
    rw [hden] at hfl; linarith only [hfl, hlogR_le, hlogM_pos]
  have hm_tot_le : (m_tot : ℝ) ≤ (M : ℝ) ^ (5 / 4 : ℝ) - 1 := by
    let B_gate := Nat.floor (40 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3)
    have hgate_le : ∀ j : Fin M, (realInvolutionCircuit hl (cs j)).length ≤ B_gate := fun j =>
      Nat.le_floor (hcs_props j).2.2.2.2.1
    have hprog_le : (prog.length : ℝ) ≤ (M : ℝ) * (188 * (B_gate : ℝ) + 1) + 1 := by
      exact_mod_cast primCircuitOfList_length_le hl cs hgate_le
    have hBgate_le : (B_gate : ℝ) ≤ 4000 * (Real.log (M : ℝ)) ^ 3 := by
      have h1 : (B_gate : ℝ) ≤ 40 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 := Nat.floor_le (by positivity)
      have h2 : 40 * ε⁻¹ ^ 2 = (4000 : ℝ) := by norm_num [ε]
      linarith only [h1, h2]
    have hm0_le : (m₀ : ℝ) ≤ 100 * (Real.log (M : ℝ)) ^ 2 := by
      have hq_nat : m₀ ≤ (4 * k + 4) * l + 4 := by
        dsimp only [m₀, logicalPairs, hornerQubits]; have hsub : 2 * l - 1 ≤ 2 * l := Nat.sub_le _ _; linarith only [hsub]
      have hq : (m₀ : ℝ) ≤ (4 * (k : ℝ) + 4) * (l : ℝ) + 4 := by exact_mod_cast hq_nat
      have hk_le : (k : ℝ) ≤ 2 * Real.log (M : ℝ) := by
        have hk_eq : (k : ℝ) = 2 * (B : ℝ) := by dsimp only [k]; push_cast; ring
        linarith only [hk_eq, hB_le_logM]
      nlinarith only [hq, hk_le, hl_le, Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) k, hlogM_ge220]
    have hmtot_cast : (m_tot : ℝ) = (m₀ : ℝ) + 4 * (prog.length : ℝ) := by dsimp only [m_tot]; push_cast; ring
    have hmtot_poly : (m_tot : ℝ) ≤ 4000000 * (M : ℝ) * (Real.log (M : ℝ)) ^ 3 := by
      have hlog2_ge : (1 : ℝ) ≤ (Real.log (M : ℝ)) ^ 2 := by nlinarith only [hlogM_ge220]
      have hlog3_ge : (Real.log (M : ℝ)) ^ 2 ≤ (Real.log (M : ℝ)) ^ 3 := by nlinarith only [hlog2_ge, hlogM_ge220]
      have hlog1 : (1 : ℝ) ≤ (Real.log (M : ℝ)) ^ 3 := le_trans hlog2_ge hlog3_ge
      have h1 : (prog.length : ℝ) ≤ 800000 * (M : ℝ) * (Real.log (M : ℝ)) ^ 3 := by
        nlinarith only [hprog_le, hBgate_le, hM_gt1.le, hlog1]
      have h2 : (m₀ : ℝ) ≤ 100 * (M : ℝ) * (Real.log (M : ℝ)) ^ 3 := by
        nlinarith only [hm0_le, hM_gt1.le, hlog3_ge, hlog2_ge]
      nlinarith only [hmtot_cast, h1, h2]
    have hlog3_le : 4000000 * (Real.log (M : ℝ)) ^ 3 + 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
      have h30 : Real.log (M : ℝ) ≤ 30 * (M : ℝ) ^ (1 / 30 : ℝ) := by
        have hexp := Real.add_one_le_exp (Real.log (M : ℝ) / 30)
        have hrpow : Real.exp (Real.log (M : ℝ) / 30) = (M : ℝ) ^ (1 / 30 : ℝ) := by
          rw [Real.rpow_def_of_pos hM_pos]; ring_nf
        rw [hrpow] at hexp; linarith only [hexp]
      have hcub : (Real.log (M : ℝ)) ^ 3 ≤ 27000 * (M : ℝ) ^ (1 / 10 : ℝ) := by
        have hp := pow_le_pow_left₀ hlogM_pos.le h30 3
        have hr : (30 * (M : ℝ) ^ (1 / 30 : ℝ)) ^ 3 = 27000 * (M : ℝ) ^ (1 / 10 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 30 : ℝ)) 3, ← Real.rpow_mul hM_pos.le]; norm_num
        linarith only [hp, hr]
      have hM10_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hM_gt1.le (by norm_num)
      have hlhs : 4000000 * (Real.log (M : ℝ)) ^ 3 + 1 ≤ 108000000001 * (M : ℝ) ^ (1 / 10 : ℝ) := by
        linarith only [hcub, hM10_ge1]
      have hM320 : (108000000001 : ℝ) ≤ (M : ℝ) ^ (3 / 20 : ℝ) := by
        have hexp33 : Real.exp 33 ≤ (M : ℝ) ^ (3 / 20 : ℝ) := by
          rw [Real.rpow_def_of_pos hM_pos]; apply Real.exp_le_exp.mpr; linarith only [hlogM_ge220]
        have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
        have he3 : (20 : ℝ) ≤ Real.exp 3 := by
          have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) he1 3
          have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h3] at hpow; norm_num at hpow ⊢; linarith only [hpow]
        have h33 : (108000000001 : ℝ) ≤ Real.exp 33 := by
          have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) he3 11
          have h11 : (Real.exp 3) ^ 11 = Real.exp 33 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h11] at hpow; norm_num at hpow ⊢; linarith only [hpow]
        exact h33.trans hexp33
      have hmul := mul_le_mul_of_nonneg_right hM320 (Real.rpow_nonneg hM_pos.le (1 / 10 : ℝ))
      have hadd : (M : ℝ) ^ (3 / 20 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) = (M : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      linarith only [hlhs, hmul, hadd]
    have hsplit : (M : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) = (M : ℝ) ^ (5 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (M : ℝ)]
      rw [← Real.rpow_add hM_pos]; norm_num
    nlinarith only [hmtot_poly, hlog3_le, hsplit, hM_gt1]
  have hfull_le_M5 : (fullCircuit.length : ℝ) ≤ (M : ℝ) ^ (5 : ℕ) := by
    have hcard : (fullCircuit.length : ℝ) ≤ (m_tot : ℝ) ^ 2 + (m_tot : ℝ) ^ 4 := by
      rw [hfull_len]; exact_mod_cast card_occVirExcitation_le m_tot
    have hm1 : (1 : ℝ) ≤ (m_tot : ℝ) := by exact_mod_cast (show 1 ≤ m_tot by omega)
    have h2 : (m_tot : ℝ) ^ 2 + (m_tot : ℝ) ^ 4 ≤ ((m_tot : ℝ) + 1) ^ 4 := by
      have hsq : (0 : ℝ) ≤ (m_tot : ℝ) ^ 3 := by positivity
      nlinarith only [hm1, hsq, show ((m_tot : ℝ) + 1) ^ 4 - ((m_tot : ℝ) ^ 2 + (m_tot : ℝ) ^ 4) =
        4 * (m_tot : ℝ) ^ 3 + 5 * (m_tot : ℝ) ^ 2 + 4 * (m_tot : ℝ) + 1 by ring]
    have h3 := pow_le_pow_left₀ (by linarith only [hm1]) (by linarith only [hm_tot_le] : (m_tot : ℝ) + 1 ≤ (M : ℝ) ^ (5 / 4 : ℝ)) 4
    have h4 : ((M : ℝ) ^ (5 / 4 : ℝ)) ^ 4 = (M : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((M : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul hM_pos.le, ← Real.rpow_natCast (M : ℝ) 5]; norm_num
    linarith only [hcard, h2, h3, h4]
  have hlog_full_le : Real.log (fullCircuit.length : ℝ) ≤ 5 * Real.log (M : ℝ) := by
    have hpos : (0 : ℝ) < (fullCircuit.length : ℝ) := by exact_mod_cast (show 1 ≤ fullCircuit.length by omega)
    calc Real.log (fullCircuit.length : ℝ) ≤ Real.log ((M : ℝ) ^ (5 : ℕ)) := Real.log_le_log hpos hfull_le_M5
      _ = 5 * Real.log (M : ℝ) := by rw [Real.log_pow]; norm_num
  have hB_ge : (1 / 50 : ℝ) * Real.log (fullCircuit.length : ℝ) ≤ (B : ℝ) := by
    have hlogR_ge : (1 / 2 : ℝ) * Real.log (M : ℝ) ≤ Real.log R := by
      calc (1 / 2 : ℝ) * Real.log (M : ℝ) = Real.log ((M : ℝ) ^ (1 / 2 : ℝ)) := by rw [Real.log_rpow hM_pos]
        _ ≤ Real.log R := Real.log_le_log (Real.rpow_pos_of_pos hM_pos _) hR_ge_Mhalf
    have hfl : Real.log R / (360 * ε ^ 2) - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
    have hden : 360 * ε ^ 2 = (36 / 10 : ℝ) := by norm_num [ε]
    rw [hden] at hfl; linarith only [hfl, hlogR_ge, hlog_full_le, hlogM_ge220]
  have hlb_beats : C * (Real.log (fullCircuit.length : ℝ)) ^ q <
      (1 / 120000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / (1 / 3 : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (fullCircuit.length : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ fullCircuit.length by omega))
    have hpow_le := pow_le_pow_left₀ hlog_nn hlog_full_le q
    have hlogq : C * (Real.log (fullCircuit.length : ℝ)) ^ q ≤ K_poly * (M : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 := log_pow_le_rpow_tenth_local hM_gt1.le q
      have h2 : C * (5 * Real.log (M : ℝ)) ^ q = C * 5 ^ q * (Real.log (M : ℝ)) ^ q := by rw [mul_pow]; ring
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C * 5 ^ q by positivity)
      have h4 := mul_le_mul_of_nonneg_left hpow_le hC.le
      dsimp only [K_poly]
      linarith only [h4, h2, h3, show C * 5 ^ q *
        ((Nat.factorial q : ℝ) * ((10 * (q + 1) : ℕ) : ℝ) ^ q * (M : ℝ) ^ (1 / 10 : ℝ)) =
        C * 5 ^ q * (Nat.factorial q : ℝ) * ((10 * (q + 1) : ℕ) : ℝ) ^ q * (M : ℝ) ^ (1 / 10 : ℝ) by ring]
    have hR25 : (M : ℝ) ^ (1 / 5 : ℝ) ≤ R ^ (2 / 5 : ℝ) := by
      calc (M : ℝ) ^ (1 / 5 : ℝ) = ((M : ℝ) ^ (1 / 2 : ℝ)) ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_mul hM_pos.le]; norm_num
        _ ≤ R ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) hR_ge_Mhalf (by norm_num)
    have hlog3_ge1 : (1 : ℝ) ≤ Real.log (1 / (1 / 3 : ℝ)) := by
      have h3 : Real.exp 1 ≤ (1 / (1 / 3 : ℝ)) := by have := Real.exp_one_lt_d9; linarith only [this]
      conv_lhs => rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h3
    have hcoeff : (1 / 120000000 : ℝ) * ε⁻¹ ^ 2 = (1 / 1200000 : ℝ) := by norm_num [ε]
    have hK_lt : 300000000 * K_poly < (M : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hM_ge_K (by norm_num : (0 : ℝ) < 1 / 10)
      have h2 : ((300000000 * K_poly) ^ 10) ^ (1 / 10 : ℝ) = 300000000 * K_poly := by
        rw [← Real.rpow_natCast (300000000 * K_poly) 10, ← Real.rpow_mul (by positivity)]; norm_num
      linarith only [h1, h2]
    have hM_split : (M : ℝ) ^ (1 / 10 : ℝ) * (M : ℝ) ^ (1 / 10 : ℝ) = (M : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    have hmul := mul_lt_mul_of_pos_right hK_lt (Real.rpow_pos_of_pos hM_pos (1 / 10 : ℝ))
    rw [hM_split] at hmul
    have hrhs_ge : (1 / 1200000 : ℝ) * (M : ℝ) ^ (1 / 5 : ℝ) ≤
        (1 / 120000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / (1 / 3 : ℝ)) := by
      rw [hcoeff]
      have h1 := mul_le_mul_of_nonneg_left hR25 (by norm_num : (0 : ℝ) ≤ 1 / 1200000)
      have h2 := mul_le_mul_of_nonneg_left hlog3_ge1 (by positivity : (0 : ℝ) ≤ (1 / 1200000 : ℝ) * R ^ (2 / 5 : ℝ))
      linarith only [h1, h2]
    have hKM_pos : 0 < K_poly * (M : ℝ) ^ (1 / 10 : ℝ) := by positivity
    linarith only [hlogq, hmul, hrhs_ge, hKM_pos]
  let targetMode := occMode m_tot (st_final.loc (lpCtrl l k))
  let H_obj : HermitianMat (QubitVec (2 * m_tot)) ℂ :=
    (1 / 2 : ℝ) • pauliHerm (WUP.ADAPTGradients.singleQubitPauli targetMode .Z)
  let V_trial : Matrix (QubitVec (2 * m_tot)) (GaloisField 2 l) ℂ :=
    dualRailWireIso st_final * logicalTrialEmb hl k
  have hV_trial : V_trialᴴ * V_trial = 1 := by
    dsimp only [V_trial]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (dualRailWireIso st_final)ᴴ,
      dualRailWireIso_isometry, Matrix.one_mul, logicalTrialEmb_isometry]
  have hV_trial_real : ∀ (y : QubitVec (2 * m_tot)) (x : GaloisField 2 l), (V_trial y x).im = 0 := by
    intro y x; dsimp only [V_trial]; rw [Matrix.mul_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Complex.mul_im, logicalTrialEmb_real hl k z x, mul_zero, zero_add, dualRailWireIso_apply]
    split_ifs <;> simp
  have hlift_real : ∀ ψ : Ket (GaloisField 2 l), IsRealKet ψ →
      IsRealKet (isometryLiftKet V_trial hV_trial ψ) := by
    intro ψ hψ y; change (∑ x : GaloisField 2 l, V_trial y x * ψ.vec x).im = 0
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Complex.mul_im, hV_trial_real y x, hψ x]; ring
  have hlift_half : ∀ ψ : Ket (GaloisField 2 l), IsHalfFilledKet (isometryLiftKet V_trial hV_trial ψ) := by
    intro ψ y hne
    have hex : ∃ z : QubitVec m₀, y = dualRailCode m_tot (embedWire st_final z) := by
      by_contra hnone; push Not at hnone; apply hne
      change (V_trial *ᵥ ψ.vec) y = 0; dsimp only [V_trial]; rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Matrix.mul_apply]
      have h0 : ∑ z : QubitVec m₀, dualRailWireIso st_final y z * logicalTrialEmb hl k z x = 0 :=
        Finset.sum_eq_zero fun z _ => by rw [dualRailWireIso_apply, ite_eq_right (hnone z), zero_mul]
      rw [h0, zero_mul]
    rcases hex with ⟨z, rfl⟩
    exact dualRailCode_half_filling m_tot (embedWire st_final z)
  have hconj_eq : ∀ ψ : Ket (GaloisField 2 l),
      (MState.pure (isometryLiftKet V_trial hV_trial ψ)).M = (MState.pure ψ).M.conj V_trial := by
    intro ψ
    rw [← isometryLiftMState_pure V_trial hV_trial ψ]
    apply HermitianMat.ext; rfl
  have hex_idx : ∀ j : Fin M, ∃ idx : Fin repCircuit.length,
      ∀ ψ : Ket (GaloisField 2 l),
        interiorDeriv repCircuit H_obj (MState.pure (isometryLiftKet V_trial hV_trial ψ)) idx =
          (MState.pure ψ).exp_val (realInvolution hl (cs j)) := by
    intro j
    have hroom_prog : m₀ + 4 * (st₀.step + prog.length) ≤ m_tot := by
      dsimp only [m_tot, m₀, l, st₀, WireState.init]; omega
    obtain ⟨idx', hidx'⟩ := elimRepsAux_single_interiorDeriv st₀ prog hroom_prog
      (lpCtrl l k) (lpCtrl l k) 0 (primVarIdx hl cs j) (primCircuitOfList_getElem_varIdx hl cs j)
    refine ⟨idx', fun ψ => ?_⟩
    let ϕ_out : Ket (QubitVec m₀) := isometryLiftKet (logicalTrialEmb hl k) (logicalTrialEmb_isometry hl k) ψ
    have h1 := hidx' ϕ_out
    have h2 := logical_block_deriv_eq hl cs ψ j
    dsimp only at h1 h2
    refine (congrArg (fun ρ => interiorDeriv repCircuit H_obj ρ idx') ?_).trans
      (h1.trans ((congrArg (fun ρ =>
        gradDir (-(1 / 2 : ℝ) • pauliHerm (WUP.ADAPTGradients.singleQubitPauli (lpCtrl l k) .Z)) ρ
          (2 • unitaryConjHerm (evalPrimListLogical (prog.drop ((primVarIdx hl cs j).val + 1)))
            (pauliHerm (WUP.ADAPTGradients.singleQubitPauli (lpCtrl l k) .Y)))) ?_).trans h2))
    · rw [← isometryLiftMState_pure V_trial hV_trial ψ,
        ← isometryLiftMState_pure (logicalTrialEmb hl k) (logicalTrialEmb_isometry hl k) ψ]
      ext1; ext1
      change V_trial * (MState.pure ψ).m * V_trialᴴ =
        dualRailWireIso st_final *
            (logicalTrialEmb hl k * (MState.pure ψ).m * (logicalTrialEmb hl k)ᴴ) *
          (dualRailWireIso st_final)ᴴ
      dsimp only [V_trial]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    · rw [← isometryLiftMState_pure (logicalTrialEmb hl k) (logicalTrialEmb_isometry hl k) ψ]
      ext1; ext1; rfl
  have hδM : 1 / (M : ℝ) ≤ (1 / 3 : ℝ) := by
    have h3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge3
    rw [one_div_le_one_div hM_pos (by norm_num)]; exact h3
  refine ⟨m_tot, hm_ge2, targetMode, repCircuit, fullCircuit, B, hrep_ge_pmin, hrep_le_full,
    hrep_nodup, hfull_nodup, hfull_comp, hfull_len, hB_ge, ?_, ?_⟩
  · -- Full-pool measurable lower bound:
    intro P hterm hfin hsucc
    let idxRep : Fin M → Fin repCircuit.length := fun j => (hex_idx j).choose
    let idxFull : Fin M → Fin fullCircuit.length := fun j =>
      ⟨(idxRep j).val, lt_of_lt_of_le (idxRep j).isLt hrep_le_full⟩
    let gFull : (Fin fullCircuit.length → ℝ) → (Fin M → ℝ) := fun v j => v (idxFull j)
    have hgFull_meas : Measurable gFull := measurable_pi_iff.mpr fun j => measurable_pi_apply (idxFull j)
    let P_pulled := (P.isometryPullback V_trial hV_trial).mapOut gFull hgFull_meas
    have hpath : ∀ ψ : Ket (GaloisField 2 l),
        P_pulled.pathMeasure (AdaptiveBatchProtocol.iidSupply (MState.pure ψ)) =
          P.pathMeasure (AdaptiveBatchProtocol.iidSupply (MState.pure (isometryLiftKet V_trial hV_trial ψ))) := fun ψ => by
      change (P.isometryPullback V_trial hV_trial).pathMeasure _ = _
      exact P.isometryPullback_pathMeasure V_trial hV_trial (MState.pure ψ)
        (MState.pure (isometryLiftKet V_trial hV_trial ψ)) (hconj_eq ψ)
    have hterm' : ∀ ψ, IsRealKet ψ → P_pulled.terminatesAS (AdaptiveBatchProtocol.iidSupply (MState.pure ψ)) := fun ψ hψ => by
      unfold MeasurableAdaptiveProtocol.terminatesAS; rw [hpath ψ]
      exact hterm (isometryLiftKet V_trial hV_trial ψ) (hlift_real ψ hψ) (hlift_half ψ)
    have hfin' : ∀ ψ, IsRealKet ψ → P_pulled.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (MState.pure ψ)) := fun ψ hψ => by
      unfold MeasurableAdaptiveProtocol.hasFiniteCopies MeasurableAdaptiveProtocol.expectedCopiesENN; rw [hpath ψ]
      exact hfin (isometryLiftKet V_trial hV_trial ψ) (hlift_real ψ hψ) (hlift_half ψ)
    have hsucc' : ∀ ψ, IsRealKet ψ →
        1 - (1 / 3 : ℝ) ≤ P_pulled.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure ψ))
          {w | ∀ j : Fin M, |w j - (MState.pure ψ).exp_val (realInvolution hl (cs j))| ≤ ε} := fun ψ hψ => by
      rw [((P.isometryPullback V_trial hV_trial).mapOut_props gFull hgFull_meas _).2.2.2.2.2]
      unfold MeasurableAdaptiveProtocol.eventProb
      rw [P.isometryPullback_pathMeasure V_trial hV_trial (MState.pure ψ)
        (MState.pure (isometryLiftKet V_trial hV_trial ψ)) (hconj_eq ψ)]
      have h23 : 1 - (1 / 3 : ℝ) = 2 / 3 := by norm_num
      rw [h23]
      refine (hsucc (isometryLiftKet V_trial hV_trial ψ) (hlift_real ψ hψ) (hlift_half ψ)).trans ?_
      unfold MeasurableAdaptiveProtocol.eventProb
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω ⟨h1, h2⟩ => ⟨h1, fun j => ?_⟩)
      have hj := h2 (idxFull j)
      rw [interiorDeriv_padFullPool repCircuit H_obj _ (idxRep j), (hex_idx j).choose_spec ψ] at hj
      exact hj
    obtain ⟨_, ψ, hψ_real, hψ_lb⟩ := hweyl_pure (1 / 3) hδM le_rfl P_pulled hterm' hfin' hsucc'
    refine ⟨isometryLiftKet V_trial hV_trial ψ, hlift_real ψ hψ_real, hlift_half ψ, ?_⟩
    have hcop : P_pulled.expectedCopies (MState.pure ψ) =
        P.expectedCopies (MState.pure (isometryLiftKet V_trial hV_trial ψ)) := by
      unfold MeasurableAdaptiveProtocol.expectedCopies MeasurableAdaptiveProtocol.expectedCopiesSupply
        MeasurableAdaptiveProtocol.expectedCopiesENN
      rw [hpath ψ]; rfl
    rw [← hcop]; exact lt_of_lt_of_le hlb_beats hψ_lb
  · -- Unpadded `repCircuit` measurable lower bound:
    intro P hterm hfin hsucc
    let idxRep : Fin M → Fin repCircuit.length := fun j => (hex_idx j).choose
    let gRep : (Fin repCircuit.length → ℝ) → (Fin M → ℝ) := fun v j => v (idxRep j)
    have hgRep_meas : Measurable gRep := measurable_pi_iff.mpr fun j => measurable_pi_apply (idxRep j)
    let P_pulled := (P.isometryPullback V_trial hV_trial).mapOut gRep hgRep_meas
    have hpath : ∀ ψ : Ket (GaloisField 2 l),
        P_pulled.pathMeasure (AdaptiveBatchProtocol.iidSupply (MState.pure ψ)) =
          P.pathMeasure (AdaptiveBatchProtocol.iidSupply (MState.pure (isometryLiftKet V_trial hV_trial ψ))) := fun ψ => by
      change (P.isometryPullback V_trial hV_trial).pathMeasure _ = _
      exact P.isometryPullback_pathMeasure V_trial hV_trial (MState.pure ψ)
        (MState.pure (isometryLiftKet V_trial hV_trial ψ)) (hconj_eq ψ)
    have hterm' : ∀ ψ, IsRealKet ψ → P_pulled.terminatesAS (AdaptiveBatchProtocol.iidSupply (MState.pure ψ)) := fun ψ hψ => by
      unfold MeasurableAdaptiveProtocol.terminatesAS; rw [hpath ψ]
      exact hterm (isometryLiftKet V_trial hV_trial ψ) (hlift_real ψ hψ) (hlift_half ψ)
    have hfin' : ∀ ψ, IsRealKet ψ → P_pulled.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (MState.pure ψ)) := fun ψ hψ => by
      unfold MeasurableAdaptiveProtocol.hasFiniteCopies MeasurableAdaptiveProtocol.expectedCopiesENN; rw [hpath ψ]
      exact hfin (isometryLiftKet V_trial hV_trial ψ) (hlift_real ψ hψ) (hlift_half ψ)
    have hsucc' : ∀ ψ, IsRealKet ψ →
        1 - (1 / 3 : ℝ) ≤ P_pulled.eventProb (AdaptiveBatchProtocol.iidSupply (MState.pure ψ))
          {w | ∀ j : Fin M, |w j - (MState.pure ψ).exp_val (realInvolution hl (cs j))| ≤ ε} := fun ψ hψ => by
      rw [((P.isometryPullback V_trial hV_trial).mapOut_props gRep hgRep_meas _).2.2.2.2.2]
      unfold MeasurableAdaptiveProtocol.eventProb
      rw [P.isometryPullback_pathMeasure V_trial hV_trial (MState.pure ψ)
        (MState.pure (isometryLiftKet V_trial hV_trial ψ)) (hconj_eq ψ)]
      have h23 : 1 - (1 / 3 : ℝ) = 2 / 3 := by norm_num
      rw [h23]
      refine (hsucc (isometryLiftKet V_trial hV_trial ψ) (hlift_real ψ hψ) (hlift_half ψ)).trans ?_
      unfold MeasurableAdaptiveProtocol.eventProb
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω ⟨h1, h2⟩ => ⟨h1, fun j => ?_⟩)
      have hj := h2 (idxRep j)
      rw [(hex_idx j).choose_spec ψ] at hj
      exact hj
    obtain ⟨_, ψ, hψ_real, hψ_lb⟩ := hweyl_pure (1 / 3) hδM le_rfl P_pulled hterm' hfin' hsucc'
    refine ⟨isometryLiftKet V_trial hV_trial ψ, hlift_real ψ hψ_real, hlift_half ψ, ?_⟩
    have hcop : P_pulled.expectedCopies (MState.pure ψ) =
        P.expectedCopies (MState.pure (isometryLiftKet V_trial hV_trial ψ)) := by
      unfold MeasurableAdaptiveProtocol.expectedCopies MeasurableAdaptiveProtocol.expectedCopiesSupply
        MeasurableAdaptiveProtocol.expectedCopiesENN
      rw [hpath ψ]; rfl
    rw [← hcop]
    have hlog_rep_le : Real.log (repCircuit.length : ℝ) ≤ Real.log (fullCircuit.length : ℝ) := by
      have hpos : (0 : ℝ) < (repCircuit.length : ℝ) := by exact_mod_cast (show 1 ≤ repCircuit.length by omega)
      exact Real.log_le_log hpos (by exact_mod_cast hrep_le_full)
    have hlog_rep_nn : 0 ≤ Real.log (repCircuit.length : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ repCircuit.length by omega))
    have hpow_rep : C * (Real.log (repCircuit.length : ℝ)) ^ q ≤ C * (Real.log (fullCircuit.length : ℝ)) ^ q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_rep_nn hlog_rep_le q) hC.le
    exact lt_of_le_of_lt hpow_rep (lt_of_lt_of_le hlb_beats hψ_lb)

end SymmetricWeylInteriorMeasurable

/-! ## Section 5: Lifted Fermionic Pool & Qubit Pool Lower Bounds (#8, #9) -/

section FermionicAndQubitPoolMeasurable

open scoped Classical

/-- General finite-index 3-run median lift for arbitrary finite index type `κ` (`κ → ℝ`). -/
private lemma lift_finite_pi_lb {d κ : Type} [Fintype d] [DecidableEq d] [Fintype κ] {B : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : MeasurableAdaptiveProtocol d (κ → ℝ) B)
    (ρ : ι → MState d) (μ : ι → κ → ℝ) {ε δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hterm : ∀ i, P.terminatesAS (AdaptiveBatchProtocol.iidSupply (ρ i)))
    (hfin : ∀ i, P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply (ρ i)))
    (hsucc : ∀ i, 1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (ρ i))
      {v | ∀ k : κ, |v k - μ i k| ≤ ε})
    {η : ℝ} (hη : 0 < η) :
    ∃ P_fin : AdaptiveBatchProtocol d (κ → ℝ) B,
      (∀ i, 1 - δ ≤ @probEvent _ _ (P_fin.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => ∀ k : κ, |AdaptiveBatchProtocol.transcriptOut τ k - μ i k| ≤ ε)
        (Classical.decPred _)) ∧
      (∀ i, P_fin.expectedCopies (ρ i) ≤ 3 * (P.expectedCopies (ρ i) + η)) := by
  classical
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let gTo : (κ → ℝ) → (Fin (Fintype.card κ) → ℝ) := fun v j => v (e.symm j)
  have hgTo : Measurable gTo := measurable_pi_iff.mpr fun j => measurable_pi_apply (e.symm j)
  let P' := P.mapOut gTo hgTo
  have hprops := fun i => P.mapOut_props gTo hgTo (AdaptiveBatchProtocol.iidSupply (ρ i))
  have hsucc' : ∀ i, 1 - δ ≤ P'.eventProb (AdaptiveBatchProtocol.iidSupply (ρ i))
      {w | ∀ j : Fin (Fintype.card κ), |w j - μ i (e.symm j)| ≤ ε} := fun i => by
    rw [(hprops i).2.2.2.2.2]
    refine (hsucc i).trans_eq ?_
    congr 1; ext v
    change (∀ k : κ, |v k - μ i k| ≤ ε) ↔ ∀ j : Fin (Fintype.card κ), |v (e.symm j) - μ i (e.symm j)| ≤ ε
    exact ⟨fun h j => h (e.symm j), fun h k => by simpa [e.symm_apply_apply] using h (e k)⟩
  obtain ⟨Q', hQ'_acc, hQ'_cop⟩ := lift_finite_vector_lb P' ρ (fun i j => μ i (e.symm j))
    hδ0 hδ1 (fun i => (hprops i).2.1.mpr (hterm i)) (fun i => (hprops i).2.2.1.mpr (hfin i)) hsucc' hη
  let gBack : (Fin (Fintype.card κ) → ℝ) → (κ → ℝ) := fun w k => w (e k)
  refine ⟨protocolMapOut gBack Q', fun i => ?_, fun i => ?_⟩
  · have hmap := @protocolMapOut_event_and_copies _ _ _ _ _ B gBack Q' (ρ i)
      (fun v => ∀ k : κ, |v k - μ i k| ≤ ε) (Classical.decPred _)
    have hev_eq : @probEvent _ _ ((protocolMapOut gBack Q').transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => ∀ k : κ, |AdaptiveBatchProtocol.transcriptOut τ k - μ i k| ≤ ε) (Classical.decPred _) =
      @probEvent _ _ (Q'.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρ i)))
        (fun τ => ∀ j : Fin (Fintype.card κ), |AdaptiveBatchProtocol.transcriptOut τ j - μ i (e.symm j)| ≤ ε)
        (Classical.decPred _) := by
      have h1 : @protocolEventProb _ _ _ _ B (protocolMapOut gBack Q') (ρ i)
          (fun v => ∀ k : κ, |v k - μ i k| ≤ ε) (Classical.decPred _) =
        @protocolEventProb _ _ _ _ B Q' (ρ i)
          (fun w => ∀ k : κ, |gBack w k - μ i k| ≤ ε) (Classical.decPred _) := hmap.1
      change @protocolEventProb _ _ _ _ B (protocolMapOut gBack Q') (ρ i)
        (fun v => ∀ k : κ, |v k - μ i k| ≤ ε) (Classical.decPred _) = _
      rw [h1]
      unfold protocolEventProb probEvent
      congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gBack]
      exact ⟨fun h j => by simpa [e.apply_symm_apply] using h (e.symm j), fun h k => by simpa [e.symm_apply_apply] using h (e k)⟩
    rw [hev_eq]; exact hQ'_acc i
  · have hmap := @protocolMapOut_event_and_copies _ _ _ _ _ B gBack Q' (ρ i) (fun _ => True) (Classical.decPred _)
    rw [hmap.2]
    exact (hQ'_cop i).trans_eq (by
      change 3 * (P'.expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply (ρ i)) + η) = _
      rw [(hprops i).2.2.2.2.1]; rfl)

/-- Measurable-protocol full-list magnitude task on half-filled pure states (`prop:pool-batches`). -/
def IsPoolListMagProtocolMeasurable (n B : ℕ) (lamH ε δ N : ℝ)
    (Fam : Set (Ket (HalfFilled n)))
    (P : MeasurableAdaptiveProtocol (QubitVec n) (PoolGate n → ℝ) B) : Prop :=
  ∀ ψ : Ket (HalfFilled n), ψ ∈ Fam →
    let ρ := MState.pure (embedHalfFilledKet ψ)
    P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) ∧
    P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ) ∧
    P.expectedCopies ρ ≤ N ∧
    1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
      {v | ∀ g : PoolGate n, |v g - (|poolDeriv n lamH g ρ|)| ≤ ε}

/-- Measurable-protocol promised-gap gate selection task on half-filled pure states (`prop:pool-batches`). -/
def IsPoolGapSelectProtocolMeasurable (n B : ℕ) (lamH ε δ N : ℝ)
    [MeasurableSpace (PoolGate n)]
    (Fam : Set (Ket (HalfFilled n)))
    (P : MeasurableAdaptiveProtocol (QubitVec n) (PoolGate n) B) : Prop :=
  ∀ ψ : Ket (HalfFilled n), ψ ∈ Fam →
    let ρ := MState.pure (embedHalfFilledKet ψ)
    HasPoolGap n lamH ε ρ →
      P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) ∧
      P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ) ∧
      P.expectedCopies ρ ≤ N ∧
      1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
        {out | ∀ g : PoolGate n, |poolDeriv n lamH g ρ| - ε ≤ |poolDeriv n lamH out ρ|}

/-- Private helper factoring `PoolEnsembleTransfer` at `m₀_max = ⌊M_cap⌋` through an abstract
    finite family `Set.range ketAt ⊆ {ψ | IsRealKet ψ}` for all `m₀ ≤ M_cap`. -/
private lemma pool_finRealHF_transfer {n d : ℕ} {lamH ε δ u M_cap : ℝ}
    (htrans_max : PoolEnsembleTransfer n d (Nat.floor M_cap) lamH ε δ u {ψ : Ket (HalfFilled n) | IsRealKet ψ}) :
    ∃ (FinIdx : Type) (_ : Fintype FinIdx) (ketAt : FinIdx → Ket (HalfFilled n)),
      (∀ p : FinIdx, IsRealKet (ketAt p)) ∧
      (∀ m₀ : ℕ, (m₀ : ℝ) ≤ M_cap → PoolEnsembleTransfer n d m₀ lamH ε δ u (Set.range ketAt)) := by
  classical
  let codeToW : (StarDouble n → Fin 3) → (StarDouble n → ℝ) := fun c s =>
    match c s with | 0 => 0 | 1 => u | 2 => 2 * u
  let FinAdm := {c : StarDouble n → Fin 3 // AdmissiblePoolWeight n d u (codeToW c)}
  let Ωc : FinAdm → Type := fun c => (htrans_max (codeToW c.1) c.2).choose
  let instFc : ∀ c : FinAdm, Fintype (Ωc c) := fun c => (htrans_max (codeToW c.1) c.2).choose_spec.choose
  let μc : ∀ c : FinAdm, @ProbDistribution (Ωc c) (instFc c) := fun c =>
    (htrans_max (codeToW c.1) c.2).choose_spec.choose_spec.choose
  let ψc : ∀ c : FinAdm, Ωc c → Ket (HalfFilled n) := fun c =>
    (htrans_max (codeToW c.1) c.2).choose_spec.choose_spec.choose_spec.choose
  have hspec_c := fun c : FinAdm =>
    (htrans_max (codeToW c.1) c.2).choose_spec.choose_spec.choose_spec.choose_spec
  let : ∀ c : FinAdm, Fintype (Ωc c) := instFc
  refine ⟨Σ c : FinAdm, Ωc c, inferInstance, fun p => ψc p.1 p.2, fun p => (hspec_c p.1).1 p.2, ?_⟩
  intro m₀ hm₀ w hadm
  let c0 : StarDouble n → Fin 3 := fun s => if w s = 0 then 0 else if w s = u then 1 else 2
  have hcw : w = codeToW c0 := by
    funext s; dsimp only [codeToW, c0]
    rcases hadm.2.1 s with h0 | h1 | h2
    · rw [ite_eq_left h0]; exact h0
    · by_cases h0 : w s = 0
      · rw [ite_eq_left h0]; exact h0
      · rw [ite_eq_right h0, ite_eq_left h1]; exact h1
    · by_cases h0 : w s = 0
      · rw [ite_eq_left h0]; exact h0
      · by_cases hu1 : w s = u
        · rw [ite_eq_right h0, ite_eq_left hu1]; exact hu1
        · rw [ite_eq_right h0, ite_eq_right hu1]; exact h2
  have hm₀_le_max : m₀ ≤ Nat.floor M_cap := Nat.le_floor hm₀
  revert hadm
  rw [hcw]
  intro hadm
  let c : FinAdm := ⟨c0, hadm⟩
  refine ⟨Ωc c, instFc c, μc c, ψc c, fun ω => ⟨⟨c, ω⟩, rfl⟩, (hspec_c c).2.1,
    fun B_any Out Q hle => (hspec_c c).2.2 B_any Out Q (fun τ => (hle τ).trans hm₀_le_max)⟩

/-- **8. Proposition K.2 (`prop:pool-batches`, `app_pool_lower.tex:9–21`, Table 3 — Measurable Adaptive Protocols):**
    Black-box lift of ALL SIX lower bounds of Proposition K.2 (unrestricted, `B = 1` singles, and
    general batch-`B` converse for BOTH full-list magnitude estimation AND promised-`4ε`-gap selection)
    to arbitrary `MeasurableAdaptiveProtocol`, via `pool_batches_of_transfer` + `realRandPhase_poolEnsembleTransfer`
    factored through the finite ensemble family `FinRealHF ⊆ RealHF`! -/
theorem prop_pool_batches_measurable (C_poly : ℝ) (hC : 0 ≤ C_poly) :
    ∃ (n₀ : ℕ) (c_pool : ℝ), 0 < c_pool ∧
      ∀ {n B : ℕ}, n₀ ≤ n → Even n → 1 ≤ B →
        ∀ {lamH ε δ N : ℝ},
          0 < lamH → 0 < ε → 192 ≤ lamH / ε → 0 < δ → δ ≤ 1 / 3 →
          lamH / ε ≤ (n : ℝ) ^ C_poly → δ⁻¹ ≤ (n : ℝ) ^ C_poly → 0 ≤ N →
          let L := lamH / ε
          let s := min (n : ℝ) L
          let RealHF : Set (Ket (HalfFilled n)) := {ψ | IsRealKet ψ}
          (∀ P : MeasurableAdaptiveProtocol (QubitVec n) (PoolGate n → ℝ) B,
            IsPoolListMagProtocolMeasurable n B lamH ε δ N RealHF P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ N) ∧
          (∀ [MeasurableSpace (PoolGate n)] [MeasurableSingletonClass (PoolGate n)]
              (P : MeasurableAdaptiveProtocol (QubitVec n) (PoolGate n) B),
            IsPoolGapSelectProtocolMeasurable n B lamH ε δ N RealHF P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) ≤ N) := by
  classical
  obtain ⟨n₀, hn₀64, hn₀⟩ := exists_n0_pool_poly C_poly hC
  refine ⟨n₀, (1 : ℝ) / (3 * (10 : ℝ) ^ 22), by positivity, ?_⟩
  intro n B hn heven hB1 lamH ε δ N hlam hε hL hδ0 hδ1 hL_poly hδ_poly hN_nn
  set L := lamH / ε
  rcases hn₀ n hn L δ hL hδ0 hδ1 hL_poly hδ_poly with ⟨hcap1, hcap2, _, hcap4, hcap5, _⟩
  set u : ℝ := 24 / L
  set d : ℕ := min n (Nat.floor (L / 96))
  have hfl2 : 2 ≤ Nat.floor (L / 96) := Nat.le_floor (by linarith)
  have hd2 : 2 ≤ d := le_min (by omega) hfl2
  have hd_n : d ≤ n := min_le_left _ _
  have hdu : (d : ℝ) * u ≤ 1 / 4 := by
    have hd_fl : (d : ℝ) ≤ L / 96 := le_trans (by exact_mod_cast min_le_right n _) (Nat.floor_le (by linarith))
    dsimp only [u]
    calc (d : ℝ) * (24 / L) ≤ (L / 96) * (24 / L) := mul_le_mul_of_nonneg_right hd_fl (by positivity)
      _ = 1 / 4 := by field_simp [show L ≠ 0 by linarith]; norm_num
  have hd_cond : d = n ∨ L / 192 ≤ (d : ℝ) ^ 2 := by
    by_cases h : n ≤ Nat.floor (L / 96)
    · left; exact min_eq_left h
    · right
      have hdeq : d = Nat.floor (L / 96) := min_eq_right (le_of_not_ge h)
      rw [hdeq]
      have hfl_ge : L / 192 ≤ (Nat.floor (L / 96) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (L / 96)
        linarith
      have h1 : (1 : ℝ) ≤ (Nat.floor (L / 96) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.floor (L / 96))
      nlinarith
  set M_cap : ℝ := 25 * (n : ℝ) ^ 2 * L ^ 2 * (1 + Real.log ((n : ℝ) / δ)) + 2
  set m₀_max : ℕ := Nat.floor M_cap
  have hm₀_max_le : (m₀_max : ℝ) ≤ M_cap := by
    refine Nat.floor_le ?_
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg (by
      rw [one_le_div hδ0]
      have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hn₀64 hn
      linarith only [hn64, hδ1])
    positivity
  have htrans_max : PoolEnsembleTransfer n d m₀_max lamH ε δ u {ψ : Ket (HalfFilled n) | IsRealKet ψ} := by
    set D : ℝ := (Fintype.card (HalfFilled n) : ℝ)
    have hD_pos : 0 < D := Nat.cast_pos.mpr (card_halfFilled_pos n)
    have hm2 : (m₀_max : ℝ) ^ 2 ≤ M_cap ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m₀_max) hm₀_max_le 2
    have htv_m : (1 / 2 : ℝ) * (m₀_max : ℝ) ^ 2 * (2 / D) + (Real.exp ((m₀_max : ℝ) ^ 2 * (2 / D) / 2) - 1) ≤ δ / 64 := by
      have h1 : (1 / 2 : ℝ) * (m₀_max : ℝ) ^ 2 * (2 / D) ≤ (1 / 2 : ℝ) * M_cap ^ 2 * (2 / D) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 (by norm_num)) (by positivity)
      have h2 : Real.exp ((m₀_max : ℝ) ^ 2 * (2 / D) / 2) ≤ Real.exp (M_cap ^ 2 * (2 / D) / 2) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 (by positivity)) (by norm_num))
      linarith only [h1, h2, hcap2]
    have hgood_m : 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * (lamH / ε) ^ 2 * (1 / D) ≤ δ / 64 := by
      have h20 : (1 : ℝ) / D ≤ (64 + 16 * (n : ℝ) ^ 2) / D :=
        div_le_div_of_nonneg_right (by nlinarith) hD_pos.le
      calc 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * L ^ 2 * (1 / D)
          ≤ 16 * ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) * L ^ 2 * ((64 + 16 * (n : ℝ) ^ 2) / D) :=
            mul_le_mul_of_nonneg_left h20 (by positivity)
        _ ≤ δ / 64 := hcap4
    exact realRandPhase_poolEnsembleTransfer (by omega) hlam hε htv_m hgood_m
  -- Factor `htrans_max` through an abstract FINITE family `FinRealHF ⊆ RealHF`:
  obtain ⟨FinIdx, instFinIdx, ketAt, hket_real, htrans_fin⟩ := pool_finRealHF_transfer htrans_max
  let : Fintype FinIdx := instFinIdx
  let FinRealHF : Set (Ket (HalfFilled n)) := Set.range ketAt
  have hFin_sub : FinRealHF ⊆ {ψ : Ket (HalfFilled n) | IsRealKet ψ} := by
    rintro ψ ⟨p, rfl⟩; exact hket_real p
  have hpool_base := fun {N' : ℝ} (hN'_nn : 0 ≤ N') =>
    pool_batches_of_transfer heven (le_trans hn₀64 hn) hB1 (L := L) rfl hL hlam hε hδ0 hδ1
      (u := u) le_rfl (div_le_div_of_nonneg_right (by norm_num) (by linarith))
      (by dsimp only [u]; rw [div_le_iff₀ (by linarith)]; linarith)
      hd2 hd_n hdu hd_cond hN'_nn ⟨hcap1, hcap5⟩ htrans_fin
  constructor
  · -- Part (1): Full-list magnitude estimation (`IsPoolListMagProtocolMeasurable`):
    intro P hP
    have h3 : ∀ η : ℝ, 0 < η →
        ((1 : ℝ) / (10 : ℝ) ^ 22) * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ 3 * (N + η) ∧
        (B = 1 → ((1 : ℝ) / (10 : ℝ) ^ 22) * (n : ℝ) ^ 2 * L ^ 2 * Real.log (min (n : ℝ) L / δ) ≤ 3 * (N + η)) ∧
        ((1 : ℝ) / (10 : ℝ) ^ 22) * (L ^ 2 * Real.log ((n : ℝ) / δ) +
          min (n : ℝ) L ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ 3 * (N + η) := by
      intro η hη
      obtain ⟨P_fin, hacc, hcop⟩ := lift_finite_pi_lb P
        (fun p : FinIdx => MState.pure (embedHalfFilledKet (ketAt p)))
        (fun p g => |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (ketAt p)))|)
        hδ0 (by linarith only [hδ1])
        (fun p => (hP (ketAt p) (hFin_sub ⟨p, rfl⟩)).1)
        (fun p => (hP (ketAt p) (hFin_sub ⟨p, rfl⟩)).2.1)
        (fun p => (hP (ketAt p) (hFin_sub ⟨p, rfl⟩)).2.2.2) hη
      have hP_fin : IsPoolListMagProtocol n B lamH ε δ (3 * (N + η)) FinRealHF P_fin := by
        rintro ψ ⟨p, rfl⟩
        have hN_le := (hP (ketAt p) (hFin_sub ⟨p, rfl⟩)).2.2.1
        refine ⟨(hcop p).trans (by linarith only [hN_le]), ?_⟩
        convert hacc p
      exact (hpool_base (by linarith only [hN_nn, hη])).1 P_fin hP_fin
    refine ⟨?_, ?_, ?_⟩
    · apply le_of_forall_pos_le_add; intro η hη; have h := (h3 η hη).1; linarith only [h]
    · intro hB1'; apply le_of_forall_pos_le_add; intro η hη; have h := (h3 η hη).2.1 hB1'; linarith only [h]
    · apply le_of_forall_pos_le_add; intro η hη; have h := (h3 η hη).2.2; linarith only [h]
  · -- Part (2): Promised-`4ε`-gap selection (`IsPoolGapSelectProtocolMeasurable`):
    intro _ _ P hP
    let GapIdx := {p : FinIdx // HasPoolGap n lamH ε (MState.pure (embedHalfFilledKet (ketAt p)))}
    let gStar : GapIdx → PoolGate n := fun p => p.2.choose
    have huniq : ∀ (p : GapIdx) (out : PoolGate n),
        (∀ g : PoolGate n, |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (ketAt p.1)))| - ε ≤
          |poolDeriv n lamH out (MState.pure (embedHalfFilledKet (ketAt p.1)))|) →
        out = gStar p := by
      intro p out hopt
      by_contra hne
      have hgap := p.2.choose_spec out hne
      have hle := hopt (gStar p)
      linarith only [hgap, hle, hε]
    have h3 : ∀ η : ℝ, 0 < η →
        ((1 : ℝ) / (10 : ℝ) ^ 22) * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ 3 * (N + η) ∧
        (B = 1 → ((1 : ℝ) / (10 : ℝ) ^ 22) * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ 3 * (N + η)) ∧
        ((1 : ℝ) / (10 : ℝ) ^ 22) * (L ^ 2 * Real.log ((n : ℝ) / δ) +
          min (n : ℝ) L ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (min (n : ℝ) L * δ)) / (B : ℝ)) ≤ 3 * (N + η) := by
      intro η hη
      obtain ⟨P_fin, hacc, hcop⟩ := lift_finite_unique_lb P
        (fun p : GapIdx => MState.pure (embedHalfFilledKet (ketAt p.1)))
        gStar hδ0 (by linarith only [hδ1])
        (fun p => (hP (ketAt p.1) (hFin_sub ⟨p.1, rfl⟩) p.2).1)
        (fun p => (hP (ketAt p.1) (hFin_sub ⟨p.1, rfl⟩) p.2).2.1)
        (fun p => (hP (ketAt p.1) (hFin_sub ⟨p.1, rfl⟩) p.2).2.2.2.trans (by
          unfold MeasurableAdaptiveProtocol.eventProb
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω ⟨h1, h2⟩ => ⟨h1, huniq p _ h2⟩))) hη
      have hP_fin : IsPoolGapSelectProtocol n B lamH ε δ (3 * (N + η)) FinRealHF P_fin := by
        intro ψ hψ
        rcases hψ with ⟨p, rfl⟩
        dsimp only
        intro hgap
        let pg : GapIdx := ⟨p, hgap⟩
        have hN_le := (hP (ketAt p) (hFin_sub ⟨p, rfl⟩) hgap).2.2.1
        refine ⟨(hcop pg).trans (by linarith only [hN_le]), ?_⟩
        refine (hacc pg).trans (by
          have hm := @probEvent_mono _ _ (P_fin.transcriptLaw (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet (ketAt p)))))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = gStar pg)
            (fun τ => ∀ g : PoolGate n,
              |poolDeriv n lamH g (MState.pure (embedHalfFilledKet (ketAt p)))| - ε ≤
                |poolDeriv n lamH (AdaptiveBatchProtocol.transcriptOut τ) (MState.pure (embedHalfFilledKet (ketAt p)))|)
            (Classical.decPred _) (Classical.decPred _)
            (fun τ hτ g => by
              rw [hτ]
              by_cases hge : g = gStar pg
              · rw [hge]; linarith only [hε]
              · have := pg.2.choose_spec g hge; linarith only [this, hε])
          convert hm)
      exact (hpool_base (by linarith only [hN_nn, hη])).2 P_fin hP_fin
    refine ⟨?_, ?_, ?_⟩
    · apply le_of_forall_pos_le_add; intro η hη; have h := (h3 η hη).1; linarith only [h]
    · intro hB1'; apply le_of_forall_pos_le_add; intro η hη; have h := (h3 η hη).2.1 hB1'; linarith only [h]
    · apply le_of_forall_pos_le_add; intro η hη; have h := (h3 η hη).2.2; linarith only [h]

/-- Private finite-family helper for Qubit-Pool Unrestricted Selection LB: identical to `hsel` in
    `qubit_pool_unrestricted_lb`, requiring accuracy ONLY on `hardRefState` and `hardAltState j l`. -/
private lemma qubit_pool_sel_finite_lb {n : ℕ} (hn : 20 ≤ n) {lamH ε δ : ℝ}
    (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) (B : ℕ) :
    let L := lamH / ε
    have hα0 : 0 ≤ 3 / (2 * L) := by have : 0 < L := div_pos hlamH hε; positivity
    have hα : 2 * (3 / (2 * L)) ≤ 3 / 4 := by
      have hLpos : 0 < L := div_pos hlamH hε
      rw [show 2 * (3 / (2 * L)) = 3 / L by field_simp [hLpos.ne'], div_le_iff₀ hLpos]; linarith
    ∀ (P : AdaptiveBatchProtocol (QubitVec n) (PauliString n) B),
      (1 - δ ≤ @probEvent _ _ (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply (hardRefState hn hα0 hα)))
        (fun t => AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn) (Classical.decPred _)) →
      (∀ j l : Fin (hardR n),
        1 - δ ≤ @probEvent _ _ (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply (hardAltState hn hα0 hα j l)))
          (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn j l) (Classical.decPred _)) →
      ∃ jl : Fin (hardR n) × Fin (hardR n),
        (1 / 200 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
          P.expectedCopies (hardAltState hn hα0 hα jl.1 jl.2) := by
  classical
  intro L hα0 hα P href_hit halt_hit
  have hLpos : 0 < L := div_pos hlamH hε
  let α : ℝ := 3 / (2 * L)
  let ρRef := hardRefState hn hα0 hα
  let ρAlt (j l : Fin (hardR n)) := hardAltState hn hα0 hα j l
  have hr2 : 2 ≤ hardR n := hardR_ge_two hn
  have hr_pos : (0 : ℝ) < (hardR n : ℝ) := by exact_mod_cast (by omega : 0 < hardR n)
  let lawRef := P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρRef)
  have href_hit' : 1 - δ ≤ probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn) := by
    convert href_hit
  have hsum_alt : ∑ jl : Fin (hardR n) × Fin (hardR n),
      probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) ≤ δ := by
    have hdisj : ∀ jl : Fin (hardR n) × Fin (hardR n),
        ∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2 →
          AdaptiveBatchProtocol.transcriptOut t ≠ hardRefQ hn := fun jl t ht => by
      rw [ht]; exact (hardRefQ_ne_hardAltQ hn jl.1 jl.2).symm
    have hsum_eq : ∑ jl : Fin (hardR n) × Fin (hardR n),
        probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) =
        probEvent lawRef (fun t => ∃ jl : Fin (hardR n) × Fin (hardR n),
          AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) := by
      rw [probEvent_eq_expect]; simp_rw [probEvent_eq_expect]; unfold probExpect
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum]; congr 1
      by_cases hex : ∃ jl : Fin (hardR n) × Fin (hardR n),
          AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2
      · rcases hex with ⟨jl₀, hjl₀⟩
        simp only [show ∃ jl : Fin (hardR n) × Fin (hardR n),
          AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2 from ⟨jl₀, hjl₀⟩, ↓reduceIte]
        rw [Finset.sum_eq_single jl₀]
        · simp [hjl₀]
        · intro jl _ hne
          have hne' : AdaptiveBatchProtocol.transcriptOut t ≠ hardAltQ hn jl.1 jl.2 := fun h =>
            hne (Prod.ext (hardAltQ_injective hn (h.symm.trans hjl₀)).1
              (hardAltQ_injective hn (h.symm.trans hjl₀)).2)
          simp [hne']
        · simp
      · simp only [hex, ↓reduceIte]
        exact Finset.sum_eq_zero fun jl _ => by simp [show AdaptiveBatchProtocol.transcriptOut t ≠ hardAltQ hn jl.1 jl.2 from fun h => hex ⟨jl, h⟩]
    rw [hsum_eq]
    have hsub : probEvent lawRef (fun t => ∃ jl : Fin (hardR n) × Fin (hardR n),
          AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) ≤
        probEvent lawRef (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn)) :=
      probEvent_mono _ fun t ⟨jl, hjl⟩ => hdisj jl t hjl
    rw [probEvent_compl] at hsub
    linarith only [hsub, href_hit']
  have hex_jl : ∃ jl : Fin (hardR n) × Fin (hardR n),
      probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) ≤
        δ / (hardR n : ℝ) ^ 2 := by
    by_contra hall; push Not at hall
    have hgt : (Finset.univ : Finset (Fin (hardR n) × Fin (hardR n))).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hgt fun jl _ => hall jl
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, ← sq, mul_div_cancel₀ _ (pow_ne_zero 2 hr_pos.ne')] at hlt
    linarith only [hlt, hsum_alt]
  rcases hex_jl with ⟨⟨j, l⟩, hb_le⟩
  refine ⟨⟨j, l⟩, ?_⟩
  let lawAlt := P.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρAlt j l))
  have hac_step : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → QubitVec n)),
      AbsCont (Λ.measure (AdaptiveBatchProtocol.iidSupply (ρAlt j l) k hk))
              (Λ.measure (AdaptiveBatchProtocol.iidSupply ρRef k hk)) := by
    intro k _ m Λ
    change AbsCont (Λ.measure ((hardAltState hn hα0 hα j l) ⊗ᴹ^ k))
      (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ k))
    unfold hardAltState hardRefState
    rw [povm_measure_diagBasisState_pow, povm_measure_diagBasisState_pow]
    refine probMix_absCont (fun x hx0 => ?_) _
    rw [probProdPi_apply] at hx0
    rcases Finset.prod_eq_zero_iff.mp hx0 with ⟨c, _, hc0⟩
    exact False.elim ((hardRefDist_pos hn hα0 hα (x c)).ne' hc0)
  have hkl_step : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → QubitVec n)),
      klDiv (Λ.measure (AdaptiveBatchProtocol.iidSupply (ρAlt j l) k hk))
            (Λ.measure (AdaptiveBatchProtocol.iidSupply ρRef k hk)) ≤ (4 * α ^ 2) * (k : ℝ) := by
    intro k _ m Λ
    change klDiv (Λ.measure ((hardAltState hn hα0 hα j l) ⊗ᴹ^ k))
      (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ k)) ≤ _
    unfold hardAltState hardRefState
    rw [povm_measure_diagBasisState_pow, povm_measure_diagBasisState_pow]
    have hac1 : AbsCont (hardAltDist hn hα0 hα j l) (hardRefDist hn hα0 hα) :=
      fun x h0 => False.elim ((hardRefDist_pos hn hα0 hα x).ne' h0)
    have hac_k : AbsCont (probProdPi (fun _ : Fin k => hardAltDist hn hα0 hα j l))
        (probProdPi (fun _ : Fin k => hardRefDist hn hα0 hα)) := by
      intro x hx0; rw [probProdPi_apply] at hx0
      rcases Finset.prod_eq_zero_iff.mp hx0 with ⟨c, _, hc0⟩
      exact False.elim ((hardRefDist_pos hn hα0 hα (x c)).ne' hc0)
    calc klDiv _ _ ≤ klDiv (probProdPi (fun _ : Fin k => hardAltDist hn hα0 hα j l))
          (probProdPi (fun _ : Fin k => hardRefDist hn hα0 hα)) := klDiv_probMix_le hac_k _
      _ = (k : ℝ) * klDiv (hardAltDist hn hα0 hα j l) (hardRefDist hn hα0 hα) := klDiv_probProdPi_const hac1 k
      _ ≤ (k : ℝ) * (4 * α ^ 2) := mul_le_mul_of_nonneg_left (klDiv_hardAlt_hardRef_le hn hα0 hα j l) (Nat.cast_nonneg k)
      _ = (4 * α ^ 2) * (k : ℝ) := mul_comm _ _
  have hchain := AdaptiveBatchProtocol.adaptive_kl_chain_rule P
    (AdaptiveBatchProtocol.iidSupply (ρAlt j l)) (AdaptiveBatchProtocol.iidSupply ρRef)
    (4 * α ^ 2) hac_step hkl_step
  have hac_full := AdaptiveBatchProtocol.transcriptLaw_absCont P
    (AdaptiveBatchProtocol.iidSupply (ρAlt j l)) (AdaptiveBatchProtocol.iidSupply ρRef) hac_step
  let E : AdaptiveBatchProtocol.Transcript P → Prop := fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn j l
  have hdpi := binary_dpi_kl hac_full E
  set a := probEvent lawAlt E
  set b := probEvent lawRef E
  have ha_ge : (2 / 3 : ℝ) ≤ a := by
    have h1 : 1 - δ ≤ a := by convert halt_hit j l
    linarith only [h1, hδ1]
  have ha_le1 : a ≤ 1 := probEvent_le_one _ _
  have hb_pos : 0 < b := by
    apply lt_of_le_of_ne (probEvent_nonneg _ _)
    intro h0
    have hq0 : ∀ t ∈ Finset.univ.filter E, (lawRef t : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp h0.symm
    have ha0 : a = 0 := Finset.sum_eq_zero fun t ht => hac_full t (hq0 t ht)
    linarith only [ha0, ha_ge]
  have hr2_ge4 : (4 : ℝ) ≤ (hardR n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (hardR n : ℝ) := by exact_mod_cast hr2
    nlinarith only [this]
  have hb_lt1 : b < 1 := by
    have : δ / (hardR n : ℝ) ^ 2 ≤ (1 / 3) / 4 := div_le_div₀ (by norm_num) hδ1 (by norm_num) hr2_ge4
    linarith only [hb_le, this]
  have hbin := binaryKL_ge_mul_log_inv (by linarith only [ha_ge]) ha_le1 hb_pos hb_lt1
  have hinv_ge : (hardR n : ℝ) ^ 2 / δ ≤ 1 / b := by
    rw [div_le_div_iff₀ hδ0 hb_pos, one_mul, ← le_div_iff₀' (pow_pos hr_pos 2)]
    exact hb_le
  have hlog_b := Real.log_le_log (by positivity) hinv_ge
  have h8_le : (8 : ℝ) ≤ (hardR n : ℝ) ^ 2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith only [hr2_ge4, hδ1]
  have hlog2_le : Real.log 2 ≤ (1 / 3 : ℝ) * Real.log ((hardR n : ℝ) ^ 2 / δ) := by
    have h := Real.log_le_log (by norm_num) h8_le
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h; push_cast at h; linarith only [h]
  have hnd_sq : (n : ℝ) / δ ≤ ((hardR n : ℝ) ^ 2 / δ) ^ 2 := by
    have hn12 : (n : ℝ) ≤ 12 * (hardR n : ℝ) := by exact_mod_cast n_le_twelve_hardR hn
    have hr2' : (2 : ℝ) ≤ (hardR n : ℝ) := by exact_mod_cast hr2
    rw [div_pow, div_le_div_iff₀ hδ0 (pow_pos hδ0 2)]
    have h12 : 12 * δ ≤ (hardR n : ℝ) ^ 3 := by nlinarith only [hr2', hδ1, sq_nonneg ((hardR n : ℝ) - 2)]
    calc (n : ℝ) * δ ^ 2 ≤ (12 * (hardR n : ℝ)) * δ ^ 2 := mul_le_mul_of_nonneg_right hn12 (sq_nonneg δ)
      _ = (12 * δ) * ((hardR n : ℝ) * δ) := by ring
      _ ≤ (hardR n : ℝ) ^ 3 * ((hardR n : ℝ) * δ) := mul_le_mul_of_nonneg_right h12 (mul_nonneg hr_pos.le hδ0.le)
      _ = ((hardR n : ℝ) ^ 2) ^ 2 * δ := by ring
  have hlog_nd : Real.log ((n : ℝ) / δ) ≤ 2 * Real.log ((hardR n : ℝ) ^ 2 / δ) := by
    have h := Real.log_le_log (by positivity) hnd_sq
    rw [Real.log_pow] at h; push_cast at h; linarith only [h]
  have hpl_le : paperLog ((n : ℝ) / δ) ≤ 2 * Real.log ((n : ℝ) / δ) := by
    have hnd_ge2 : (2 : ℝ) ≤ (n : ℝ) / δ := by
      have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [le_div_iff₀ hδ0]; nlinarith only [this, hδ1]
    have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) / δ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hnd_ge2
    unfold paperLog
    rw [max_eq_right hlogb_ge1, Real.logb]
    have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have he4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by have := real_exp_one_le_four; linarith only [this]
      have hlog := Real.log_le_log (Real.exp_pos 1) he4
      rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog]
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg (by linarith only [hnd_ge2])
    nlinarith only [hln2_ge, hlog_nn]
  have hlow : (1 / 12 : ℝ) * paperLog ((n : ℝ) / δ) ≤ binaryKL a b := by
    have hlog_nn : 0 ≤ Real.log ((hardR n : ℝ) ^ 2 / δ) := Real.log_nonneg (by linarith only [h8_le])
    have ha_mul := mul_le_mul ha_ge hlog_b hlog_nn (by linarith only [ha_ge])
    linarith only [hbin, ha_mul, hlog2_le, hlog_nd, hpl_le]
  have hrate : 4 * α ^ 2 = 9 / L ^ 2 := by dsimp [α]; field_simp [hLpos.ne']; ring
  rw [hrate] at hchain
  have hcomb : (1 / 12 : ℝ) * paperLog ((n : ℝ) / δ) ≤ (9 / L ^ 2) * P.expectedCopies (ρAlt j l) :=
    hlow.trans (hdpi.trans hchain)
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg L)
  have hsimp : L ^ 2 * ((9 / L ^ 2) * P.expectedCopies (ρAlt j l)) = 9 * P.expectedCopies (ρAlt j l) := by
    field_simp [hLpos.ne']
  rw [hsimp] at hmul
  have hnn : 0 ≤ L ^ 2 * paperLog ((n : ℝ) / δ) := mul_nonneg (sq_nonneg L) (paperLog_pos _).le
  linarith only [hmul, hnn]

/-- **9. Qubit-Pool Unrestricted Lower Bound (Measurable Adaptive Protocols, `app_qubits.tex:31–68`):**
    For `n ≥ 20`, `L = λ_H / ε ≥ 4`, `0 < δ ≤ 1/3`, and ANY batch size `B : ℕ`, EVERY
    `MeasurableAdaptiveProtocol` solving `ε`-optimal qubit-pool selection OR full-list estimation
    to error `≤ ε / 2` with probability `≥ 1 - δ` requires `≥ (1 / 600) L² paperLog (n / δ)` expected copies. -/
theorem qubit_pool_unrestricted_lb_measurable {n : ℕ} (hn : 20 ≤ n) {lamH ε δ : ℝ}
    (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) (B : ℕ) :
    let H := hardZ0Obj (by omega) lamH
    let L := lamH / ε
    (∀ [MeasurableSpace (PauliString n)] [MeasurableSingletonClass (PauliString n)]
        (P : MeasurableAdaptiveProtocol (QubitVec n) (PauliString n) B),
      (∀ ρ : MState (QubitVec n), P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ)) →
      (∀ ρ : MState (QubitVec n), P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ)) →
      (∀ ρ : MState (QubitVec n),
        1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
          {out | out ∈ qubitPoolSet (evenSpin n) ∧
            ∀ Q ∈ qubitPoolSet (evenSpin n), |H.grad ρ Q| ≤ |H.grad ρ out| + ε}) →
      ∃ ρ : MState (QubitVec n),
        (1 / 600 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤ P.expectedCopies ρ) ∧
    (∀ (P : MeasurableAdaptiveProtocol (QubitVec n) (PauliString n → ℝ) B),
      (∀ ρ : MState (QubitVec n), P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ)) →
      (∀ ρ : MState (QubitVec n), P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ)) →
      (∀ ρ : MState (QubitVec n),
        1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
          {est | ∀ Q ∈ qubitPoolSet (evenSpin n), |est Q - H.grad ρ Q| ≤ ε / 2}) →
      ∃ ρ : MState (QubitVec n),
        (1 / 600 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤ P.expectedCopies ρ) := by
  classical
  intro H L
  have hLpos : 0 < L := div_pos hlamH hε
  have hα0 : 0 ≤ 3 / (2 * L) := by positivity
  have hα : 2 * (3 / (2 * L)) ≤ 3 / 4 := by
    rw [show 2 * (3 / (2 * L)) = 3 / L by field_simp [hLpos.ne'], div_le_iff₀ hLpos]; linarith
  let ρFam : Option (Fin (hardR n) × Fin (hardR n)) → MState (QubitVec n)
    | none => hardRefState hn hα0 hα
    | some jl => hardAltState hn hα0 hα jl.1 jl.2
  let targ : Option (Fin (hardR n) × Fin (hardR n)) → PauliString n
    | none => hardRefQ hn
    | some jl => hardAltQ hn jl.1 jl.2
  set LB : ℝ := (1 / 200 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ)
  have hLB_div : (1 / 600 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) = LB / 3 := by dsimp only [LB]; ring
  constructor
  · -- Selection task via `lift_finite_unique_lb`:
    intro _ _ P hterm hfin hsucc
    obtain ⟨jl, hjl⟩ := exists_ge_div_three_of_forall_eta
        (fun jl : Fin (hardR n) × Fin (hardR n) => P.expectedCopies (ρFam (some jl))) LB fun η hη => by
      have hsucc_u : ∀ a : Option (Fin (hardR n) × Fin (hardR n)),
          1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (ρFam a)) {targ a} := by
        rintro (_ | ⟨j, l⟩)
        · exact (hsucc (ρFam none)).trans (by
            unfold MeasurableAdaptiveProtocol.eventProb
            exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω ⟨h1, h2⟩ =>
              ⟨h1, hardRef_selection_unique hn hlamH hε hL h2.1 h2.2⟩))
        · exact (hsucc (ρFam (some (j, l)))).trans (by
            unfold MeasurableAdaptiveProtocol.eventProb
            exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω ⟨h1, h2⟩ =>
              ⟨h1, hardAlt_selection_unique hn hlamH hε hL j l h2.1 h2.2⟩))
      obtain ⟨Q, hQ_acc, hQ_cop⟩ := lift_finite_unique_lb P ρFam targ hδ0 (by linarith only [hδ1])
        (fun a => hterm (ρFam a)) (fun a => hfin (ρFam a)) hsucc_u hη
      obtain ⟨jl, hjl⟩ := qubit_pool_sel_finite_lb hn hlamH hε hL hδ0 hδ1 B Q
        (hQ_acc none) (fun j l => hQ_acc (some (j, l)))
      exact ⟨jl, hjl.trans (hQ_cop (some jl))⟩
    exact ⟨ρFam (some jl), by rwa [hLB_div]⟩
  · -- Full-list task via `lift_finite_pi_lb` + deterministic argmax reduction to `qubit_pool_sel_finite_lb`:
    intro P hterm hfin hsucc
    have hne : (qubitPoolSet (evenSpin n)).Nonempty := ⟨hardRefQ hn, hardRefQ_mem_qubitPool hn⟩
    let pickMax : (PauliString n → ℝ) → PauliString n := fun est =>
      Classical.choose (Finset.exists_max_image (qubitPoolSet (evenSpin n)) (fun Q => |est Q|) hne)
    obtain ⟨jl, hjl⟩ := exists_ge_div_three_of_forall_eta
        (fun jl : Fin (hardR n) × Fin (hardR n) => P.expectedCopies (ρFam (some jl))) LB fun η hη => by
      have hsucc_vec : ∀ a : Option (Fin (hardR n) × Fin (hardR n)),
          1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply (ρFam a))
            {est | ∀ q : {Q : PauliString n // Q ∈ qubitPoolSet (evenSpin n)}, |est q.1 - H.grad (ρFam a) q.1| ≤ ε / 2} :=
        fun a => (hsucc (ρFam a)).trans (by
          unfold MeasurableAdaptiveProtocol.eventProb
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω ⟨h1, h2⟩ => ⟨h1, fun q => h2 q.1 q.2⟩))
      let gRestr : (PauliString n → ℝ) → ({Q : PauliString n // Q ∈ qubitPoolSet (evenSpin n)} → ℝ) :=
        fun est q => est q.1
      have hgRestr : Measurable gRestr := measurable_pi_iff.mpr fun q => measurable_pi_apply q.1
      let P_r := P.mapOut gRestr hgRestr
      have hprops_r := fun a => P.mapOut_props gRestr hgRestr (AdaptiveBatchProtocol.iidSupply (ρFam a))
      obtain ⟨Q_r, hQr_acc, hQr_cop⟩ := lift_finite_pi_lb P_r ρFam
        (fun a q => H.grad (ρFam a) q.1) (ε := ε / 2) hδ0 (by linarith only [hδ1])
        (fun a => (hprops_r a).2.1.mpr (hterm (ρFam a)))
        (fun a => (hprops_r a).2.2.1.mpr (hfin (ρFam a)))
        (fun a => by rw [(hprops_r a).2.2.2.2.2]; exact hsucc_vec a) hη
      let pickFromSub : ({Q : PauliString n // Q ∈ qubitPoolSet (evenSpin n)} → ℝ) → PauliString n :=
        fun est => pickMax (fun Q => if hQ : Q ∈ qubitPoolSet (evenSpin n) then est ⟨Q, hQ⟩ else 0)
      let Q_sel := protocolMapOut pickFromSub Q_r
      have hsel_acc : ∀ a : Option (Fin (hardR n) × Fin (hardR n)),
          1 - δ ≤ @probEvent _ _ (Q_sel.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam a)))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = targ a) (Classical.decPred _) := fun a => by
        have hmap := @protocolMapOut_event_and_copies _ _ _ _ _ B pickFromSub Q_r (ρFam a)
          (fun out => out = targ a) (Classical.decPred _)
        change 1 - δ ≤ @protocolEventProb _ _ _ _ B Q_sel (ρFam a) (fun out => out = targ a) (Classical.decPred _)
        rw [hmap.1]
        refine (hQr_acc a).trans (@probEvent_mono _ _ (Q_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply (ρFam a)))
          (fun τ => ∀ q : {Q : PauliString n // Q ∈ qubitPoolSet (evenSpin n)},
            |AdaptiveBatchProtocol.transcriptOut τ q - H.grad (ρFam a) q.1| ≤ ε / 2)
          (fun τ => pickFromSub (AdaptiveBatchProtocol.transcriptOut τ) = targ a)
          (Classical.decPred _) (Classical.decPred _) fun τ hok => ?_)
        let estFull : PauliString n → ℝ := fun Q =>
          if hQ : Q ∈ qubitPoolSet (evenSpin n) then AdaptiveBatchProtocol.transcriptOut τ ⟨Q, hQ⟩ else 0
        have hspec := Classical.choose_spec (Finset.exists_max_image (qubitPoolSet (evenSpin n)) (fun Q => |estFull Q|) hne)
        have hopt : ∀ Q ∈ qubitPoolSet (evenSpin n), |H.grad (ρFam a) Q| ≤ |H.grad (ρFam a) (pickMax estFull)| + ε := by
          intro Q hQ
          have hmax := hspec.2 Q hQ
          have h1 := abs_sub_abs_le_abs_sub (H.grad (ρFam a) Q) (estFull Q)
          have h2 := abs_sub_abs_le_abs_sub (estFull (pickMax estFull)) (H.grad (ρFam a) (pickMax estFull))
          have he1 : |H.grad (ρFam a) Q - estFull Q| ≤ ε / 2 := by
            rw [abs_sub_comm]; simpa [estFull, hQ] using hok ⟨Q, hQ⟩
          have he2 : |estFull (pickMax estFull) - H.grad (ρFam a) (pickMax estFull)| ≤ ε / 2 := by
            have hval : estFull (pickMax estFull) =
                AdaptiveBatchProtocol.transcriptOut τ ⟨pickMax estFull, hspec.1⟩ := by
              change (if hQ : pickMax estFull ∈ qubitPoolSet (evenSpin n) then
                AdaptiveBatchProtocol.transcriptOut τ ⟨pickMax estFull, hQ⟩ else 0) = _
              split_ifs with hQ
              · rfl
              · exact absurd hspec.1 hQ
            rw [hval]; exact hok ⟨pickMax estFull, hspec.1⟩
          linarith only [hmax, h1, h2, he1, he2]
        cases a with
        | none => exact hardRef_selection_unique hn hlamH hε hL hspec.1 hopt
        | some jl => exact hardAlt_selection_unique hn hlamH hε hL jl.1 jl.2 hspec.1 hopt
      obtain ⟨jl, hjl⟩ := qubit_pool_sel_finite_lb hn hlamH hε hL hδ0 hδ1 B Q_sel
        (hsel_acc none) (fun j l => hsel_acc (some (j, l)))
      have hcop_eq : Q_sel.expectedCopies (ρFam (some jl)) = Q_r.expectedCopies (ρFam (some jl)) :=
        (@protocolMapOut_event_and_copies _ _ _ _ _ B pickFromSub Q_r (ρFam (some jl)) (fun _ => True) (Classical.decPred _)).2
      have hcop_P : Q_r.expectedCopies (ρFam (some jl)) ≤ 3 * (P.expectedCopies (ρFam (some jl)) + η) := by
        refine (hQr_cop (some jl)).trans_eq ?_
        change 3 * (P_r.expectedCopiesSupply (AdaptiveBatchProtocol.iidSupply (ρFam (some jl))) + η) = _
        rw [(hprops_r (some jl)).2.2.2.2.1]; rfl
      exact ⟨jl, hjl.trans (hcop_eq.le.trans hcop_P)⟩
    exact ⟨ρFam (some jl), by rwa [hLB_div]⟩

end FermionicAndQubitPoolMeasurable

end WUP.LowerBounds
