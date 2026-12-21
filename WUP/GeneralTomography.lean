/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography:
Top-level unconditional module closing Appendix H and Main Theorem 2 of
*What Uncertainty Protects* with ZERO engine-oracle premises:
- Section 1: Generic state-independent `FeedbackProtocol` -> `AdaptiveBatchProtocol ... 1`
  compiler (`protoCoinFlip`, `prodClassicalPOVM`, `StateIndepFeedbackSpec.toBatchProto`).
- Section 2: Concrete `freshL2EngineSpec_of_feedbackInfo : FreshL2EngineSpec` directly from
  `WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe` + Naimark dilation (`mkQuantumTestOfRD`)
  + 1-copy weak-measurement POVM (`weakMeas1CopyPOVM`).
- Section 3: Concrete `hashedFeedbackRateSpec_of_feedbackInfo : HashedFeedbackRateSpec` directly
  from `WUP.FeedbackInfo.prop_feedback_rates_general` + `WUP.WeakMeasurement.CountSketch`
  (`hashed_readout_and_field`, `hashed_slot_prediction_and_subgaussian`,
  `hashed_dimension_holevo_bound`, Option (i) when `L = 1` and Option (ii) Holevo when `L > 1`)
  + 1-copy sequential CountSketch POVM (`multiSlotPOVM`).
- Section 4: Unconditional Appendix H & Main Theorem 2 headlines (ZERO engine-oracle premises!):
  - `prop_single_pass_peeling_ideal` & `prop_single_pass_peeling` (Prop. H.3)
  - `lem_shared_qsvt_compile` (Lemma H.5)
  - `thm_probe_space_ideal` & `thm_probe_space` (Theorem H.8)
  - `thm_main_general_ideal` (100% unconditional) & `thm_main_general_compiled` (Main Theorem 2)
- Section 5: Finite-seed discretization (`discretize_seeded_protocol`) & exact unseeded
  witnesses (`thm_general_tomo_oracle_witness`, `thm_general_tomo_compiled_oracle_witness`)
  matching `WUP.ADAPTGradients.Extensions`'s `GeneralTomoOracle` & `GeneralTomoCompiledOracle`.
-/

import WUP.Foundations
import WUP.WeakMeasurement.Core
import WUP.WeakMeasurement.CountSketch
import WUP.WeakMeasurement.RetainedBatch
import WUP.BlockEncoding
import WUP.FeedbackInfo
import WUP.GeneralTomography.GatesCore
import WUP.GeneralTomography.Core
import WUP.GeneralTomography.Peeling
import WUP.GeneralTomography.CompileSpace
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Compactness.Compact

set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section

/-! ## Section 1: 0-Copy Coin Flip & Generic `FeedbackProtocol` -> `AdaptiveBatchProtocol` Compiler -/

section GenericProtocolCompiler

/-- 0-copy POVM on `Fin 0 → d` realizing any finite classical distribution `μ : ProbDistribution ι`
    with exact Born-rule probabilities for EVERY input state `ρ` and 0 consumed copies! -/
def classicalCoinPOVM {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (μ : ProbDistribution ι) : POVM ι (Fin 0 → d) where
  mats i := (μ i : ℝ) • (1 : HermitianMat (Fin 0 → d) ℂ)
  nonneg i := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.mat_one]
    exact Matrix.PosSemidef.one.smul (by exact_mod_cast prob_nonneg μ i)
  normalized := by
    rw [← Finset.sum_smul]
    have h1 : (∑ i : ι, (μ i : ℝ)) = 1 := μ.normalized
    rw [h1, one_smul]

lemma classicalCoinPOVM_measure {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (μ : ProbDistribution ι) (σ : MState (Fin 0 → d)) :
    (classicalCoinPOVM (d := d) μ).measure σ = μ := by
  ext i
  change Complex.re (((μ i : ℝ) • (1 : HermitianMat (Fin 0 → d) ℂ)).mat * σ.m).trace = (μ i : ℝ)
  rw [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  have htr : σ.m.trace.re = 1 := σ.tr
  rw [htr, mul_one]

private lemma probConst_unit_apply (x : PUnit) :
    (ProbDistribution.constant PUnit.unit x : ℝ) = 1 := by
  simp [ProbDistribution.constant]

/-- Genuine 0-copy `AdaptiveBatchProtocol` drawing an outcome from any finite classical distribution
    `μ : ProbDistribution ι` (consuming `0` copies on every transcript!). -/
def protoCoinFlip {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {B : ℕ} (μ : ProbDistribution ι) : AdaptiveBatchProtocol d ι B :=
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  .step 0 (Nat.zero_le B) (Fintype.card ι) Fintype.card_pos
    (reindexPOVM e (classicalCoinPOVM (d := d) μ))
    (fun j => .halt (e j))

lemma transcriptCopies_protoCoinFlip {d ι : Type} [Fintype d] [DecidableEq d]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {B : ℕ} (μ : ProbDistribution ι)
    (tr : AdaptiveBatchProtocol.Transcript (protoCoinFlip (d := d) (B := B) μ)) :
    AdaptiveBatchProtocol.transcriptCopies tr = 0 := by
  rcases tr with ⟨j, ⟨⟩⟩
  rfl

lemma outputLaw_protoCoinFlip {d ι : Type} [Fintype d] [DecidableEq d]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {B : ℕ} (μ : ProbDistribution ι)
    (s : AdaptiveBatchProtocol.BatchSupply d B) :
    AdaptiveBatchProtocol.outputLaw (protoCoinFlip (d := d) (B := B) μ) s = μ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  ext x
  have h1 : (AdaptiveBatchProtocol.outputLaw (protoCoinFlip (d := d) (B := B) μ) s x : ℝ) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw (protoCoinFlip (d := d) (B := B) μ) s)
        (fun tr => if AdaptiveBatchProtocol.transcriptOut tr = x then (1 : ℝ) else 0) := by
    unfold AdaptiveBatchProtocol.outputLaw probMap probExpect
    change ∑ tr ∈ Finset.univ.filter (fun tr => AdaptiveBatchProtocol.transcriptOut tr = x),
      (AdaptiveBatchProtocol.transcriptLaw (protoCoinFlip (d := d) (B := B) μ) s tr : ℝ) = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun tr _ => by split_ifs with h <;> simp [h]
  rw [h1]
  unfold probExpect
  change ∑ tr : AdaptiveBatchProtocol.Transcript (.step 0 (Nat.zero_le B) (Fintype.card ι) Fintype.card_pos
        (reindexPOVM e (classicalCoinPOVM (d := d) μ)) (fun j => .halt (e j))), _ = _
  rw [AdaptiveBatchProtocol.sum_transcript_step]
  have hinner : ∀ j : Fin (Fintype.card ι),
      ∑ t : AdaptiveBatchProtocol.Transcript (.halt (e j) : AdaptiveBatchProtocol d ι B),
        (((reindexPOVM e (classicalCoinPOVM (d := d) μ)).measure (s 0 (Nat.zero_le B)) j : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (.halt (e j) : AdaptiveBatchProtocol d ι B) s t : ℝ)) *
          (if e j = x then (1 : ℝ) else 0) =
      if j = e.symm x then (μ x : ℝ) else 0 := fun j => by
    change ∑ t : PUnit,
      (((reindexPOVM e (classicalCoinPOVM (d := d) μ)).measure (s 0 (Nat.zero_le B)) j : ℝ) *
        (ProbDistribution.constant PUnit.unit t : ℝ)) *
        (if e j = x then (1 : ℝ) else 0) = _
    rw [Fintype.sum_unique, probConst_unit_apply, mul_one, reindexPOVM_measure, classicalCoinPOVM_measure]
    by_cases hj : j = e.symm x
    · subst hj; simp
    · have hne : e j ≠ x := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
      simp [hj, hne]
  have hsum_eq : ∑ j : Fin (Fintype.card ι),
      ∑ t : AdaptiveBatchProtocol.Transcript (.halt (e j) : AdaptiveBatchProtocol d ι B),
        (((reindexPOVM e (classicalCoinPOVM (d := d) μ)).measure (s 0 (Nat.zero_le B)) j : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (.halt (e j) : AdaptiveBatchProtocol d ι B) s t : ℝ)) *
          (if e j = x then (1 : ℝ) else 0) =
      ∑ j : Fin (Fintype.card ι), if j = e.symm x then (μ x : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ => hinner j
  change ∑ j : Fin (Fintype.card ι),
      ∑ t : AdaptiveBatchProtocol.Transcript (.halt (e j) : AdaptiveBatchProtocol d ι B),
        (((reindexPOVM e (classicalCoinPOVM (d := d) μ)).measure (s 0 (Nat.zero_le B)) j : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (.halt (e j) : AdaptiveBatchProtocol d ι B) s t : ℝ)) *
          (if e j = x then (1 : ℝ) else 0) = (μ x : ℝ)
  rw [hsum_eq, Finset.sum_ite_eq' Finset.univ (e.symm x)]
  simp

/-- Product of a quantum POVM `Λ : POVM α d` with an independent finite classical draw
    `ν : ProbDistribution β` on the SAME single copy of `d`. -/
def prodClassicalPOVM {α β d : Type} [Fintype α] [Fintype β] [Fintype d] [DecidableEq d]
    (Λ : POVM α d) (ν : ProbDistribution β) : POVM (α × β) d where
  mats p := (ν p.2 : ℝ) • Λ.mats p.1
  nonneg p := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
    exact (HermitianMat.zero_le_iff.mp (Λ.nonneg p.1)).smul (by exact_mod_cast prob_nonneg ν p.2)
  normalized := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : α, (∑ b : β, (ν b : ℝ) • Λ.mats a) = Λ.mats a := fun a => by
      rw [← Finset.sum_smul, ν.normalized, one_smul]
    simp_rw [hinner]
    exact Λ.normalized

lemma prodClassicalPOVM_measure {α β d : Type} [Fintype α] [Fintype β] [Fintype d] [DecidableEq d]
    (Λ : POVM α d) (ν : ProbDistribution β) (ρ : MState d) (p : α × β) :
    ((prodClassicalPOVM Λ ν).measure ρ p : ℝ) = (Λ.measure ρ p.1 : ℝ) * (ν p.2 : ℝ) := by
  change Complex.re (((ν p.2 : ℝ) • Λ.mats p.1).mat * ρ.m).trace =
    Complex.re ((Λ.mats p.1).mat * ρ.m).trace * (ν p.2 : ℝ)
  rw [HermitianMat.mat_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul, mul_comm]

/-- Pullback of a 1-copy POVM `Λ : POVM ι d` onto `Fin 1 → d` via `Equiv.funUnique (Fin 1) d`. -/
def singleCopyPOVM {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]
    (Λ : POVM ι d) : POVM ι (Fin 1 → d) :=
  pullbackPOVM_equiv (Equiv.funUnique (Fin 1) d) Λ

lemma singleCopyPOVM_measure {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]
    (Λ : POVM ι d) (ρ : MState d) :
    (singleCopyPOVM Λ).measure (ρ ⊗ᴹ^ 1) = Λ.measure ρ := by
  refine pullbackPOVM_equiv_measure (Equiv.funUnique (Fin 1) d) Λ (ρ ⊗ᴹ^ 1) ρ fun x y => ?_
  change (∏ i : Fin 1, ρ.m (x i) (y i)) = ρ.m (x 0) (y 0)
  simp

/-- Structural erasure from `Transcript (protoMapOut g P)` back to `Transcript P`. -/
def transcriptOfMapOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : Out₁ → Out₂) :
    {P : AdaptiveBatchProtocol d Out₁ B} →
    AdaptiveBatchProtocol.Transcript (protoMapOut g P) → AdaptiveBatchProtocol.Transcript P
  | .halt _, ⟨⟩ => ⟨⟩
  | .step _ _ _ _ _ _, ⟨y, t⟩ => ⟨y, transcriptOfMapOut g t⟩

lemma transcriptOut_eq_map_transcriptOfMapOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : Out₁ → Out₂) :
    ∀ {P : AdaptiveBatchProtocol d Out₁ B}
      (tr : AdaptiveBatchProtocol.Transcript (protoMapOut g P)),
      AdaptiveBatchProtocol.transcriptOut tr =
        g (AdaptiveBatchProtocol.transcriptOut (transcriptOfMapOut g tr))
  | .halt _, ⟨⟩ => rfl
  | .step _ _ _ _ _ _, ⟨_, t⟩ => transcriptOut_eq_map_transcriptOfMapOut g t

lemma probExpect_transcriptLaw_protoMapOut_raw {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : Out₁ → Out₂) :
    ∀ (P : AdaptiveBatchProtocol d Out₁ B) (s : AdaptiveBatchProtocol.BatchSupply d B)
      (h : AdaptiveBatchProtocol.Transcript P → ℝ),
      probExpect (AdaptiveBatchProtocol.transcriptLaw (protoMapOut g P) s)
        (fun tr => h (transcriptOfMapOut g tr)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P s) h
  | .halt _, s, h => rfl
  | .step k hk m hm Λ next, s, h => by
      unfold probExpect
      change ∑ tr : AdaptiveBatchProtocol.Transcript (.step k hk m hm Λ (fun y => protoMapOut g (next y))), _ = _
      rw [AdaptiveBatchProtocol.sum_transcript_step, AdaptiveBatchProtocol.sum_transcript_step]
      refine Finset.sum_congr rfl fun y _ => ?_
      have ih := probExpect_transcriptLaw_protoMapOut_raw g (next y) s (fun t => h ⟨y, t⟩)
      unfold probExpect at ih
      calc ∑ t : AdaptiveBatchProtocol.Transcript (protoMapOut g (next y)),
              ((Λ.measure (s k hk) y : ℝ) *
                (AdaptiveBatchProtocol.transcriptLaw (protoMapOut g (next y)) s t : ℝ)) *
                h ⟨y, transcriptOfMapOut g t⟩
          = (Λ.measure (s k hk) y : ℝ) *
              ∑ t : AdaptiveBatchProtocol.Transcript (protoMapOut g (next y)),
                (AdaptiveBatchProtocol.transcriptLaw (protoMapOut g (next y)) s t : ℝ) *
                  h ⟨y, transcriptOfMapOut g t⟩ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = (Λ.measure (s k hk) y : ℝ) *
              ∑ t : AdaptiveBatchProtocol.Transcript (next y),
                (AdaptiveBatchProtocol.transcriptLaw (next y) s t : ℝ) * h ⟨y, t⟩ := by rw [ih]
        _ = ∑ t : AdaptiveBatchProtocol.Transcript (next y),
              ((Λ.measure (s k hk) y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y) s t : ℝ)) *
                h ⟨y, t⟩ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

lemma probEvent_transcriptLaw_protoMapOut_raw {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : Out₁ → Out₂) (P : AdaptiveBatchProtocol d Out₁ B) (s : AdaptiveBatchProtocol.BatchSupply d B)
    (Pred : AdaptiveBatchProtocol.Transcript P → Prop) [DecidablePred Pred] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protoMapOut g P) s)
      (fun tr => Pred (transcriptOfMapOut g tr)) =
    probEvent (AdaptiveBatchProtocol.transcriptLaw P s) Pred := by
  rw [probEvent_eq_expect, probEvent_eq_expect]
  exact probExpect_transcriptLaw_protoMapOut_raw g P s (fun tr => if Pred tr then (1 : ℝ) else 0)

/-- State-independent specification of a Protocol C.2 feedback engine whose every shot is a
    genuine 1-copy POVM on `d` (depending ONLY on past readings, NEVER on the unknown state `ω`). -/
structure StateIndepFeedbackSpec (d : Type) [Fintype d] [DecidableEq d] (r g M B : ℕ) (γ : ℝ) where
  N_cnt : ℕ → Fin M → ℕ
  hN_cnt : ∀ k i, 0 < N_cnt k i
  M_cell : ℕ → Fin M → ℕ
  hM_cell : ∀ k i, 0 < M_cell k i
  u : Fin (g * WUP.InfoGain.rotStep r γ + 1) → ℝ
  hu_pos : ∀ k, 0 < u k
  d_mult : Fin (g * WUP.InfoGain.rotStep r γ + 1) → Fin M → ℝ
  hd_mult_pos : ∀ j : Fin (g * WUP.InfoGain.rotStep r γ + 1), 0 < j.val → ∀ i, d_mult j i = 1
  hd_mult_bound : ∀ k i, |d_mult k i| ≤ 2
  RawOut : ℕ → Type
  instFintypeRaw : ∀ k, Fintype (RawOut k)
  instDecEqRaw : ∀ k, DecidableEq (RawOut k)
  instNonemptyRaw : ∀ k, Nonempty (RawOut k)
  shotPOVM : ∀ k : Fin (g * WUP.InfoGain.rotStep r γ + 1),
    (Fin k.val → Fin M → ℝ) → @POVM (RawOut k.val) d (instFintypeRaw k.val) _ _
  decode : ∀ k : ℕ, RawOut k → (Fin (∑ i : Fin M, N_cnt k i) → Bool)

attribute [instance] StateIndepFeedbackSpec.instFintypeRaw StateIndepFeedbackSpec.instDecEqRaw
  StateIndepFeedbackSpec.instNonemptyRaw

namespace StateIndepFeedbackSpec

variable {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}
variable (S : StateIndepFeedbackSpec d r g M B γ)

/-- Instantiate `S` on a state `ω : MState d` to obtain a `WUP.FeedbackInfo.FeedbackProtocol`. -/
def toFeedbackProtocol (ω : MState d) : WUP.FeedbackInfo.FeedbackProtocol r g M B γ where
  N_cnt := S.N_cnt
  hN_cnt := S.hN_cnt
  M_cell := S.M_cell
  hM_cell := S.hM_cell
  u := S.u
  hu_pos := S.hu_pos
  d_mult := S.d_mult
  hd_mult_pos := S.hd_mult_pos
  hd_mult_bound := S.hd_mult_bound
  shotLaw := fun k y_past => probMap (S.decode k.val) ((S.shotPOVM k y_past).measure ω)

abbrev S_shot (k : ℕ) : ℕ := ∑ i : Fin M, S.N_cnt k i

def B_nat (k : ℕ) : ℕ :=
  let _ := S
  if k = 0 then WUP.InfoGain.rotStep r γ * B else B

def shotEquiv (k : ℕ) : (Σ i : Fin M, Fin (S.N_cnt k i)) ≃ Fin (S.S_shot k) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])

def shotCoord (k : ℕ) (q : Fin (S.S_shot k)) : Fin M := ((S.shotEquiv k).symm q).1

def M_shot (k : ℕ) (q : Fin (S.S_shot k)) : ℕ := S.M_cell k (S.shotCoord k q)

lemma hM_shot (k : ℕ) (q : Fin (S.S_shot k)) : 0 < S.M_shot k q := S.hM_cell k (S.shotCoord k q)

abbrev CellType (k : ℕ) : Type := ∀ q : Fin (S.S_shot k), Fin (S.M_shot k q)

abbrev ShotVal (k : ℕ) : Type := ∀ q : Fin (S.S_shot k), Bool × Fin (S.M_shot k q)

abbrev StepOut (k : ℕ) : Type := Fin (S.B_nat k) → S.ShotVal k

/-- Uniform classical offset-cell distribution at step `k`. -/
def cellDist (k : ℕ) : ProbDistribution (S.CellType k) :=
  ProbDistribution.mk'
    (fun _ => ∏ q : Fin (S.S_shot k), (1 / (S.M_shot k q : ℝ)))
    (fun _ => Finset.prod_nonneg fun q _ => by positivity)
    (by
      rw [← Fintype.prod_sum (fun (q : Fin (S.S_shot k)) (_ : Fin (S.M_shot k q)) => (1 / (S.M_shot k q : ℝ)))]
      refine Finset.prod_eq_one fun q _ => ?_
      have hpos : (0 : ℝ) < (S.M_shot k q : ℝ) := Nat.cast_pos.mpr (S.hM_shot k q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hpos.ne'])

instance instNonemptyCellType (k : ℕ) : Nonempty (S.CellType k) :=
  ⟨fun q => ⟨0, S.hM_shot k q⟩⟩

/-- State-independent step readout matching `FeedbackProtocol.stepReadout`. -/
def stepReadout (k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) (out : S.StepOut k.val) (i : Fin M) : ℝ :=
  (S.d_mult k i / (2 * S.u k * (S.B_nat k.val : ℝ))) *
    ∑ l : Fin (S.B_nat k.val),
      (1 / Real.sqrt (S.N_cnt k.val i : ℝ)) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin (S.S_shot k.val) => S.shotCoord k.val q = i),
          (WUP.InfoGain.signVal (out l q).1 + WUP.InfoGain.cellMidpoint (S.M_shot k.val q) (out l q).2)

/-- State-independent past readings extractor matching `FeedbackProtocol.yPastOfPrefix`. -/
def yPastOfPrefix {k : ℕ} (hk : k ≤ g * WUP.InfoGain.rotStep r γ + 1)
    (h : WUP.FeedbackInfo.DepPrefix S.StepOut k) : Fin k → Fin M → ℝ :=
  fun j i => S.stepReadout ⟨j.val, by omega⟩ (WUP.FeedbackInfo.depGet j.val j.isLt h) i

/-- State-independent final estimator `hHat` matching `FeedbackProtocol.hHat`. -/
def hHat (u_star : ℝ)
    (h : WUP.FeedbackInfo.DepPrefix S.StepOut (g * WUP.InfoGain.rotStep r γ + 1))
    (i : Fin M) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (g * WUP.InfoGain.rotStep r γ + 1) => 0 < j.val),
    ((WUP.InfoGain.rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ /
      WUP.InfoGain.rotP r g γ ⟨g * WUP.InfoGain.rotStep r γ, Nat.lt_succ_self _⟩ ⟨g, Nat.lt_succ_self g⟩) /
      (2 * u_star * (B : ℝ))) *
      ∑ l : Fin (S.B_nat j.val),
        (1 / Real.sqrt (S.N_cnt j.val i : ℝ)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (S.S_shot j.val) => S.shotCoord j.val q = i),
            WUP.InfoGain.signVal (WUP.FeedbackInfo.depGet j.val j.isLt h l q).1

/-- Single 1-copy shot protocol at step `k` with past readings `y_past`. -/
def oneShotProto (k : Fin (g * WUP.InfoGain.rotStep r γ + 1))
    (y_past : Fin k.val → Fin M → ℝ) : AdaptiveBatchProtocol d (S.ShotVal k.val) 1 :=
  let Λ_prod : POVM (S.RawOut k.val × S.CellType k.val) d :=
    prodClassicalPOVM (S.shotPOVM k y_past) (S.cellDist k.val)
  let e : Fin (Fintype.card (S.RawOut k.val × S.CellType k.val)) ≃ S.RawOut k.val × S.CellType k.val :=
    (Fintype.equivFin _).symm
  haveI : Nonempty (S.RawOut k.val × S.CellType k.val) :=
    ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩
  .step 1 le_rfl (Fintype.card (S.RawOut k.val × S.CellType k.val)) Fintype.card_pos
    (singleCopyPOVM (reindexPOVM e Λ_prod))
    (fun j =>
      let p := e j
      .halt (fun q => (S.decode k.val p.1 q, p.2 q)))

lemma transcriptCopies_oneShotProto (k : Fin (g * WUP.InfoGain.rotStep r γ + 1))
    (y_past : Fin k.val → Fin M → ℝ)
    (tr : AdaptiveBatchProtocol.Transcript (S.oneShotProto k y_past)) :
    AdaptiveBatchProtocol.transcriptCopies tr = 1 := by
  rcases tr with ⟨j, ⟨⟩⟩
  rfl

lemma protocolLaw_oneShotProto (k : Fin (g * WUP.InfoGain.rotStep r γ + 1))
    (y_past : Fin k.val → Fin M → ℝ) (ω : MState d) :
    AdaptiveBatchProtocol.protocolLaw (S.oneShotProto k y_past) ω =
      (S.toFeedbackProtocol ω).oneShotDist k.val ((S.toFeedbackProtocol ω).shotLaw k y_past) := by
  let Λ_prod := prodClassicalPOVM (S.shotPOVM k y_past) (S.cellDist k.val)
  let e : Fin (Fintype.card (S.RawOut k.val × S.CellType k.val)) ≃ S.RawOut k.val × S.CellType k.val :=
    (Fintype.equivFin _).symm
  have : Nonempty (S.RawOut k.val × S.CellType k.val) :=
    ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩
  ext s
  have hL : (AdaptiveBatchProtocol.protocolLaw (S.oneShotProto k y_past) ω s : ℝ) =
      ∑ a : S.RawOut k.val, ∑ c : S.CellType k.val,
        (((S.shotPOVM k y_past).measure ω a : ℝ) * (S.cellDist k.val c : ℝ)) *
          if (fun q => (S.decode k.val a q, c q)) = s then (1 : ℝ) else 0 := by
    have hL0 : (AdaptiveBatchProtocol.protocolLaw (S.oneShotProto k y_past) ω s : ℝ) =
        ∑ j : Fin (Fintype.card (S.RawOut k.val × S.CellType k.val)),
          ((singleCopyPOVM (reindexPOVM e Λ_prod)).measure (ω ⊗ᴹ^ 1) j : ℝ) *
            if (fun q => (S.decode k.val (e j).1 q, (e j).2 q)) = s then (1 : ℝ) else 0 := by
      change (probMap AdaptiveBatchProtocol.transcriptOut
          (AdaptiveBatchProtocol.transcriptLaw (S.oneShotProto k y_past) (AdaptiveBatchProtocol.iidSupply ω)) s : ℝ) = _
      rw [probMap_apply]
      have hfilt : ∑ tr ∈ Finset.univ.filter (fun tr => AdaptiveBatchProtocol.transcriptOut tr = s),
            (AdaptiveBatchProtocol.transcriptLaw (S.oneShotProto k y_past) (AdaptiveBatchProtocol.iidSupply ω) tr : ℝ) =
          ∑ tr : AdaptiveBatchProtocol.Transcript (S.oneShotProto k y_past),
            (AdaptiveBatchProtocol.transcriptLaw (S.oneShotProto k y_past) (AdaptiveBatchProtocol.iidSupply ω) tr : ℝ) *
              if AdaptiveBatchProtocol.transcriptOut tr = s then (1 : ℝ) else 0 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun tr _ => by split_ifs <;> simp
      rw [hfilt]
      change ∑ tr : AdaptiveBatchProtocol.Transcript (.step 1 le_rfl _ Fintype.card_pos
            (singleCopyPOVM (reindexPOVM e Λ_prod)) _), _ = _
      rw [AdaptiveBatchProtocol.sum_transcript_step]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ∑ t : PUnit,
        (((singleCopyPOVM (reindexPOVM e Λ_prod)).measure (ω ⊗ᴹ^ 1) j : ℝ) *
          (ProbDistribution.constant PUnit.unit t : ℝ)) *
          (if (fun q => (S.decode k.val (e j).1 q, (e j).2 q)) = s then (1 : ℝ) else 0) = _
      rw [Fintype.sum_unique, probConst_unit_apply, mul_one]
    rw [hL0]
    simp_rw [singleCopyPOVM_measure, reindexPOVM_measure]
    dsimp only [Λ_prod]
    simp_rw [prodClassicalPOVM_measure]
    rw [Equiv.sum_comp e (fun p : S.RawOut k.val × S.CellType k.val =>
        (((S.shotPOVM k y_past).measure ω p.1 : ℝ) * (S.cellDist k.val p.2 : ℝ)) *
          if (fun q => (S.decode k.val p.1 q, p.2 q)) = s then (1 : ℝ) else 0)]
    rw [Fintype.sum_prod_type]
  rw [hL]
  have hinner : ∀ a : S.RawOut k.val,
      ∑ c : S.CellType k.val,
        (((S.shotPOVM k y_past).measure ω a : ℝ) * (S.cellDist k.val c : ℝ)) *
          (if (fun q => (S.decode k.val a q, c q)) = s then (1 : ℝ) else 0) =
      (((S.shotPOVM k y_past).measure ω a : ℝ) *
        (if S.decode k.val a = (fun q => (s q).1) then (1 : ℝ) else 0)) *
        (∏ q : Fin (S.S_shot k.val), (1 / (S.M_shot k.val q : ℝ))) := fun a => by
    rw [Finset.sum_eq_single (fun q => (s q).2)]
    · have hiff : (fun q => (S.decode k.val a q, (s q).2)) = s ↔ S.decode k.val a = fun q => (s q).1 := by
        constructor
        · intro h; funext q; exact congrArg Prod.fst (congrFun h q)
        · intro h; funext q; exact Prod.ext (congrFun h q) rfl
      simp only [hiff]
      change (((S.shotPOVM k y_past).measure ω a : ℝ) *
          (∏ q : Fin (S.S_shot k.val), (1 / (S.M_shot k.val q : ℝ)))) * _ = _
      ring
    · intro c _ hc
      have hne : (fun q => (S.decode k.val a q, c q)) ≠ s := fun h =>
        hc (funext fun q => congrArg Prod.snd (congrFun h q))
      simp [hne]
    · simp
  simp_rw [hinner, ← Finset.sum_mul]
  change (∑ a : S.RawOut k.val, ((S.shotPOVM k y_past).measure ω a : ℝ) *
        if S.decode k.val a = fun q => (s q).1 then (1 : ℝ) else 0) * _ =
      (probMap (S.decode k.val) ((S.shotPOVM k y_past).measure ω) (fun q => (s q).1) : ℝ) * _
  congr 1
  rw [probMap_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

/-- Independent `n`-fold repetition of a 1-copy protocol, outputting `Fin n → Out`. -/
def repeatProto {Out : Type} : (n : ℕ) → AdaptiveBatchProtocol d Out 1 → AdaptiveBatchProtocol d (Fin n → Out) 1
  | 0, _ => .halt Fin.elim0
  | n + 1, P =>
      protoBind (repeatProto n P) fun prev =>
        protoMapOut (fun last => Fin.snoc (α := fun _ => Out) prev last) P

private lemma transcript_nonempty {Out : Type} :
    ∀ P : AdaptiveBatchProtocol d Out 1, Nonempty (AdaptiveBatchProtocol.Transcript P)
  | .halt _ => ⟨PUnit.unit⟩
  | .step _ _ _ hm _ next =>
      let ⟨t⟩ := transcript_nonempty (next ⟨0, hm⟩)
      ⟨⟨⟨0, hm⟩, t⟩⟩

private lemma transcriptCopies_protoBind_eq {Out₁ Out₂ : Type} :
    ∀ (A : AdaptiveBatchProtocol d Out₁ 1) (F : Out₁ → AdaptiveBatchProtocol d Out₂ 1) (c₁ c₂ : ℕ),
      (∀ t, AdaptiveBatchProtocol.transcriptCopies (P := A) t = c₁) →
      (∀ o t, AdaptiveBatchProtocol.transcriptCopies (P := F o) t = c₂) →
      ∀ t, AdaptiveBatchProtocol.transcriptCopies (P := protoBind A F) t = c₁ + c₂
  | .halt o, F, c₁, c₂, hA, hF, t => by
      have hc1 : c₁ = 0 := (hA PUnit.unit).symm
      subst hc1
      change AdaptiveBatchProtocol.transcriptCopies (P := F o) t = 0 + c₂
      rw [zero_add]; exact hF o t
  | .step k hk m hm Λ next, F, c₁, c₂, hA, hF, ⟨y, t⟩ => by
      have hkc : k ≤ c₁ := by
        obtain ⟨t₀⟩ := transcript_nonempty (next y)
        have h := hA ⟨y, t₀⟩
        change k + _ = c₁ at h; omega
      have hnext : ∀ t', AdaptiveBatchProtocol.transcriptCopies (P := next y) t' = c₁ - k := fun t' => by
        have h := hA ⟨y, t'⟩; change k + _ = c₁ at h; omega
      have hrec := transcriptCopies_protoBind_eq (next y) F (c₁ - k) c₂ hnext hF t
      change k + AdaptiveBatchProtocol.transcriptCopies t = c₁ + c₂
      rw [hrec]; omega

private lemma transcriptCopies_protoMapOut_eq {Out₁ Out₂ : Type} (g : Out₁ → Out₂) :
    ∀ (A : AdaptiveBatchProtocol d Out₁ 1) (c : ℕ),
      (∀ t, AdaptiveBatchProtocol.transcriptCopies (P := A) t = c) →
      ∀ t, AdaptiveBatchProtocol.transcriptCopies (P := protoMapOut g A) t = c
  | .halt _, c, hA, ⟨⟩ => hA PUnit.unit
  | .step k hk m hm Λ next, c, hA, ⟨y, t⟩ => by
      have hkc : k ≤ c := by
        have h := hA ⟨y, transcriptOfMapOut g t⟩; change k + _ = c at h; omega
      have hnext : ∀ t', AdaptiveBatchProtocol.transcriptCopies (P := next y) t' = c - k := fun t' => by
        have h := hA ⟨y, t'⟩; change k + _ = c at h; omega
      have hrec := transcriptCopies_protoMapOut_eq g (next y) (c - k) hnext t
      change k + AdaptiveBatchProtocol.transcriptCopies t = c
      rw [hrec]; omega

lemma transcriptCopies_repeatProto {Out : Type} (P : AdaptiveBatchProtocol d Out 1)
    (h1 : ∀ tr : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies tr = 1) :
    ∀ (n : ℕ) (tr : AdaptiveBatchProtocol.Transcript (repeatProto n P)),
      AdaptiveBatchProtocol.transcriptCopies tr = n
  | 0, ⟨⟩ => rfl
  | n + 1, tr =>
      transcriptCopies_protoBind_eq (repeatProto n P)
        (fun prev => protoMapOut (fun last => Fin.snoc (α := fun _ => Out) prev last) P) n 1
        (transcriptCopies_repeatProto P h1 n)
        (fun _ => transcriptCopies_protoMapOut_eq _ P 1 h1) tr

lemma protocolLaw_repeatProto {Out : Type} [Fintype Out] [DecidableEq Out]
    (P : AdaptiveBatchProtocol d Out 1) (ω : MState d) :
    ∀ n : ℕ, AdaptiveBatchProtocol.protocolLaw (repeatProto n P) ω =
      probProdPi (fun _ : Fin n => AdaptiveBatchProtocol.protocolLaw P ω)
  | 0 => by
      ext f
      have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hf
      change (probMap (fun _ : PUnit => (Fin.elim0 : Fin 0 → Out)) (ProbDistribution.constant PUnit.unit) Fin.elim0 : ℝ) = _
      rw [probMap_apply, probProdPi_apply]
      simp
  | n + 1 => by
      change AdaptiveBatchProtocol.outputLaw
          (protoBind (repeatProto n P) (fun prev => protoMapOut (fun last => Fin.snoc (α := fun _ => Out) prev last) P))
          (AdaptiveBatchProtocol.iidSupply ω) = _
      rw [outputLaw_protoBind]
      have ih := protocolLaw_repeatProto P ω n
      change probMap Prod.snd (probBind (AdaptiveBatchProtocol.protocolLaw (repeatProto n P) ω)
          (fun prev => AdaptiveBatchProtocol.outputLaw (protoMapOut (fun last => Fin.snoc (α := fun _ => Out) prev last) P)
            (AdaptiveBatchProtocol.iidSupply ω))) = _
      rw [ih]
      ext x
      rw [probMap_apply, probProdPi_apply]
      have hfilter : Finset.univ.filter (fun p : (Fin n → Out) × (Fin (n + 1) → Out) => p.2 = x) =
          Finset.univ.image (fun prev : Fin n → Out => (prev, x)) := by
        ext ⟨prev, y⟩; simp [eq_comm]
      rw [hfilter, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
      have hterm : ∀ prev : Fin n → Out,
          (probBind (probProdPi (fun _ : Fin n => AdaptiveBatchProtocol.protocolLaw P ω))
            (fun prev' => AdaptiveBatchProtocol.outputLaw (protoMapOut (fun last => Fin.snoc (α := fun _ => Out) prev' last) P)
              (AdaptiveBatchProtocol.iidSupply ω)) (prev, x) : ℝ) =
          if prev = Fin.init x then
            (∏ i : Fin n, (AdaptiveBatchProtocol.protocolLaw P ω (x i.castSucc) : ℝ)) *
              (AdaptiveBatchProtocol.protocolLaw P ω (x (Fin.last n)) : ℝ)
          else 0 := fun prev => by
        rw [probBind_apply, outputLaw_protoMapOut, probMap_apply]
        by_cases hprev : prev = Fin.init x
        · subst hprev
          simp only [↓reduceIte, probProdPi_apply]
          congr 1
          have hfilt2 : Finset.univ.filter (fun last : Out => Fin.snoc (α := fun _ => Out) (Fin.init x) last = x) = {x (Fin.last n)} := by
            ext last; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro h; have := congrFun h (Fin.last n); simpa using this
            · intro h; subst h; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.init, Fin.snoc]
          rw [hfilt2, Finset.sum_singleton]; rfl
        · simp only [hprev, ↓reduceIte]
          have hfilt2 : Finset.univ.filter (fun last : Out => Fin.snoc (α := fun _ => Out) prev last = x) = ∅ := by
            ext last; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro h; apply hprev; funext i
            have := congrFun h i.castSucc
            simpa [Fin.snoc, Fin.init] using this
          rw [hfilt2, Finset.sum_empty, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ (Fin.init x)]
      simp [Fin.prod_univ_castSucc]

/-- Sequential prefix protocol running steps `0, 1, ..., t - 1` of `S`. -/
def prefixProto (S : StateIndepFeedbackSpec d r g M B γ) :
    (t : ℕ) → t ≤ g * WUP.InfoGain.rotStep r γ + 1 →
    AdaptiveBatchProtocol d (WUP.FeedbackInfo.DepPrefix S.StepOut t) 1
  | 0, _ => .halt PUnit.unit
  | t + 1, ht =>
      protoBind (prefixProto S t (Nat.le_of_succ_le ht)) fun h =>
        protoMapOut (fun out => (h, out))
          (repeatProto (S.B_nat t) (S.oneShotProto ⟨t, ht⟩ (S.yPastOfPrefix (Nat.le_of_succ_le ht) h)))

/-- Full state-independent Protocol C.2 `AdaptiveBatchProtocol` outputting the full step record. -/
def recordProto (S : StateIndepFeedbackSpec d r g M B γ) :
    AdaptiveBatchProtocol d (WUP.FeedbackInfo.DepPrefix S.StepOut (g * WUP.InfoGain.rotStep r γ + 1)) 1 :=
  prefixProto S (g * WUP.InfoGain.rotStep r γ + 1) le_rfl

/-- Exact copy-count lemma for `prefixProto`: every transcript uses `∑ k < t, B_nat k` copies. -/
lemma transcriptCopies_prefixProto (S : StateIndepFeedbackSpec d r g M B γ) :
    ∀ (t : ℕ) (ht : t ≤ g * WUP.InfoGain.rotStep r γ + 1)
      (tr : AdaptiveBatchProtocol.Transcript (prefixProto S t ht)),
      AdaptiveBatchProtocol.transcriptCopies tr = ∑ k ∈ Finset.range t, S.B_nat k
  | 0, _, ⟨⟩ => by simp [prefixProto, AdaptiveBatchProtocol.transcriptCopies]
  | t + 1, ht, tr => by
      rw [Finset.sum_range_succ]
      exact transcriptCopies_protoBind_eq (prefixProto S t (Nat.le_of_succ_le ht))
        (fun h => protoMapOut (fun out => (h, out))
          (repeatProto (S.B_nat t) (S.oneShotProto ⟨t, ht⟩ (S.yPastOfPrefix (Nat.le_of_succ_le ht) h))))
        (∑ k ∈ Finset.range t, S.B_nat k) (S.B_nat t)
        (transcriptCopies_prefixProto S t (Nat.le_of_succ_le ht))
        (fun h => transcriptCopies_protoMapOut_eq _ _ (S.B_nat t)
          (transcriptCopies_repeatProto _ (S.transcriptCopies_oneShotProto _ _) _)) tr

lemma transcriptCopies_recordProto (S : StateIndepFeedbackSpec d r g M B γ)
    (tr : AdaptiveBatchProtocol.Transcript S.recordProto) :
    AdaptiveBatchProtocol.transcriptCopies tr = (g + 1) * WUP.InfoGain.rotStep r γ * B := by
  have h1 := transcriptCopies_prefixProto S (g * WUP.InfoGain.rotStep r γ + 1) le_rfl tr
  change AdaptiveBatchProtocol.transcriptCopies tr = _ at h1
  rw [h1, Finset.sum_range_succ']
  have h0 : S.B_nat 0 = WUP.InfoGain.rotStep r γ * B := by simp [B_nat]
  have hpos : ∀ k, S.B_nat (k + 1) = B := fun k => by simp [B_nat]
  simp_rw [h0, hpos, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

private lemma outputLaw_protoBind_pair {d α β : Type} [Fintype d] [DecidableEq d]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {B : ℕ}
    (P : AdaptiveBatchProtocol d α B) (Q : α → AdaptiveBatchProtocol d β B)
    (s : AdaptiveBatchProtocol.BatchSupply d B) :
    AdaptiveBatchProtocol.outputLaw (protoBind P (fun a => protoMapOut (fun b => (a, b)) (Q a))) s =
      probBind (AdaptiveBatchProtocol.outputLaw P s) (fun a => AdaptiveBatchProtocol.outputLaw (Q a) s) := by
  classical
  rw [outputLaw_protoBind]
  ext ⟨a, b⟩
  rw [probMap_apply, probBind_apply]
  have hfilt : Finset.univ.filter (fun p : α × (α × β) => p.2 = (a, b)) =
      Finset.univ.image (fun a' : α => (a', (a, b))) := by
    ext ⟨a', q⟩; simp [eq_comm]
  rw [hfilt, Finset.sum_image (fun x _ y _ heq => congrArg Prod.fst heq)]
  have hterm : ∀ a' : α,
      (probBind (AdaptiveBatchProtocol.outputLaw P s)
        (fun a'' => AdaptiveBatchProtocol.outputLaw (protoMapOut (fun b' => (a'', b')) (Q a'')) s)
        (a', (a, b)) : ℝ) =
      if a' = a then (AdaptiveBatchProtocol.outputLaw P s a : ℝ) * (AdaptiveBatchProtocol.outputLaw (Q a) s b : ℝ) else 0 := fun a' => by
    rw [probBind_apply, outputLaw_protoMapOut, probMap_apply]
    by_cases ha : a' = a
    · rw [ha]; simp only [↓reduceIte]; congr 1
      have hf2 : Finset.univ.filter (fun b' : β => (a, b') = (a, b)) = {b} := by ext b'; simp
      rw [hf2, Finset.sum_singleton]
    · simp only [ha, ↓reduceIte]
      have hf2 : Finset.univ.filter (fun b' : β => (a', b') = (a, b)) = ∅ := by ext b'; simp [ha]
      rw [hf2, Finset.sum_empty, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ a]
  simp

lemma protocolLaw_prefixProto (S : StateIndepFeedbackSpec d r g M B γ) (ω : MState d) :
    ∀ (t : ℕ) (ht : t ≤ g * WUP.InfoGain.rotStep r γ + 1),
      AdaptiveBatchProtocol.protocolLaw (prefixProto S t ht) ω =
        WUP.FeedbackInfo.depPathLaw (S.toFeedbackProtocol ω).stepKernel t
  | 0, _ => by
      ext ⟨⟩
      change (probMap (fun _ : PUnit => PUnit.unit) (ProbDistribution.constant PUnit.unit) PUnit.unit : ℝ) =
        (ProbDistribution.constant PUnit.unit PUnit.unit : ℝ)
      rw [probMap_apply, probConst_unit_apply]
      simp
  | t + 1, ht => by
      have ih := protocolLaw_prefixProto S ω t (Nat.le_of_succ_le ht)
      have h1 := outputLaw_protoBind_pair (prefixProto S t (Nat.le_of_succ_le ht))
        (fun h => repeatProto (S.B_nat t) (S.oneShotProto ⟨t, ht⟩ (S.yPastOfPrefix (Nat.le_of_succ_le ht) h)))
        (AdaptiveBatchProtocol.iidSupply ω)
      have h2 : ∀ h : WUP.FeedbackInfo.DepPrefix S.StepOut t,
          AdaptiveBatchProtocol.outputLaw
            (repeatProto (S.B_nat t) (S.oneShotProto ⟨t, ht⟩ (S.yPastOfPrefix (Nat.le_of_succ_le ht) h)))
            (AdaptiveBatchProtocol.iidSupply ω) =
          (S.toFeedbackProtocol ω).stepKernel t h := fun h => by
        change AdaptiveBatchProtocol.protocolLaw _ ω = _
        rw [protocolLaw_repeatProto, S.protocolLaw_oneShotProto]
        unfold WUP.FeedbackInfo.FeedbackProtocol.stepKernel
        have hlt : t < g * WUP.InfoGain.rotStep r γ + 1 := ht
        simp only [hlt, ↓reduceDIte]; rfl
      refine h1.trans ?_
      change probBind (AdaptiveBatchProtocol.protocolLaw (prefixProto S t (Nat.le_of_succ_le ht)) ω) _ = _
      rw [ih]; congr 1; funext h; exact h2 h

lemma protocolLaw_recordProto (S : StateIndepFeedbackSpec d r g M B γ) (ω : MState d) :
    AdaptiveBatchProtocol.protocolLaw S.recordProto ω = (S.toFeedbackProtocol ω).stepLaw :=
  protocolLaw_prefixProto S ω _ le_rfl

/-- Estimator protocol outputting `Fin M → ℝ` via `protoMapOut (S.hHat u_star) S.recordProto`. -/
def estProto (S : StateIndepFeedbackSpec d r g M B γ) (u_star : ℝ) : AdaptiveBatchProtocol d (Fin M → ℝ) 1 :=
  protoMapOut (S.hHat u_star) S.recordProto

lemma transcriptCopies_estProto (S : StateIndepFeedbackSpec d r g M B γ) (u_star : ℝ)
    (tr : AdaptiveBatchProtocol.Transcript (S.estProto u_star)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ ((g + 1) * WUP.InfoGain.rotStep r γ * B : ℕ) :=
  transcriptCopies_protoMapOut_real_le (S.hHat u_star) S.recordProto
    (fun t => by exact_mod_cast (S.transcriptCopies_recordProto t).le) tr

/-- Extract the underlying Protocol C.2 step record from a transcript of `estProto`. -/
def recordOfTranscript (S : StateIndepFeedbackSpec d r g M B γ) (u_star : ℝ)
    (tr : AdaptiveBatchProtocol.Transcript (S.estProto u_star)) :
    WUP.FeedbackInfo.DepPrefix S.StepOut (g * WUP.InfoGain.rotStep r γ + 1) :=
  AdaptiveBatchProtocol.transcriptOut (transcriptOfMapOut (S.hHat u_star) tr)

lemma transcriptOut_estProto_eq (S : StateIndepFeedbackSpec d r g M B γ) (u_star : ℝ)
    (tr : AdaptiveBatchProtocol.Transcript (S.estProto u_star)) :
    AdaptiveBatchProtocol.transcriptOut tr = S.hHat u_star (S.recordOfTranscript u_star tr) :=
  transcriptOut_eq_map_transcriptOfMapOut (S.hHat u_star) tr

lemma probExpect_estProto_record (S : StateIndepFeedbackSpec d r g M B γ) (u_star : ℝ) (ω : MState d)
    (f : WUP.FeedbackInfo.DepPrefix S.StepOut (g * WUP.InfoGain.rotStep r γ + 1) → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (S.estProto u_star) (AdaptiveBatchProtocol.iidSupply ω))
      (fun tr => f (S.recordOfTranscript u_star tr)) =
    probExpect (S.toFeedbackProtocol ω).stepLaw f := by
  have h1 : probExpect (AdaptiveBatchProtocol.transcriptLaw (S.estProto u_star) (AdaptiveBatchProtocol.iidSupply ω))
        (fun tr => f (S.recordOfTranscript u_star tr)) =
      probExpect (AdaptiveBatchProtocol.protocolLaw S.recordProto ω) f := by
    change probExpect (AdaptiveBatchProtocol.transcriptLaw (protoMapOut (S.hHat u_star) S.recordProto)
        (AdaptiveBatchProtocol.iidSupply ω))
        (fun tr => f (AdaptiveBatchProtocol.transcriptOut (transcriptOfMapOut (S.hHat u_star) tr))) = _
    rw [probExpect_transcriptLaw_protoMapOut_raw (S.hHat u_star) S.recordProto (AdaptiveBatchProtocol.iidSupply ω)
      (fun tr => f (AdaptiveBatchProtocol.transcriptOut tr))]
    unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
    rw [probExpect_map]
  rw [h1]
  have hlaw := S.protocolLaw_recordProto ω
  exact congrArg (fun p => probExpect p f) hlaw

/-- Transport a step record from `S.StepOut` to any `P₂.StepOut` given `S.toFeedbackProtocol ω = P₂`
    (defined with symbolic `r, g` so downstream callers never trigger `whnf` on concrete `r, g`). -/
def castRec (S : StateIndepFeedbackSpec d r g M B γ) {ω : MState d}
    {P₂ : WUP.FeedbackInfo.FeedbackProtocol r g M B γ} (hP : S.toFeedbackProtocol ω = P₂)
    (rec : WUP.FeedbackInfo.DepPrefix S.StepOut (g * WUP.InfoGain.rotStep r γ + 1)) :
    WUP.FeedbackInfo.DepPrefix P₂.StepOut (g * WUP.InfoGain.rotStep r γ + 1) :=
  (congrArg (fun P => WUP.FeedbackInfo.DepPrefix P.StepOut (g * WUP.InfoGain.rotStep r γ + 1)) hP).mp rec

lemma yPastOf_castRec (S : StateIndepFeedbackSpec d r g M B γ) {ω : MState d}
    {P₂ : WUP.FeedbackInfo.FeedbackProtocol r g M B γ} (hP : S.toFeedbackProtocol ω = P₂)
    (rec : WUP.FeedbackInfo.DepPrefix S.StepOut (g * WUP.InfoGain.rotStep r γ + 1))
    (j k : Fin (g * WUP.InfoGain.rotStep r γ + 1)) (hk : k.val < j.val) (i : Fin M) :
    S.stepReadout k (WUP.FeedbackInfo.depGet k.val k.isLt rec) i =
      P₂.yPastOf (S.castRec hP rec) j ⟨k.val, hk⟩ i := by
  unfold castRec
  have hgen : ∀ (P₁ P₂ : WUP.FeedbackInfo.FeedbackProtocol r g M B γ) (heq : P₁ = P₂)
      (r₁ : WUP.FeedbackInfo.DepPrefix P₁.StepOut (g * WUP.InfoGain.rotStep r γ + 1)),
      P₁.yPastOf r₁ j ⟨k.val, hk⟩ i =
        P₂.yPastOf ((congrArg (fun P => WUP.FeedbackInfo.DepPrefix P.StepOut _) heq).mp r₁) j ⟨k.val, hk⟩ i := by
    rintro P₁ _ rfl r₁; rfl
  exact hgen (S.toFeedbackProtocol ω) P₂ hP rec

lemma hHat_castRec (S : StateIndepFeedbackSpec d r g M B γ) (u_star : ℝ) {ω : MState d}
    {P₂ : WUP.FeedbackInfo.FeedbackProtocol r g M B γ} (hP : S.toFeedbackProtocol ω = P₂)
    (rec : WUP.FeedbackInfo.DepPrefix S.StepOut (g * WUP.InfoGain.rotStep r γ + 1)) (i : Fin M) :
    S.hHat u_star rec i = P₂.hHat u_star (S.castRec hP rec) i := by
  unfold castRec
  have hgen : ∀ (P₁ P₂ : WUP.FeedbackInfo.FeedbackProtocol r g M B γ) (heq : P₁ = P₂)
      (r₁ : WUP.FeedbackInfo.DepPrefix P₁.StepOut (g * WUP.InfoGain.rotStep r γ + 1)),
      P₁.hHat u_star r₁ i =
        P₂.hHat u_star ((congrArg (fun P => WUP.FeedbackInfo.DepPrefix P.StepOut _) heq).mp r₁) i := by
    rintro P₁ _ rfl r₁; rfl
  exact hgen (S.toFeedbackProtocol ω) P₂ hP rec

lemma probExpect_estProto_record_eq (S : StateIndepFeedbackSpec d r g M B γ) (u_star : ℝ) (ω : MState d)
    {P₂ : WUP.FeedbackInfo.FeedbackProtocol r g M B γ} (hP : S.toFeedbackProtocol ω = P₂)
    (f₁ : WUP.FeedbackInfo.DepPrefix S.StepOut (g * WUP.InfoGain.rotStep r γ + 1) → ℝ)
    (f₂ : WUP.FeedbackInfo.DepPrefix P₂.StepOut (g * WUP.InfoGain.rotStep r γ + 1) → ℝ)
    (hf : ∀ rec, f₁ rec = f₂ (S.castRec hP rec)) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (S.estProto u_star) (AdaptiveBatchProtocol.iidSupply ω))
      (fun tr => f₁ (S.recordOfTranscript u_star tr)) =
    probExpect P₂.stepLaw f₂ := by
  rw [S.probExpect_estProto_record u_star ω f₁]
  have hgen : ∀ (P₁ P₂ : WUP.FeedbackInfo.FeedbackProtocol r g M B γ) (heq : P₁ = P₂)
      (g₁ : WUP.FeedbackInfo.DepPrefix P₁.StepOut (g * WUP.InfoGain.rotStep r γ + 1) → ℝ)
      (g₂ : WUP.FeedbackInfo.DepPrefix P₂.StepOut (g * WUP.InfoGain.rotStep r γ + 1) → ℝ),
      (∀ r₁, g₁ r₁ = g₂ ((congrArg (fun P => WUP.FeedbackInfo.DepPrefix P.StepOut _) heq).mp r₁)) →
      probExpect P₁.stepLaw g₁ = probExpect P₂.stepLaw g₂ := by
    rintro P₁ _ rfl g₁ g₂ hg; congr 1; funext r₁; exact hg r₁
  exact hgen (S.toFeedbackProtocol ω) P₂ hP f₁ f₂ hf

lemma probEvent_estProto_record_eq (S : StateIndepFeedbackSpec d r g M B γ) (u_star : ℝ) (ω : MState d)
    {P₂ : WUP.FeedbackInfo.FeedbackProtocol r g M B γ} (hP : S.toFeedbackProtocol ω = P₂)
    (Pred₁ : WUP.FeedbackInfo.DepPrefix S.StepOut (g * WUP.InfoGain.rotStep r γ + 1) → Prop)
    [DecidablePred Pred₁]
    (Pred₂ : WUP.FeedbackInfo.DepPrefix P₂.StepOut (g * WUP.InfoGain.rotStep r γ + 1) → Prop)
    [DecidablePred Pred₂]
    (hiff : ∀ rec, Pred₁ rec ↔ Pred₂ (S.castRec hP rec)) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (S.estProto u_star) (AdaptiveBatchProtocol.iidSupply ω))
      (fun tr => Pred₁ (S.recordOfTranscript u_star tr)) =
    probEvent P₂.stepLaw Pred₂ := by
  rw [probEvent_eq_expect, probEvent_eq_expect]
  exact S.probExpect_estProto_record_eq u_star ω hP
    (fun rec => if Pred₁ rec then (1 : ℝ) else 0)
    (fun rec => if Pred₂ rec then (1 : ℝ) else 0)
    (fun rec => if_congr (hiff rec) rfl rfl)

end StateIndepFeedbackSpec

end GenericProtocolCompiler

/-! ## Section 2: Concrete `FreshL2EngineSpec` from `WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe` -/

section FreshL2EngineInstance

/-- **Naimark dilation for any operator moment pair `(R, D)` with `R^2 ≤ D`:**
    Realizes `R` and `D` as the EXACT first and second moment operators `T.R = R`, `T.D = D` of a
    genuine finite POVM `T : QuantumTest d` on `Fin 2 × d` via the spectral decomposition of
    the `2 × 2` block Hermitian matrix `[[R, (D - R^2)^{1/2}], [(D - R^2)^{1/2}, 0]]`. -/
def mkQuantumTestOfRD {d : Type} [Fintype d] [DecidableEq d]
    (R D : HermitianMat d ℂ) (hD : R ^ 2 ≤ D) : QuantumTest d :=
  let Δ : HermitianMat d ℂ := D - R ^ 2
  have hΔ_psd : Δ.mat.PosSemidef := HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hD)
  let UΔ : Matrix d d ℂ := Δ.H.eigenvectorUnitary
  let eΔ : d → ℝ := Δ.H.eigenvalues
  let B : Matrix d d ℂ := UΔ * Matrix.diagonal (fun e => (Real.sqrt (eΔ e) : ℂ)) * UΔᴴ
  have hBH : Bᴴ = B := by
    dsimp only [B]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
  let Hext_mat : Matrix (Fin 2 × d) (Fin 2 × d) ℂ :=
    Matrix.of fun p q =>
      if p.1 = 0 ∧ q.1 = 0 then R.mat p.2 q.2
      else if p.1 = 0 ∧ q.1 = 1 then B p.2 q.2
      else if p.1 = 1 ∧ q.1 = 0 then B p.2 q.2
      else 0
  have hHext : Hext_mat.IsHermitian := by
    change Hext_matᴴ = Hext_mat
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Hext_mat, Matrix.conjTranspose_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      and_self, and_true, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, star_zero]
    · exact congrFun₂ R.H x y
    · exact congrFun₂ hBH x y
    · exact congrFun₂ hBH x y
  let UH : Matrix (Fin 2 × d) (Fin 2 × d) ℂ := hHext.eigenvectorUnitary
  let lam : Fin 2 × d → ℝ := hHext.eigenvalues
  let E_of : (Fin 2 × d) → HermitianMat d ℂ := fun a =>
    ⟨Matrix.of fun x y => UH (0, x) a * star (UH (0, y) a), by
      change (Matrix.of fun x y => UH (0, x) a * star (UH (0, y) a))ᴴ = _
      ext x y; simp [Matrix.conjTranspose_apply, mul_comm]⟩
  { X := Fin 2 × d
    instFintype := inferInstance
    instDecidableEq := inferInstance
    povm :=
      { mats := E_of
        nonneg := fun a => by
          rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨(E_of a).H, fun v => ?_⟩
          let s : ℂ := ∑ y : d, star (UH (0, y) a) * v y
          have heq : star v ⬝ᵥ ((E_of a).mat *ᵥ v) = star s * s := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, s]
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by
              change star (v x) * ((UH (0, x) a * star (UH (0, y) a)) * v y) = _
              rw [star_mul', star_star]; ring
          rw [heq, mul_comm, Complex.star_def, Complex.mul_conj]
          exact_mod_cast Complex.normSq_nonneg s
        normalized := by
          apply Subtype.ext
          change (∑ a : Fin 2 × d, E_of a).mat = (1 : HermitianMat d ℂ).mat
          rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
          ext x y
          rw [Matrix.sum_apply, Matrix.one_apply]
          have hUU : UH * UHᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hHext.eigenvectorUnitary.2
          have hxy := congrFun₂ hUU (0, x) (0, y)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
            Prod.mk.injEq, true_and] at hxy
          exact hxy }
    val := lam }

lemma mkQuantumTestOfRD_R_D {d : Type} [Fintype d] [DecidableEq d]
    (R D : HermitianMat d ℂ) (hD : R ^ 2 ≤ D) :
    (mkQuantumTestOfRD R D hD).R = R ∧ (mkQuantumTestOfRD R D hD).D = D := by
  let Δ : HermitianMat d ℂ := D - R ^ 2
  have hΔ_psd : Δ.mat.PosSemidef := HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hD)
  let UΔ : Matrix d d ℂ := Δ.H.eigenvectorUnitary
  let eΔ : d → ℝ := Δ.H.eigenvalues
  let B : Matrix d d ℂ := UΔ * Matrix.diagonal (fun e => (Real.sqrt (eΔ e) : ℂ)) * UΔᴴ
  have hBH : Bᴴ = B := by
    dsimp only [B]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
  have hBB : B * B = Δ.mat := by
    have hUΔ : UΔᴴ * UΔ = 1 := (Matrix.mem_unitaryGroup_iff').mp Δ.H.eigenvectorUnitary.2
    have hdiag : Matrix.diagonal (fun e : d => (Real.sqrt (eΔ e) : ℂ)) *
        Matrix.diagonal (fun e : d => (Real.sqrt (eΔ e) : ℂ)) =
        Matrix.diagonal (fun e : d => (eΔ e : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext e
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hΔ_psd.eigenvalues_nonneg e)]
    calc B * B = UΔ * (Matrix.diagonal (fun e => (Real.sqrt (eΔ e) : ℂ)) * (UΔᴴ * UΔ) *
            Matrix.diagonal (fun e => (Real.sqrt (eΔ e) : ℂ))) * UΔᴴ := by
          dsimp only [B]; simp only [Matrix.mul_assoc]
      _ = UΔ * Matrix.diagonal (fun e => (eΔ e : ℂ)) * UΔᴴ := by rw [hUΔ, Matrix.mul_one, hdiag]
      _ = Δ.mat := by
          simpa [UΔ, eΔ, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
            Δ.H.spectral_theorem.symm
  let Hext_mat : Matrix (Fin 2 × d) (Fin 2 × d) ℂ :=
    Matrix.of fun p q =>
      if p.1 = 0 ∧ q.1 = 0 then R.mat p.2 q.2
      else if p.1 = 0 ∧ q.1 = 1 then B p.2 q.2
      else if p.1 = 1 ∧ q.1 = 0 then B p.2 q.2
      else 0
  have hHext : Hext_mat.IsHermitian := by
    change Hext_matᴴ = Hext_mat
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Hext_mat, Matrix.conjTranspose_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      and_self, and_true, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, star_zero]
    · exact congrFun₂ R.H x y
    · exact congrFun₂ hBH x y
    · exact congrFun₂ hBH x y
  let UH : Matrix (Fin 2 × d) (Fin 2 × d) ℂ := hHext.eigenvectorUnitary
  let lam : Fin 2 × d → ℝ := hHext.eigenvalues
  have hspec : Hext_mat = UH * Matrix.diagonal (fun a => (lam a : ℂ)) * UHᴴ := by
    simpa [UH, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hHext.spectral_theorem
  have hspec2 : Hext_mat * Hext_mat = UH * Matrix.diagonal (fun a => ((lam a ^ 2 : ℝ) : ℂ)) * UHᴴ := by
    have hUH : UHᴴ * UH = 1 := (Matrix.mem_unitaryGroup_iff').mp hHext.eigenvectorUnitary.2
    have hdiag2 : Matrix.diagonal (fun a => (lam a : ℂ)) * Matrix.diagonal (fun a => (lam a : ℂ)) =
        Matrix.diagonal (fun a => ((lam a ^ 2 : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext a; push_cast; ring
    calc Hext_mat * Hext_mat
        = UH * (Matrix.diagonal (fun a => (lam a : ℂ)) * (UHᴴ * UH) * Matrix.diagonal (fun a => (lam a : ℂ))) * UHᴴ := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = UH * Matrix.diagonal (fun a => ((lam a ^ 2 : ℝ) : ℂ)) * UHᴴ := by rw [hUH, Matrix.mul_one, hdiag2]
  constructor
  · apply Subtype.ext
    change (∑ a : Fin 2 × d, lam a • (mkQuantumTestOfRD R D hD).povm.mats a).mat = R.mat
    rw [HermitianMat.mat_finset_sum]
    ext x y
    rw [Matrix.sum_apply]
    have hxy := congrFun₂ hspec (0, x) (0, y)
    rw [Matrix.mul_apply] at hxy
    simp only [Hext_mat, Matrix.of_apply, and_self, ↓reduceIte,
      Matrix.mul_diagonal, Matrix.conjTranspose_apply] at hxy
    rw [hxy]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]
    change (lam a : ℂ) * (UH (0, x) a * star (UH (0, y) a)) = UH (0, x) a * (lam a : ℂ) * star (UH (0, y) a)
    ring
  · apply Subtype.ext
    change (∑ a : Fin 2 × d, (lam a) ^ 2 • (mkQuantumTestOfRD R D hD).povm.mats a).mat = D.mat
    rw [HermitianMat.mat_finset_sum]
    ext x y
    rw [Matrix.sum_apply]
    have hxy := congrFun₂ hspec2 (0, x) (0, y)
    have hsq00 : (Hext_mat * Hext_mat) (0, x) (0, y) = D.mat x y := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have h0 : ∑ z : d, Hext_mat (0, x) (0, z) * Hext_mat (0, z) (0, y) = (R ^ 2).mat x y := by
        rw [HermitianMat.mat_pow, sq, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => by simp [Hext_mat]
      have h1 : ∑ z : d, Hext_mat (0, x) (1, z) * Hext_mat (1, z) (0, y) = Δ.mat x y := by
        rw [← hBB, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => by simp [Hext_mat]
      rw [h0, h1]
      change (R ^ 2).mat x y + (D.mat x y - (R ^ 2).mat x y) = D.mat x y
      ring
    rw [hsq00, Matrix.mul_apply] at hxy
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply] at hxy
    rw [hxy]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]
    change (((lam a) ^ 2 : ℝ) : ℂ) * (UH (0, x) a * star (UH (0, y) a)) =
      UH (0, x) a * ((lam a ^ 2 : ℝ) : ℂ) * star (UH (0, y) a)
    ring

/-- Genuine 1-copy POVM on `d` implementing the weak measurement `weakMeasState F R u ω 1` +
    `probeYPOVM m d` (preparing `|+⟩^{⊗ m}` on the probe ancilla, evolving by `unitaryEvol (weakMeasH F R u) 1`,
    and measuring `probeYPOVM m d`). -/
def weakMeas1CopyPOVM {m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin m → HermitianMat d ℂ) (u : ℝ) : POVM (QubitVec m) d :=
  let K₀ : Matrix (QubitVec m × d) d ℂ :=
    Matrix.of fun p y => if p.2 = y then (ketPlusAll m).vec p.1 else 0
  let U : Matrix (QubitVec m × d) (QubitVec m × d) ℂ := unitaryEvol (weakMeasH F R u) 1
  let V : Matrix (QubitVec m × d) d ℂ := U * K₀
  have hK₀ : K₀ᴴ * K₀ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K₀, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      have hinner : ∀ z : QubitVec m,
          ∑ w : d, star (if w = x then (ketPlusAll m).vec z else 0) *
            (if w = x then (ketPlusAll m).vec z else 0) =
          ((‖(ketPlusAll m).vec z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro w _ hw; simp [hw]
        · simp
      simp_rw [hinner, ← Complex.ofReal_sum, (ketPlusAll m).normalized', Complex.ofReal_one]
      simp
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ => ?_
      by_cases hwx : w = x
      · subst hwx; simp [hxy]
      · simp [hwx]
  have hVV : Vᴴ * V = 1 := by
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary (weakMeasH F R u) 1)
    calc Vᴴ * V = (K₀ᴴ * Uᴴ) * (U * K₀) := by dsimp only [V]; rw [Matrix.conjTranspose_mul]
      _ = K₀ᴴ * (Uᴴ * U) * K₀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hK₀]
  let M_of : QubitVec m → HermitianMat d ℂ := fun y =>
    ⟨Vᴴ * ((probeYPOVM m d).mats y).mat * V, by
      show (Vᴴ * ((probeYPOVM m d).mats y).mat * V)ᴴ = _
      generalize V = W
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ((probeYPOVM m d).mats y).H, Matrix.mul_assoc]⟩
  { mats := M_of
    nonneg := fun y => by
      rw [HermitianMat.zero_le_iff]
      simpa [M_of, Matrix.conjTranspose_conjTranspose] using
        (HermitianMat.zero_le_iff.mp ((probeYPOVM m d).nonneg y)).mul_mul_conjTranspose_same Vᴴ
    normalized := by
      apply Subtype.ext
      change (∑ y : QubitVec m, M_of y).mat = (1 : HermitianMat d ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      have hsum : (∑ y : QubitVec m, Vᴴ * ((probeYPOVM m d).mats y).mat * V) =
          Vᴴ * (∑ y : QubitVec m, ((probeYPOVM m d).mats y).mat) * V := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
      have hnorm : (∑ y : QubitVec m, ((probeYPOVM m d).mats y).mat) = 1 := by
        simpa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using
          congrArg HermitianMat.mat (probeYPOVM m d).normalized
      change (∑ y : QubitVec m, Vᴴ * ((probeYPOVM m d).mats y).mat * V) = 1
      rw [hsum, hnorm, Matrix.mul_one, hVV] }

lemma weakMeas1CopyPOVM_measure {m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin m → HermitianMat d ℂ) (u : ℝ) (ω : MState d) :
    (weakMeas1CopyPOVM F R u).measure ω =
      (probeYPOVM m d).measure (weakMeasState F R u ω 1) := by
  let K₀ : Matrix (QubitVec m × d) d ℂ :=
    Matrix.of fun p y => if p.2 = y then (ketPlusAll m).vec p.1 else 0
  let U : Matrix (QubitVec m × d) (QubitVec m × d) ℂ := unitaryEvol (weakMeasH F R u) 1
  let V : Matrix (QubitVec m × d) d ℂ := U * K₀
  have hKωK : K₀ * ω.m * K₀ᴴ = ((MState.pure (ketPlusAll m)) ⊗ᴹ ω).m := by
    ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K₀, Matrix.of_apply]
    rw [Finset.sum_eq_single x₂]
    · rw [Finset.sum_eq_single x₁]
      · simp only [↓reduceIte]
        change ((ketPlusAll m).vec z₁ * ω.m x₁ x₂) * star ((ketPlusAll m).vec z₂) =
          ((ketPlusAll m).vec z₁ * star ((ketPlusAll m).vec z₂)) * ω.m x₁ x₂
        ring
      · intro w _ hw; simp [Ne.symm hw]
      · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  have hVωV : V * ω.m * Vᴴ = (weakMeasState F R u ω 1).m := by
    change (U * K₀) * ω.m * (U * K₀)ᴴ = U * ((MState.pure (ketPlusAll m)) ⊗ᴹ ω).m * Uᴴ
    rw [Matrix.conjTranspose_mul, ← hKωK]
    simp only [Matrix.mul_assoc]
  ext y
  change Complex.re (((weakMeas1CopyPOVM F R u).mats y).mat * ω.m).trace =
    Complex.re (((probeYPOVM m d).mats y).mat * (weakMeasState F R u ω 1).m).trace
  dsimp only [weakMeas1CopyPOVM]
  congr 1
  change ((Vᴴ * ((probeYPOVM m d).mats y).mat * V) * ω.m).trace = _
  rw [← hVωV]
  calc ((Vᴴ * ((probeYPOVM m d).mats y).mat * V) * ω.m).trace
      = (Vᴴ * (((probeYPOVM m d).mats y).mat * V * ω.m)).trace := by simp only [Matrix.mul_assoc]
    _ = ((((probeYPOVM m d).mats y).mat * V * ω.m) * Vᴴ).trace := Matrix.trace_mul_comm _ _
    _ = (((probeYPOVM m d).mats y).mat * (V * ω.m * Vᴴ)).trace := by simp only [Matrix.mul_assoc]

/-- State-independent specification of `WUP.FeedbackInfo.freshEngineProtocol` (`singleProbe = true`). -/
def freshFeedbackSpec {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (X η γ : ℝ) :
    StateIndepFeedbackSpec d
      (WUP.FeedbackInfo.freshParams X η γ true).r
      (WUP.FeedbackInfo.freshParams X η γ true).g
      M
      (WUP.FeedbackInfo.freshParams X η γ true).B
      γ where
  N_cnt := fun k _ => if k = 0 then (WUP.FeedbackInfo.freshParams X η γ true).N else (WUP.FeedbackInfo.freshParams X η γ true).N
  hN_cnt := fun k _ => by split_ifs <;> exact WUP.FeedbackInfo.freshParams_N_pos X η γ true
  M_cell := fun k _ => WUP.FeedbackInfo.freshCellCount X η γ true k
  hM_cell := fun k _ => by unfold WUP.FeedbackInfo.freshCellCount; simp
  u := WUP.FeedbackInfo.freshStepU X η γ true
  hu_pos := fun _ => by unfold WUP.FeedbackInfo.freshStepU; positivity
  d_mult := fun k _ => if k.val = 0 then (1 : ℝ) else 1
  hd_mult_pos := fun j hj _ => by simp [hj.ne']
  hd_mult_bound := fun k _ => by split_ifs <;> norm_num
  RawOut := fun _ => QubitVec (M * (WUP.FeedbackInfo.freshParams X η γ true).N)
  instFintypeRaw := fun _ => inferInstance
  instDecEqRaw := fun _ => inferInstance
  instNonemptyRaw := fun _ => ⟨fun _ => 0⟩
  shotPOVM := fun k y_past =>
    let fp := WUP.FeedbackInfo.freshParams X η γ true
    let R_rep := WUP.FeedbackInfo.repTestsR (N := fp.N) tests
    let uk := WUP.FeedbackInfo.freshStepU X η γ true k
    let F_k : HermitianMat d ℂ :=
      if k.val = 0 then 0
      else
        let y_ext : Fin (fp.g * WUP.InfoGain.rotStep fp.r γ + 1) → Fin M → ℝ :=
          fun j i => if hj : j.val < k.val then y_past ⟨j.val, hj⟩ i else 0
        WUP.FeedbackInfo.feedbackFieldOp tests uk γ (WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g γ) y_ext k)
    weakMeas1CopyPOVM F_k R_rep (uk / Real.sqrt (fp.N : ℝ))
  decode := fun k y q =>
    let fp := WUP.FeedbackInfo.freshParams X η γ true
    let eShot : (Σ _i : Fin M, Fin fp.N) ≃ Fin (∑ _i : Fin M, (if k = 0 then fp.N else fp.N)) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
    let perm : Fin (∑ _i : Fin M, (if k = 0 then fp.N else fp.N)) ≃ Fin (M * fp.N) :=
      eShot.symm.trans ((Equiv.sigmaEquivProd (Fin M) (Fin fp.N)).trans finProdFinEquiv)
    WUP.FeedbackInfo.boolToQubit.symm (y (perm q))

lemma freshFeedbackSpec_toFeedbackProtocol_eq {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (ω : MState d) (X η γ : ℝ) :
    (freshFeedbackSpec tests X η γ).toFeedbackProtocol ω =
      WUP.FeedbackInfo.freshEngineProtocol tests ω X η γ true := by
  dsimp only [StateIndepFeedbackSpec.toFeedbackProtocol, freshFeedbackSpec,
    WUP.FeedbackInfo.freshEngineProtocol, WUP.FeedbackInfo.parallelProbeProtocol]
  congr 1
  funext k y_past
  by_cases hk : k.val = 0
  · have hk0 : k = 0 := Fin.ext hk
    subst hk0
    simp only [Fin.val_zero, ↓reduceIte, ↓reduceDIte, weakMeas1CopyPOVM_measure]
    rfl
  · simp only [hk, ↓reduceIte, ↓reduceDIte, weakMeas1CopyPOVM_measure]

/-- Concrete `FreshReplayChannel` matching `WUP.FeedbackInfo.freshEngineReplayState` (`singleProbe = true`)
    with ZERO dependence on the input state `ω`. -/
def freshReplayChannelOfRecord {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) {X η γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (rec : WUP.FeedbackInfo.DepPrefix (freshFeedbackSpec tests X η γ).StepOut
      ((WUP.FeedbackInfo.freshParams X η γ true).g *
        WUP.InfoGain.rotStep (WUP.FeedbackInfo.freshParams X η γ true).r γ + 1)) :
    FreshReplayChannel d :=
  let fp := WUP.FeedbackInfo.freshParams X η γ true
  let T := fp.g * WUP.InfoGain.rotStep fp.r γ
  let S := freshFeedbackSpec tests X η γ
  let R_rep := WUP.FeedbackInfo.repTestsR (N := fp.N) tests
  have hg : 1 ≤ fp.g := by dsimp only [fp, WUP.FeedbackInfo.freshParams]; omega
  have hgr : fp.g ≤ fp.r := le_max_left _ _
  have hsched := WUP.InfoGain.circular_rotation_schedule fp.r fp.g γ hg hgr hγ0 hγ1
  let piW : Fin T → ℝ := fun j' =>
    WUP.InfoGain.rotp fp.r fp.g γ ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ ⟨fp.g, Nat.lt_succ_self fp.g⟩ /
      WUP.InfoGain.rotP fp.r fp.g γ ⟨T, Nat.lt_succ_self T⟩ ⟨fp.g, Nat.lt_succ_self fp.g⟩
  let wDist : ProbDistribution (Fin T) :=
    ProbDistribution.mk' piW
      (fun j' => (hsched.2.2.2.2.2.1 ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (Nat.succ_pos _)).1)
      (by
        have hsum := hsched.2.2.2.2.2.2
        have hbij : ∑ j' : Fin T, piW j' =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              WUP.InfoGain.rotp fp.r fp.g γ j ⟨fp.g, Nat.lt_succ_self fp.g⟩ /
                WUP.InfoGain.rotP fp.r fp.g γ ⟨T, Nat.lt_succ_self T⟩ ⟨fp.g, Nat.lt_succ_self fp.g⟩ := by
          refine Finset.sum_bij (fun j' _ => ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)
            (fun j' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩)
            (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun j hj => ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
              Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
            (fun _ _ => rfl)
        rw [hbij]; exact hsum)
  { m_mix := T
    weights := wDist
    m_rep := M * fp.N
    F_op := fun j' =>
      let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
      let y_ext : Fin (T + 1) → Fin M → ℝ :=
        fun k i => if hk : k.val < j.val then S.stepReadout k (WUP.FeedbackInfo.depGet k.val k.isLt rec) i else 0
      WUP.FeedbackInfo.feedbackFieldOp tests (WUP.FeedbackInfo.freshStepU X η γ true j) γ
        (WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g γ) y_ext j)
    R_op := R_rep
    u_step := fun j' =>
      WUP.FeedbackInfo.freshStepU X η γ true ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ / Real.sqrt (fp.N : ℝ)
    slotIdx := fun _ => 0 }

lemma freshReplayChannelOfRecord_apply {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (ω : MState d) {X η γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (rec : WUP.FeedbackInfo.DepPrefix (freshFeedbackSpec tests X η γ).StepOut
      ((WUP.FeedbackInfo.freshParams X η γ true).g *
        WUP.InfoGain.rotStep (WUP.FeedbackInfo.freshParams X η γ true).r γ + 1)) :
    (freshReplayChannelOfRecord tests hγ0 hγ1 rec).apply ω =
      WUP.FeedbackInfo.freshEngineReplayState tests ω hγ0 hγ1 true
        ((freshFeedbackSpec tests X η γ).castRec (freshFeedbackSpec_toFeedbackProtocol_eq tests ω X η γ) rec) := by
  let fp := WUP.FeedbackInfo.freshParams X η γ true
  let T := fp.g * WUP.InfoGain.rotStep fp.r γ
  have hP := freshFeedbackSpec_toFeedbackProtocol_eq tests ω X η γ
  let rec' : WUP.FeedbackInfo.FreshEngineRecord tests ω X η γ true :=
    (freshFeedbackSpec tests X η γ).castRec hP rec
  apply MState.ext_m
  rw [WUP.FeedbackInfo.freshEngineReplayState, WUP.InfoGain.mixState_mat]
  let c := freshReplayChannelOfRecord tests hγ0 hγ1 rec
  change (∑ j' : Fin T,
    ((c.weights j' : ℝ) : ℂ) • (slotReplayState (c.F_op j') c.R_op (c.u_step j') ω (c.slotIdx j')).m) = _
  refine Finset.sum_bij (fun j' _ => ⟨⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩, Nat.succ_pos _⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (by have := congrArg (fun x => x.1.val) h; dsimp at this; omega))
    (fun j _ => ⟨⟨j.1.val - 1, by have hlt : j.1.val < T + 1 := j.1.isLt; have := j.2; omega⟩, Finset.mem_univ _,
      Subtype.ext (Fin.ext (by have := j.2; dsimp; omega))⟩)
    (fun j' _ => ?_)
  refine congrArg₂ (· • ·) rfl ?_
  have hy_ext_eq : (fun k i => if hk : k.val < j'.val + 1 then
        (freshFeedbackSpec tests X η γ).stepReadout k (WUP.FeedbackInfo.depGet k.val k.isLt rec) i else 0) =
      (fun k i => if hk : k.val < j'.val + 1 then
        (WUP.FeedbackInfo.freshEngineProtocol tests ω X η γ true).yPastOf rec'
          ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ ⟨k.val, hk⟩ i else 0) := by
    funext k i; split_ifs with hk
    · exact (freshFeedbackSpec tests X η γ).yPastOf_castRec hP rec ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ k hk i
    · rfl
  dsimp only [c, freshReplayChannelOfRecord]
  unfold slotReplayState slotInputState
  rw [hy_ext_eq]

/-- **Unconditional `FreshL2EngineSpec` directly instantiated from certified
    `WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe` (ZERO oracles, ZERO proxies!).** -/
def freshL2EngineSpec_of_feedbackInfo : FreshL2EngineSpec where
  C_fresh := max 1 WUP.FeedbackInfo.freshEngineCopyConst
  hC_fresh := le_max_left _ _
  run := fun {M d} _ _ _ _hM R D hR_norm hD_ge {X η γ} hXM hX2 hη0 hη1 hγ0 hγ1 =>
    let tests : Fin M → QuantumTest d := fun i => mkQuantumTestOfRD (R i) (D i) (hD_ge i)
    let S := freshFeedbackSpec tests X η γ
    let u_star := WUP.FeedbackInfo.freshUStar X η γ true
    have htests_R : ∀ i, (tests i).R = R i := fun i => (mkQuantumTestOfRD_R_D (R i) (D i) (hD_ge i)).1
    have htests_D : ∀ i, (tests i).D = D i := fun i => (mkQuantumTestOfRD_R_D (R i) (D i) (hD_ge i)).2
    have hR_norm' : ∀ i, open scoped Matrix.Norms.L2Operator in ‖(tests i).R.mat‖ ≤ 1 / 2 := fun i => by
      rw [htests_R i]; exact hR_norm i
    have htv_eq : ∀ τ : MState d, totalVar tests τ = testVarSum R D τ := fun τ => by
      unfold totalVar testVarSum QuantumTest.testVar QuantumTest.testMean
      refine Finset.sum_congr rfl fun i _ => by rw [htests_R i, htests_D i]
    have hv_min : ∀ τ : MState d, minTestVar R D ≤ totalVar tests τ := fun τ => by
      rw [htv_eq τ]
      exact ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact testVarSum_nonneg R D hD_ge σ⟩ τ
    { proto := S.estProto u_star
      hcopies := fun tr => by
        have h1 := S.transcriptCopies_estProto u_star tr
        have hnum : (((WUP.FeedbackInfo.freshParams X η γ true).g + 1) *
            WUP.InfoGain.rotStep (WUP.FeedbackInfo.freshParams X η γ true).r γ *
            (WUP.FeedbackInfo.freshParams X η γ true).B : ℕ) =
            WUP.FeedbackInfo.freshEngineNumCopies X η γ true := rfl
        rw [hnum] at h1
        have hω₀ : MState d := MState.pure (Ket.basis (Classical.arbitrary d))
        have hthm := (WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe tests hR_norm' hω₀
          (minTestVar R D) hv_min hXM hX2 hη0 hη1 hγ0 hγ1).1
        refine h1.trans (hthm.trans ?_)
        have hfac : 0 ≤ (γ * η)⁻¹ ^ 2 * (paperLog X) ^ 3 := by
          have : 0 ≤ paperLog X := (paperLog_ge_one X).trans' zero_le_one
          positivity
        have hmul := mul_le_mul_of_nonneg_right (le_max_right 1 WUP.FeedbackInfo.freshEngineCopyConst) hfac
        change WUP.FeedbackInfo.freshEngineCopyConst * (γ * η)⁻¹ ^ 2 * (paperLog X) ^ 3 ≤ _
        rw [mul_assoc, mul_assoc]
        exact hmul
      replay := fun tr => freshReplayChannelOfRecord tests hγ0 hγ1 (S.recordOfTranscript u_star tr)
      hdrift := fun ω => by
        have hP := freshFeedbackSpec_toFeedbackProtocol_eq tests ω X η γ
        have hthm := (WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe tests hR_norm' ω
          (minTestVar R D) hv_min hXM hX2 hη0 hη1 hγ0 hγ1).2.1
        have hrew := S.probExpect_estProto_record_eq u_star ω hP
          (fun rec => ∑ i : Fin M, (((freshReplayChannelOfRecord tests hγ0 hγ1 rec).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2)
          (fun rec => ∑ i : Fin M, ((tests i).testMean (WUP.FeedbackInfo.freshEngineReplayState tests ω hγ0 hγ1 true rec) - (tests i).testMean ω) ^ 2)
          (fun rec => Finset.sum_congr rfl fun i _ => by
            rw [freshReplayChannelOfRecord_apply, ← htests_R i]; rfl)
        rw [hrew]
        refine hthm.trans (le_of_eq ?_)
        rw [htv_eq ω]
        congr 2; congr 2; congr 1
        funext i; rw [htests_D i]
      htail := fun ω i => by
        have hpt_out : ∀ tr : AdaptiveBatchProtocol.Transcript (S.estProto u_star),
            AdaptiveBatchProtocol.transcriptOut tr i = S.hHat u_star (S.recordOfTranscript u_star tr) i := fun tr =>
          congrFun (S.transcriptOut_estProto_eq u_star tr) i
        simp_rw [hpt_out]
        have hP := freshFeedbackSpec_toFeedbackProtocol_eq tests ω X η γ
        have hthm := (WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe tests hR_norm' ω
          (minTestVar R D) hv_min hXM hX2 hη0 hη1 hγ0 hγ1).2.2 i
        have hrew := S.probEvent_estProto_record_eq u_star ω hP
          (fun rec => Real.sqrt η / 32 < |S.hHat u_star rec i - ((freshReplayChannelOfRecord tests hγ0 hγ1 rec).apply ω).exp_val (R i)|)
          (fun rec => Real.sqrt η / 32 < |(WUP.FeedbackInfo.freshEngineProtocol tests ω X η γ true).hHat u_star rec i -
            (tests i).testMean (WUP.FeedbackInfo.freshEngineReplayState tests ω hγ0 hγ1 true rec)|)
          (fun rec => by
            rw [freshReplayChannelOfRecord_apply, S.hHat_castRec u_star hP rec i, ← htests_R i]; rfl)
        rw [hrew]; exact hthm }

end FreshL2EngineInstance

/-! ## Section 3: Concrete `HashedFeedbackRateSpec` from `prop_feedback_rates_general` + `CountSketch` -/

section HashedFeedbackRateInstance

lemma trajWeight_nonneg {M k L : ℕ} (hk : 1 ≤ k) (traj : Fin L → SlotOutcome M k) :
    0 ≤ trajWeight traj := by
  unfold trajWeight
  refine Finset.prod_nonneg fun t _ => ?_
  have h4k : (0 : ℝ) ≤ (4 * k : ℝ) ^ M := by positivity
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr h4k) (by positivity))
    (extraCoinProb_nonneg k (traj t).1 (traj t).2.2.1 (traj t).2.2.2)

lemma sum_trajKraus_complete {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ) (hk : 1 ≤ k) :
    ∀ L : ℕ, ∑ traj : Fin L → SlotOutcome M k,
      (trajWeight traj : ℂ) • ((trajKraus F R lam L traj)ᴴ * trajKraus F R lam L traj) = 1
  | 0 => by
      simp [trajWeight, trajKraus]
  | L + 1 => by
      let e : (Fin L → SlotOutcome M k) × SlotOutcome M k ≃ (Fin (L + 1) → SlotOutcome M k) :=
        { toFun := fun py => Fin.snoc py.1 py.2
          invFun := fun x => (Fin.init x, x (Fin.last L))
          left_inv := fun ⟨p, y⟩ => by ext i <;> simp [Fin.init, Fin.snoc]
          right_inv := fun x => by
            funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc, Fin.init] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hterm : ∀ (h : Fin L → SlotOutcome M k) (s : SlotOutcome M k),
          (trajWeight (e (h, s)) : ℂ) • ((trajKraus F R lam (L + 1) (e (h, s)))ᴴ * trajKraus F R lam (L + 1) (e (h, s))) =
          (trajWeight h : ℂ) • ((trajKraus F R lam L h)ᴴ *
            (((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2 : ℝ) : ℂ) •
              ((slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ * slotKraus F R lam s.1 s.2.1 s.2.2.1)) *
            trajKraus F R lam L h) := fun h s => by
        have hwt : trajWeight (e (h, s)) =
            trajWeight h * (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2) := by
          unfold trajWeight; rw [Fin.prod_univ_castSucc]
          have h1 : ∀ t : Fin L, e (h, s) t.castSucc = h t := fun t => by simp [e, Fin.snoc]
          have h2 : e (h, s) (Fin.last L) = s := by simp [e, Fin.snoc]
          simp_rw [h1, h2]
        have hK : trajKraus F R lam (L + 1) (e (h, s)) =
            slotKraus F R lam s.1 s.2.1 s.2.2.1 * trajKraus F R lam L h := by
          simp only [trajKraus, e, Equiv.coe_fn_mk, Fin.snoc_last, Fin.init_snoc]
        rw [hwt, hK, Complex.ofReal_mul, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul]
        simp only [Matrix.mul_assoc]
      have hinner : ∀ h : Fin L → SlotOutcome M k,
          ∑ s : SlotOutcome M k,
            ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2 : ℝ) : ℂ) •
              ((slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ * slotKraus F R lam s.1 s.2.1 s.2.2.1) = 1 := fun _ => by
        simp only [Fintype.sum_prod_type]
        have hξ : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M) (o : QubitVec (4 * k)),
            ∑ ξ : QubitVec M,
              ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k b o ξ : ℝ) : ℂ) •
                ((slotKraus F R lam b g o)ᴴ * slotKraus F R lam b g o) =
            ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ : ℝ) : ℂ) •
              ((slotKraus F R lam b g o)ᴴ * slotKraus F R lam b g o) := fun b g o => by
          rw [← Finset.sum_smul]
          congr 1
          rw [← Complex.ofReal_sum, ← Finset.mul_sum, extraCoinProb_sum, mul_one]
        simp_rw [hξ, ← Finset.smul_sum, slotKraus_complete]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        have h4k_pos : (0 : ℝ) < (4 * k : ℝ) := by exact_mod_cast (by omega : 0 < 4 * k)
        have h1 : (((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ : ℝ) : ℂ) * ((4 * k : ℕ) ^ M : ℂ) * ((2 ^ M : ℕ) : ℂ)) = 1 := by
          have hc : (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) * (((4 * k : ℕ) ^ M : ℕ) : ℝ) * ((2 ^ M : ℕ) : ℝ) = 1 := by
            push_cast; field_simp [h4k_pos.ne']
          exact_mod_cast hc
        rw [← mul_assoc]
        convert one_smul ℂ (1 : Matrix d d ℂ) using 2
        simpa [mul_comm, mul_left_comm, mul_assoc] using h1
      have hcollapse : ∀ h : Fin L → SlotOutcome M k,
          ∑ s : SlotOutcome M k,
            (trajWeight (e (h, s)) : ℂ) • ((trajKraus F R lam (L + 1) (e (h, s)))ᴴ * trajKraus F R lam (L + 1) (e (h, s))) =
          (trajWeight h : ℂ) • ((trajKraus F R lam L h)ᴴ * trajKraus F R lam L h) := fun h => by
        simp_rw [hterm h, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hinner h, Matrix.mul_one]
      simp_rw [hcollapse]
      exact sum_trajKraus_complete F R lam hk L

/-- **Genuine 1-copy sequential CountSketch POVM** matching `WUP.WeakMeasurement.multiSlotLaw`
    BIT-FOR-BIT on EVERY state `ω : MState d` (consuming ONLY 1 copy of `ω` across all `L` slots!). -/
def multiSlotPOVM {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ) (hk : 1 ≤ k) (L : ℕ) :
    POVM (Fin L → SlotOutcome M k) d :=
  let M_of : (Fin L → SlotOutcome M k) → HermitianMat d ℂ := fun traj =>
    ⟨(trajWeight traj : ℂ) • ((trajKraus F R lam L traj)ᴴ * trajKraus F R lam L traj), by
      change ((trajWeight traj : ℂ) • ((trajKraus F R lam L traj)ᴴ * trajKraus F R lam L traj))ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]⟩
  { mats := M_of
    nonneg := fun traj =>
      HermitianMat.zero_le_iff.mpr
        ((Matrix.posSemidef_conjTranspose_mul_self _).smul (by exact_mod_cast trajWeight_nonneg hk traj))
    normalized := by
      apply Subtype.ext
      change (∑ traj : Fin L → SlotOutcome M k, M_of traj).mat = (1 : HermitianMat d ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      exact sum_trajKraus_complete F R lam hk L }

lemma multiSlotPOVM_measure {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ) (hk : 1 ≤ k) (L : ℕ)
    (ω : MState d) :
    (multiSlotPOVM F R lam hk L).measure ω = multiSlotLaw F R lam hk L ω := by
  ext traj
  rw [multiSlotLaw_apply]
  change Complex.re (((trajWeight traj : ℂ) •
      ((trajKraus F R lam L traj)ᴴ * trajKraus F R lam L traj)) * ω.m).trace = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  congr 1
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

open scoped Matrix.Norms.L2Operator in
/-- Cold-start zero-field replay bound scaled by `W` (when `∑_i R_i^2 ≤ (W / 4) I`), handling
    arbitrarily small `W > 0` cleanly without losing the `W` factor. -/
lemma cold_start_replay_bound_of_sum_sq_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R : Fin M → HermitianMat d ℂ) {W : ℝ} (hW : 0 ≤ W)
    (hsum_le : ∑ i : Fin M, R i ^ 2 ≤ (W / 4) • (1 : HermitianMat d ℂ))
    (u₀ : ℝ) (ω : MState d) (A : HermitianMat d ℂ) :
    |(replayState (0 : HermitianMat d ℂ) R u₀ ω).exp_val A - ω.exp_val A| ≤
      (W * u₀ ^ 2 / 2) * ‖A.mat‖ := by
  let p_unif : QubitVec M → ℝ := fun _ => (2 ^ M : ℝ)⁻¹
  have hp_nn : ∀ z, 0 ≤ p_unif z := fun _ => by positivity
  have hp_sum : ∑ z : QubitVec M, p_unif z = 1 := by
    simp only [p_unif, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      show Fintype.card Qubit = 2 from rfl, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  let G : QubitVec M → HermitianMat d ℂ := fun z =>
    ∑ i : Fin M, (WUP.WeakMeasurement.qubitSign (z i)) • R i
  let flipAll : Equiv.Perm (QubitVec M) :=
    { toFun := fun z i => 1 - z i
      invFun := fun z i => 1 - z i
      left_inv := fun z => funext fun i => by dsimp only; generalize h : z i = b; fin_cases b <;> decide
      right_inv := fun z => funext fun i => by dsimp only; generalize h : z i = b; fin_cases b <;> decide }
  have hsym : ∃ σ : Equiv.Perm (QubitVec M), (∀ z, p_unif (σ z) = p_unif z) ∧ (∀ z, G (σ z) = -G z) := by
    refine ⟨flipAll, fun _ => rfl, fun z => ?_⟩
    apply Subtype.ext
    change (G (flipAll z)).mat = (-G z).mat
    rw [HermitianMat.mat_neg, HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [HermitianMat.mat_smul, HermitianMat.mat_smul, ← neg_smul]
    congr 1
    have hq : WUP.WeakMeasurement.qubitSign (1 - z i) = -WUP.WeakMeasurement.qubitSign (z i) := by
      generalize h : z i = b; fin_cases b <;> simp [WUP.WeakMeasurement.qubitSign]
    exact hq
  have hbranch : ∀ z : QubitVec M,
      branchH (0 : HermitianMat d ℂ) R u₀ z = u₀ • G z + (u₀ ^ 2) • (0 : HermitianMat d ℂ) := fun z => by
    apply Subtype.ext
    change (branchH (0 : HermitianMat d ℂ) R u₀ z).mat = (u₀ • G z + (u₀ ^ 2) • (0 : HermitianMat d ℂ)).mat
    simp only [branchH, G, zero_add, smul_zero, add_zero, HermitianMat.mat_finset_sum,
      HermitianMat.mat_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
  have hEG2_eq : ∑ z : QubitVec M, (p_unif z : ℂ) • (G z ^ 2).mat = ∑ i : Fin M, (R i ^ 2).mat := by
    have hexp : ∀ z : QubitVec M, (G z ^ 2).mat =
        ∑ i₁ : Fin M, ∑ i₂ : Fin M,
          ((WUP.WeakMeasurement.qubitSign (z i₁) * WUP.WeakMeasurement.qubitSign (z i₂) : ℝ) : ℂ) •
            ((R i₁).mat * (R i₂).mat) := fun z => by
      rw [HermitianMat.mat_pow, sq, HermitianMat.mat_finset_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [HermitianMat.mat_smul, HermitianMat.mat_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rfl
    simp_rw [hexp, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i₁]
    · have h1 : ∀ z : QubitVec M,
          (p_unif z : ℂ) • (((WUP.WeakMeasurement.qubitSign (z i₁) * WUP.WeakMeasurement.qubitSign (z i₁) : ℝ) : ℂ) •
            ((R i₁).mat * (R i₁).mat)) = (p_unif z : ℂ) • (R i₁ ^ 2).mat := fun z => by
        have hq : WUP.WeakMeasurement.qubitSign (z i₁) * WUP.WeakMeasurement.qubitSign (z i₁) = 1 := by
          generalize h : z i₁ = b; fin_cases b <;> simp [WUP.WeakMeasurement.qubitSign]
        rw [hq, Complex.ofReal_one, one_smul, HermitianMat.mat_pow, sq]
      simp_rw [h1, ← Finset.sum_smul]
      have hsumC : ∑ z : QubitVec M, (p_unif z : ℂ) = 1 := by exact_mod_cast hp_sum
      rw [hsumC, one_smul]
    · intro i₂ _ hne
      let flip1 : Equiv.Perm (QubitVec M) :=
        { toFun := fun z i => if i = i₁ then 1 - z i else z i
          invFun := fun z i => if i = i₁ then 1 - z i else z i
          left_inv := fun z => funext fun i => by
            by_cases hi : i = i₁
            · subst hi; simp only [↓reduceIte]; generalize z i = b; fin_cases b <;> decide
            · simp [hi]
          right_inv := fun z => funext fun i => by
            by_cases hi : i = i₁
            · subst hi; simp only [↓reduceIte]; generalize z i = b; fin_cases b <;> decide
            · simp [hi] }
      have hneg : ∑ z : QubitVec M, (p_unif z : ℂ) •
            (((WUP.WeakMeasurement.qubitSign (z i₁) * WUP.WeakMeasurement.qubitSign (z i₂) : ℝ) : ℂ) •
              ((R i₁).mat * (R i₂).mat)) =
          - ∑ z : QubitVec M, (p_unif z : ℂ) •
            (((WUP.WeakMeasurement.qubitSign (z i₁) * WUP.WeakMeasurement.qubitSign (z i₂) : ℝ) : ℂ) •
              ((R i₁).mat * (R i₂).mat)) := by
        conv_lhs => rw [← Equiv.sum_comp flip1]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        have h1 : flip1 z i₁ = 1 - z i₁ := by simp [flip1]
        have h2 : flip1 z i₂ = z i₂ := by simp [flip1, hne]
        have hq : WUP.WeakMeasurement.qubitSign (1 - z i₁) = -WUP.WeakMeasurement.qubitSign (z i₁) := by
          generalize h : z i₁ = b; fin_cases b <;> simp [WUP.WeakMeasurement.qubitSign]
        rw [h1, h2, hq, ← smul_neg, ← neg_smul]; congr 2; push_cast; ring
      have h2eq : (2 : ℂ) • (∑ z : QubitVec M, (p_unif z : ℂ) •
          (((WUP.WeakMeasurement.qubitSign (z i₁) * WUP.WeakMeasurement.qubitSign (z i₂) : ℝ) : ℂ) •
            ((R i₁).mat * (R i₂).mat))) = 0 := by
        rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
      exact (smul_eq_zero.mp h2eq).resolve_left (by norm_num)
    · simp
  have hEG2_norm : ‖∑ z : QubitVec M, (p_unif z : ℂ) • (G z ^ 2).mat‖ ≤ W / 4 := by
    rw [hEG2_eq]
    let S_op : HermitianMat d ℂ := ∑ i : Fin M, R i ^ 2
    have hS0 : (0 : HermitianMat d ℂ) ≤ S_op :=
      Finset.sum_nonneg fun i _ => by
        rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
        simpa [(R i).H] using Matrix.posSemidef_conjTranspose_mul_self (R i).mat
    have hlo : (-(W / 4)) • (1 : HermitianMat d ℂ) ≤ S_op := by
      have hneg : (-(W / 4)) • (1 : HermitianMat d ℂ) ≤ 0 := by
        rw [HermitianMat.le_iff]
        have : ((0 : HermitianMat d ℂ) - (-(W / 4)) • (1 : HermitianMat d ℂ)).mat = (W / 4) • (1 : Matrix d d ℂ) := by
          simp [HermitianMat.mat_smul, neg_smul]
        rw [this]
        exact Matrix.PosSemidef.one.smul (by exact_mod_cast (show 0 ≤ W / 4 by linarith))
      exact hneg.trans hS0
    simpa [S_op, HermitianMat.mat_finset_sum] using hermitian_l2_opNorm_le_of_bounds S_op (by linarith) hlo hsum_le
  have ht_bound : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      |(reducedDataState (0 : HermitianMat d ℂ) R u₀ ω t).exp_val A - ω.exp_val A| ≤
        (W * u₀ ^ 2 / 2) * ‖A.mat‖ := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hsp := lem_start_pulse p_unif G hp_nn hp_sum hsym 0 A u₀ ht.1 ht.2
    simp only [HermitianMat.mat_zero, norm_zero, add_zero] at hsp
    let D_t : HermitianMat d ℂ :=
      ⟨(∑ z : QubitVec M, (p_unif z : ℂ) • heis (u₀ • G z + (u₀ ^ 2) • (0 : HermitianMat d ℂ)) t A.mat) - A.mat, by
        show ((∑ z : QubitVec M, (p_unif z : ℂ) • heis (u₀ • G z + (u₀ ^ 2) • 0) t A.mat) - A.mat)ᴴ = _
        rw [Matrix.conjTranspose_sub, A.H, Matrix.conjTranspose_sum]
        congr 1; refine Finset.sum_congr rfl fun z _ => ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        congr 1; unfold heis
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, A.H, Matrix.mul_assoc]⟩
    have hdiff_eq : (reducedDataState (0 : HermitianMat d ℂ) R u₀ ω t).exp_val A - ω.exp_val A =
        ω.exp_val D_t := by
      change ((reducedDataState 0 R u₀ ω t).m * A.mat).trace.re - (ω.m * A.mat).trace.re = (ω.m * D_t.mat).trace.re
      rw [reducedDataState_eq_avg, ← Complex.sub_re, ← Matrix.trace_sub]; congr 1
      change _ = (ω.m * ((∑ z : QubitVec M,
        (p_unif z : ℂ) • heis (u₀ • G z + (u₀ ^ 2) • (0 : HermitianMat d ℂ)) t A.mat) - A.mat)).trace
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]; congr 1
      rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum,
        Matrix.mul_sum, Matrix.trace_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, hbranch z]
      have hcoef : (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) = (p_unif z : ℂ) := by dsimp only [p_unif]; simp [one_div]
      rw [hcoef]; congr 1; unfold heis
      calc (unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t * ω.m * (unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t)ᴴ * A.mat).trace
          = (unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t * (ω.m * ((unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t)ᴴ * A.mat))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (ω.m * ((unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t)ᴴ * A.mat) * unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t).trace :=
            Matrix.trace_mul_comm _ _
        _ = (ω.m * ((unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t)ᴴ * A.mat * unitaryEvol (u₀ • G z + (u₀ ^ 2) • 0) t)).trace := by
            simp only [Matrix.mul_assoc]
    rw [hdiff_eq]
    calc |ω.exp_val D_t| ≤ ‖D_t.mat‖ := WUP.FeedbackInfo.abs_exp_val_le_l2_opNorm ω D_t
      _ ≤ 2 * u₀ ^ 2 * ‖∑ z : QubitVec M, (p_unif z : ℂ) • (G z ^ 2).mat‖ * ‖A.mat‖ := hsp
      _ ≤ 2 * u₀ ^ 2 * (W / 4) * ‖A.mat‖ := by gcongr
      _ = (W * u₀ ^ 2 / 2) * ‖A.mat‖ := by ring
  have hcont : Continuous (fun t => (reducedDataState (0 : HermitianMat d ℂ) R u₀ ω t).exp_val A) := by
    have heq : (fun t => (reducedDataState (0 : HermitianMat d ℂ) R u₀ ω t).exp_val A) =
        fun t => ∑ x : d, ∑ y : d, ((reducedDataState 0 R u₀ ω t).m x y * A.mat y x).re :=
      funext fun t => by
        change ((reducedDataState 0 R u₀ ω t).m * A.mat).trace.re = _
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    rw [heq]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      Complex.continuous_re.comp ((continuous_reducedDataState_entry _ _ _ _ x y).mul continuous_const)
  have hsub_int : (replayState (0 : HermitianMat d ℂ) R u₀ ω).exp_val A - ω.exp_val A =
      ∫ t in (0 : ℝ)..1, ((reducedDataState 0 R u₀ ω t).exp_val A - ω.exp_val A) := by
    rw [replayState_exp_val, intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hsub_int, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (W * u₀ ^ 2 / 2) * ‖A.mat‖)
    fun t ht => ?_).trans_eq (by norm_num)
  rw [Real.norm_eq_abs]; exact ht_bound t (Set.uIoc_subset_uIcc ht)

/-- Universal constants for `hashedFeedbackRateSpec_of_feedbackInfo` (`γ = 1/2`, `A_* = 1`).
Fixed dyadic schedule parameters. Transcendental estimates enter only the
proofs of sufficiency, so no runtime ceiling tests on transcendental inputs occur. -/
def hashedZeta : ℝ := (2 : ℝ) ^ (-(58 : ℤ))
def hashedCHol : ℝ := Real.log 2 / (4 * hashedZeta)
def hashedLambda : ℝ := (2 : ℝ) ^ (100 : ℕ)
def hashedCStar : ℝ := 32768 * 18 * (2 : ℝ) ^ (20 : ℕ)
def hashedCHash : ℝ := max 1 ((hashedLambda + 1) * (1024 * 18 * (2 : ℝ) ^ (20 : ℕ)) ^ 2)

lemma hashedZeta_pos : 0 < hashedZeta := by unfold hashedZeta; positivity
lemma hashedCHol_pos : 0 < hashedCHol := div_pos (Real.log_pos one_lt_two) (by have := hashedZeta_pos; positivity)
lemma hashedLambda_ge1 : 1 ≤ hashedLambda := by unfold hashedLambda; norm_num

lemma hashedLambda_suffices :
    WUP.FeedbackInfo.feedbackGeneralLambda 8 1 1 hashedCHol ≤ hashedLambda := by
  have hz_ge : (2 : ℝ) ^ (-(58 : ℤ)) ≤ hashedZeta := le_rfl
  have hlog2 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have hChol_le : hashedCHol ≤ (2 : ℝ) ^ (56 : ℕ) := by
    unfold hashedCHol
    have h4z : 4 * (2 : ℝ) ^ (-(58 : ℤ)) ≤ 4 * hashedZeta := by linarith
    have h4z_pos : 0 < 4 * (2 : ℝ) ^ (-(58 : ℤ)) := by positivity
    calc Real.log 2 / (4 * hashedZeta)
        ≤ 1 / (4 * (2 : ℝ) ^ (-(58 : ℤ))) :=
          div_le_div₀ zero_le_one hlog2 h4z_pos h4z
      _ = (2 : ℝ) ^ (56 : ℕ) := by norm_num
  unfold hashedLambda
  unfold WUP.FeedbackInfo.feedbackGeneralLambda WUP.FeedbackInfo.feedbackNoiseConst
  dsimp only
  refine max_le (by norm_num) ?_
  have hC1 : max (18 * (4 : ℝ) ^ 2 * 1) (4 * hashedCHol / 32) ≤ (2 : ℝ) ^ (53 : ℕ) := by
    refine max_le (by norm_num) ?_
    have : (2 : ℝ) ^ (56 : ℕ) / 8 = (2 : ℝ) ^ (53 : ℕ) := by norm_num
    linarith
  have hCR : max (18 * (4 : ℝ) ^ 2 * 1) (4 * hashedCHol / 32) +
      3 * ((8 : ℝ) + 1) / 512 + 1 * (1 / (16 * (1 + (1 : ℝ)))) ^ 2 / 512 + 1 / 512 ≤
      (2 : ℝ) ^ (54 : ℕ) := by
    have h53 : (2 : ℝ) ^ (53 : ℕ) + 1 ≤ (2 : ℝ) ^ (54 : ℕ) := by norm_num
    linarith
  have hexp8 : Real.exp 8 ≤ (2 : ℝ) ^ (13 : ℕ) := by
    have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he3 8).trans (by norm_num)
  have hmax1 : max (1 : ℝ) (1 / 1024) = 1 := max_eq_left (by norm_num)
  rw [hmax1, mul_one]
  have hrad : 8 * Real.exp 8 *
      (max (18 * (4 : ℝ) ^ 2 * 1) (4 * hashedCHol / 32) +
        3 * ((8 : ℝ) + 1) / 512 + 1 * (1 / (16 * (1 + (1 : ℝ)))) ^ 2 / 512 + 1 / 512) ≤
      ((2 : ℝ) ^ (35 : ℕ)) ^ 2 := by
    have hmul : 8 * Real.exp 8 ≤ (2 : ℝ) ^ (16 : ℕ) := by
      have : 8 * (2 : ℝ) ^ (13 : ℕ) = (2 : ℝ) ^ (16 : ℕ) := by norm_num
      linarith
    have hnn : 0 ≤ max (18 * (4 : ℝ) ^ 2 * 1) (4 * hashedCHol / 32) +
        3 * ((8 : ℝ) + 1) / 512 + 1 * (1 / (16 * (1 + (1 : ℝ)))) ^ 2 / 512 + 1 / 512 := by
      have : (0 : ℝ) ≤ max (18 * (4 : ℝ) ^ 2 * 1) (4 * hashedCHol / 32) := le_trans (by norm_num) (le_max_left _ _)
      linarith
    calc 8 * Real.exp 8 * _ ≤ (2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ (54 : ℕ) :=
          mul_le_mul hmul hCR hnn (by positivity)
      _ = ((2 : ℝ) ^ (35 : ℕ)) ^ 2 := by norm_num
  have hCfb : Real.sqrt (8 * Real.exp 8 *
      (max (18 * (4 : ℝ) ^ 2 * 1) (4 * hashedCHol / 32) +
        3 * ((8 : ℝ) + 1) / 512 + 1 * (1 / (16 * (1 + (1 : ℝ)))) ^ 2 / 512 + 1 / 512)) ≤
      (2 : ℝ) ^ (35 : ℕ) :=
    (Real.sqrt_le_sqrt hrad).trans (by rw [Real.sqrt_sq (by positivity)])
  have hrt : Real.sqrt (3 * ((8 : ℝ) + 1) / 1024) ≤ 1 := by
    refine (Real.sqrt_le_sqrt (by norm_num : 3 * ((8 : ℝ) + 1) / 1024 ≤ 1)).trans (by simp)
  have hbase : 8192 * (2 * Real.sqrt (8 * Real.exp 8 *
      (max (18 * (4 : ℝ) ^ 2 * 1) (4 * hashedCHol / 32) +
        3 * ((8 : ℝ) + 1) / 512 + 1 * (1 / (16 * (1 + (1 : ℝ)))) ^ 2 / 512 + 1 / 512)) +
      Real.sqrt (3 * ((8 : ℝ) + 1) / 1024)) ≤ (2 : ℝ) ^ (50 : ℕ) := by
    have : 8192 * (2 * (2 : ℝ) ^ (35 : ℕ) + 1) ≤ (2 : ℝ) ^ (50 : ℕ) := by norm_num
    linarith
  have hbase_nn : 0 ≤ 8192 * (2 * Real.sqrt (8 * Real.exp 8 *
      (max (18 * (4 : ℝ) ^ 2 * 1) (4 * hashedCHol / 32) +
        3 * ((8 : ℝ) + 1) / 512 + 1 * (1 / (16 * (1 + (1 : ℝ)))) ^ 2 / 512 + 1 / 512)) +
      Real.sqrt (3 * ((8 : ℝ) + 1) / 1024)) := by positivity
  calc _ ≤ ((2 : ℝ) ^ (50 : ℕ)) ^ 2 := pow_le_pow_left₀ hbase_nn hbase 2
    _ = (2 : ℝ) ^ (100 : ℕ) := by norm_num

lemma hashedCStar_ge1 : 1 ≤ hashedCStar := by unfold hashedCStar; norm_num
lemma hashedCHash_ge1 : 1 ≤ hashedCHash := le_max_left _ _

lemma hashedZeta_bound :
    (192 * Real.exp 1 * hashedZeta) ^ ((1 : ℝ) / 12) ≤ (2 : ℝ) ^ (-2 * (1 : ℝ) - 2) := by
  have h1 : 192 * Real.exp 1 * hashedZeta ≤ (2 : ℝ) ^ (-(48 : ℤ)) := by
    have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    unfold hashedZeta
    norm_num
    linarith
  refine (Real.rpow_le_rpow (by have := hashedZeta_pos; positivity) h1
    (by norm_num : 0 ≤ (1 : ℝ) / 12)).trans ?_
  rw [← Real.rpow_intCast (2 : ℝ) (-48), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : ((-48 : ℤ) : ℝ) * ((1 : ℝ) / 12) = -2 * (1 : ℝ) - 2 := by norm_num
  rw [hexp]

/-- Concrete parameters for the CountSketch hashed feedback protocol on filtered tests. -/
structure HashedRunParams (n K M q X : ℕ) (W : ℝ) where
  g : ℕ := Nat.clog 2 (X ^ 2)
  r : ℕ := 18 * 2 ^ 20 * q * Nat.clog 2 (X ^ 2)
  s : ℕ := WUP.InfoGain.rotStep (18 * 2 ^ 20 * q * Nat.clog 2 (X ^ 2)) (1 / 2)
  B : ℕ := ⌈hashedLambda * (WUP.InfoGain.rotStep (18 * 2 ^ 20 * q * Nat.clog 2 (X ^ 2)) (1 / 2) : ℝ)⌉₊

def mkHashedParams (n K M q X : ℕ) (W : ℝ) : HashedRunParams n K M q X W := {}

def hashedUStar (n K M q X : ℕ) (W : ℝ) : ℝ :=
  1 / Real.sqrt (32768 * ((mkHashedParams n K M q X W).r : ℝ))

def hashedStepU (n K M q X : ℕ) (W : ℝ)
    (k : Fin ((mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1)) : ℝ :=
  let hp := mkHashedParams n K M q X W
  if k.val = 0 then (2 : ℝ) ^ (-(hp.g : ℤ)) * hashedUStar n K M q X W
  else (2 : ℝ) ^ (-((hp.g - 1 - (k.val - 1) / hp.s : ℕ) : ℤ)) * hashedUStar n K M q X W

def hashedStepU_nat (n K M q X : ℕ) (W : ℝ) (k : ℕ) : ℝ :=
  let hp := mkHashedParams n K M q X W
  if hk : k < hp.g * hp.s + 1 then hashedStepU n K M q X W ⟨k, hk⟩
  else hashedUStar n K M q X W

def hashedStepBins (n K M q X : ℕ) (W : ℝ) (k : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (n * K + Nat.ceil (Real.logb 2 (1 / hashedStepU_nat n K M q X W k)))

def hashedStepPow4 (n K M q X : ℕ) (W : ℝ) (k : ℕ) : ℕ :=
  Nat.clog 4 ⌈W * (hashedStepU_nat n K M q X W k) ^ 2 /
    (32 * hashedZeta * (hashedStepBins n K M q X W k : ℝ))⌉₊

def hashedStepSlots (n K M q X : ℕ) (W : ℝ) (k : ℕ) : ℕ :=
  4 ^ hashedStepPow4 n K M q X W k

lemma hashedStepBins_pos (n K M q X : ℕ) (W : ℝ) (k : ℕ) : 1 ≤ hashedStepBins n K M q X W k :=
  Nat.one_le_pow _ 2 Nat.zero_lt_two

lemma hashedStepSlots_pos (n K M q X : ℕ) (W : ℝ) (k : ℕ) : 1 ≤ hashedStepSlots n K M q X W k :=
  Nat.one_le_pow _ 4 (by norm_num)

lemma hashedStepSlots_isLeastPowFour (n K M q X : ℕ) (W : ℝ) (k : ℕ)
    (hW : 0 ≤ W) :
    IsLeastPowFourSlotCount W (hashedStepU_nat n K M q X W k) hashedZeta
      (hashedStepBins n K M q X W k) (hashedStepSlots n K M q X W k) := by
  let x : ℝ := W * (hashedStepU_nat n K M q X W k) ^ 2 /
    (32 * hashedZeta * (hashedStepBins n K M q X W k : ℝ))
  have hden : 0 < 32 * hashedZeta * (hashedStepBins n K M q X W k : ℝ) := by
    have h1 := hashedZeta_pos
    have h2 : (0 : ℝ) < (hashedStepBins n K M q X W k : ℝ) := by exact_mod_cast hashedStepBins_pos n K M q X W k
    positivity
  refine ⟨hashedStepPow4 n K M q X W k, rfl, ?_, ?_⟩
  · have h1 : x ≤ (4 ^ hashedStepPow4 n K M q X W k : ℝ) :=
      (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 4) ⌈x⌉₊)
    have hLpos : (0 : ℝ) < ((4 ^ hashedStepPow4 n K M q X W k : ℕ) : ℝ) := by positivity
    dsimp only [hashedStepSlots]
    rw [div_le_iff₀ hLpos]
    have h2 := mul_le_mul_of_nonneg_left h1 hden.le
    dsimp only [x] at h2
    rw [mul_div_cancel₀ _ hden.ne'] at h2
    push_cast at h2 ⊢; linarith
  · intro m' hm'
    have hlt_nat : 4 ^ m' < ⌈x⌉₊ := by
      by_contra hge; push Not at hge
      have hclog : hashedStepPow4 n K M q X W k ≤ m' :=
        (Nat.clog_le_iff_le_pow (by norm_num : 1 < 4)).mpr hge
      omega
    have hlt_r : ((4 ^ m' : ℕ) : ℝ) < x := Nat.lt_ceil.mp hlt_nat
    have h4m_pos : (0 : ℝ) < ((4 ^ m' : ℕ) : ℝ) := by positivity
    rw [lt_div_iff₀ h4m_pos]
    have h2 := mul_lt_mul_of_pos_left hlt_r hden
    dsimp only [x] at h2
    rw [mul_div_cancel₀ _ hden.ne'] at h2
    linarith

/-- Bridge between `FeedbackInfo.signFullMean` and `CountSketch.condExpectSq` on the mapped sign
    array of `multiSlotLaw`. -/
lemma signFullMean_sq_eq_condExpectSq {M k L : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ) (hk : 1 ≤ k)
    (ω : MState d) (S_len : ℕ) (e : Fin S_len ≃ Fin L × Fin M) (q : Fin S_len) :
    let P := multiSlotLaw F R lam hk L ω
    let enc : (Fin L → SlotOutcome M k) → (Fin S_len → Bool) :=
      fun traj r => WUP.FeedbackInfo.boolToQubit.symm (slotSignBit (traj (e r).1) (e r).2)
    let Q := probMap enc P
    probExpect Q (fun y => (WUP.FeedbackInfo.signFullMean Q q (fun r' => y r'.1)) ^ 2) =
      condExpectSq P (fun traj => slotSignOut (traj (e q).1) (e q).2) (otherSlotSigns (e q).1 (e q).2) := by
  intro P enc Q
  let t₀ := (e q).1
  let i₀ := (e q).2
  -- Bijection between `{r' // r' ≠ q} → Bool` and `{p // p ≠ (t₀, i₀)} → Qubit`
  let eRestIdx : {r' : Fin S_len // r' ≠ q} ≃ {p : Fin L × Fin M // p ≠ (t₀, i₀)} :=
    { toFun := fun r' => ⟨e r'.1, fun h => r'.2 (e.injective h)⟩
      invFun := fun p => ⟨e.symm p.1, fun h => p.2 (by have h1 := congrArg e h; simpa [t₀, i₀] using h1)⟩
      left_inv := fun ⟨r', _⟩ => Subtype.ext (e.symm_apply_apply r')
      right_inv := fun ⟨p, _⟩ => Subtype.ext (e.apply_symm_apply p) }
  let eRest : ({r' : Fin S_len // r' ≠ q} → Bool) ≃ ({p : Fin L × Fin M // p ≠ (t₀, i₀)} → Qubit) :=
    { toFun := fun y_rest p => WUP.FeedbackInfo.boolToQubit (y_rest (eRestIdx.symm p))
      invFun := fun z_rest r' => WUP.FeedbackInfo.boolToQubit.symm (z_rest (eRestIdx r'))
      left_inv := fun y_rest => funext fun r' => by simp [eRestIdx]
      right_inv := fun z_rest => funext fun p => by simp [eRestIdx] }
  let eBool : (Fin S_len → Bool) ≃ Bool × ({r' : Fin S_len // r' ≠ q} → Bool) :=
    { toFun := fun y => (y q, fun r' => y r'.1)
      invFun := fun p j => if h : j = q then p.1 else p.2 ⟨j, h⟩
      left_inv := fun y => funext fun j => by
        by_cases hj : j = q
        · subst hj; simp
        · simp [hj]
      right_inv := fun ⟨b, yr⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
  have hfiber_prob : ∀ (y_rest : {r' : Fin S_len // r' ≠ q} → Bool) (b : Bool),
      (Q (eBool.symm (b, y_rest)) : ℝ) =
      probEvent P (fun traj => otherSlotSigns t₀ i₀ traj = eRest y_rest ∧
        slotSignBit (traj t₀) i₀ = WUP.FeedbackInfo.boolToQubit b) := by
    intro y_rest b
    dsimp only [Q]; rw [probMap_apply]; unfold probEvent
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext traj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨funext fun ⟨p, hp⟩ => ?_, ?_⟩
      · have hr := congrFun h (e.symm p)
        have hne : e.symm p ≠ q := fun hc => hp (by have h1 := congrArg e hc; simpa [t₀, i₀] using h1)
        dsimp only [enc, eBool, Equiv.coe_fn_symm_mk] at hr
        simp only [hne, ↓reduceDIte, e.apply_symm_apply] at hr
        change slotSignBit (traj p.1) p.2 = WUP.FeedbackInfo.boolToQubit (y_rest ⟨e.symm p, hne⟩)
        rw [← hr]; simp
      · have hr := congrFun h q
        dsimp only [enc, eBool, Equiv.coe_fn_symm_mk] at hr
        simp only [↓reduceDIte] at hr
        rw [← hr]; simp [t₀, i₀]
    · rintro ⟨hrest, hbit⟩
      funext r
      by_cases hr : r = q
      · subst hr; dsimp only [enc, eBool, Equiv.coe_fn_symm_mk]; simp only [↓reduceDIte]
        rw [hbit]; simp
      · dsimp only [enc, eBool, Equiv.coe_fn_symm_mk]; simp only [hr, ↓reduceDIte]
        have hp := congrFun hrest ⟨e r, fun hc => hr (e.injective hc)⟩
        dsimp only [otherSlotSigns, eRest, Equiv.coe_fn_mk, eRestIdx] at hp
        have hsym : eRestIdx.symm ⟨e r, fun hc => hr (e.injective hc)⟩ = ⟨r, hr⟩ :=
          Subtype.ext (e.symm_apply_apply r)
        rw [hsym] at hp
        rw [hp]; simp
  have hsum_split : ∀ y_rest : {r' : Fin S_len // r' ≠ q} → Bool,
      let p0 := (Q (eBool.symm (false, y_rest)) : ℝ)
      let p1 := (Q (eBool.symm (true, y_rest)) : ℝ)
      p0 + p1 = probEvent P (fun traj => otherSlotSigns t₀ i₀ traj = eRest y_rest) ∧
      p1 - p0 = ∑ traj ∈ Finset.univ.filter (fun traj => otherSlotSigns t₀ i₀ traj = eRest y_rest),
        (P traj : ℝ) * slotSignOut (traj t₀) i₀ := by
    intro y_rest p0 p1
    have hp0 := hfiber_prob y_rest false
    have hp1 := hfiber_prob y_rest true
    have hT : WUP.FeedbackInfo.boolToQubit true = (0 : Qubit) := rfl
    have hF : WUP.FeedbackInfo.boolToQubit false = (1 : Qubit) := rfl
    rw [hF] at hp0; rw [hT] at hp1
    have hpart : ∀ g : (Fin L → SlotOutcome M k) → ℝ,
        ∑ traj ∈ Finset.univ.filter (fun traj => otherSlotSigns t₀ i₀ traj = eRest y_rest), g traj =
        (∑ traj ∈ Finset.univ.filter (fun traj => otherSlotSigns t₀ i₀ traj = eRest y_rest ∧ slotSignBit (traj t₀) i₀ = 0), g traj) +
        (∑ traj ∈ Finset.univ.filter (fun traj => otherSlotSigns t₀ i₀ traj = eRest y_rest ∧ slotSignBit (traj t₀) i₀ = 1), g traj) := by
      intro g
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun traj => otherSlotSigns t₀ i₀ traj = eRest y_rest)
        (fun traj => slotSignBit (traj t₀) i₀ = 0)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext traj; simp [Finset.mem_filter]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext traj; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hq : ¬slotSignBit (traj t₀) i₀ = 0 ↔ slotSignBit (traj t₀) i₀ = 1 := by
          generalize slotSignBit (traj t₀) i₀ = b; fin_cases b <;> decide
        rw [hq]
    constructor
    · dsimp only [p0, p1]; unfold probEvent at hp0 hp1 ⊢
      rw [hp0, hp1, hpart (fun traj => (P traj : ℝ)), add_comm]
    · dsimp only [p0, p1]; rw [hpart (fun traj => (P traj : ℝ) * slotSignOut (traj t₀) i₀), hp0, hp1]
      unfold probEvent
      have hs0 : ∑ traj ∈ Finset.univ.filter (fun traj => otherSlotSigns t₀ i₀ traj = eRest y_rest ∧ slotSignBit (traj t₀) i₀ = 0),
            (P traj : ℝ) * slotSignOut (traj t₀) i₀ =
          ∑ traj ∈ Finset.univ.filter (fun traj => otherSlotSigns t₀ i₀ traj = eRest y_rest ∧ slotSignBit (traj t₀) i₀ = 0),
            (P traj : ℝ) := by
        refine Finset.sum_congr rfl fun traj htraj => ?_
        rw [← qubitSign_slotSignBit, (Finset.mem_filter.mp htraj).2.2]
        simp [WUP.WeakMeasurement.qubitSign]
      have hs1 : ∑ traj ∈ Finset.univ.filter (fun traj => otherSlotSigns t₀ i₀ traj = eRest y_rest ∧ slotSignBit (traj t₀) i₀ = 1),
            (P traj : ℝ) * slotSignOut (traj t₀) i₀ =
          - ∑ traj ∈ Finset.univ.filter (fun traj => otherSlotSigns t₀ i₀ traj = eRest y_rest ∧ slotSignBit (traj t₀) i₀ = 1),
            (P traj : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun traj htraj => ?_
        rw [← qubitSign_slotSignBit, (Finset.mem_filter.mp htraj).2.2]
        simp [WUP.WeakMeasurement.qubitSign]
      rw [hs0, hs1]; ring
  unfold probExpect condExpectSq
  rw [← Equiv.sum_comp eBool.symm, Fintype.sum_prod_type, Finset.sum_comm, ← Equiv.sum_comp eRest]
  refine Finset.sum_congr rfl fun y_rest _ => ?_
  rw [Fintype.sum_bool]
  have h1 : (fun r' : {j : Fin S_len // j ≠ q} => eBool.symm (true, y_rest) r'.1) = y_rest := by
    funext ⟨j, hj⟩; simp [eBool, hj]
  have h0 : (fun r' : {j : Fin S_len // j ≠ q} => eBool.symm (false, y_rest) r'.1) = y_rest := by
    funext ⟨j, hj⟩; simp [eBool, hj]
  dsimp only
  rw [h1, h0, ← add_mul, add_comm ((Q (eBool.symm (true, y_rest)) : ℝ))]
  have hs := hsum_split y_rest
  dsimp only [WUP.FeedbackInfo.signFullMean, condMean]
  change ((Q (eBool.symm (false, y_rest)) : ℝ) + (Q (eBool.symm (true, y_rest)) : ℝ)) *
      (if (Q (eBool.symm (false, y_rest)) : ℝ) + (Q (eBool.symm (true, y_rest)) : ℝ) = 0 then 0
       else ((Q (eBool.symm (true, y_rest)) : ℝ) - (Q (eBool.symm (false, y_rest)) : ℝ)) /
         ((Q (eBool.symm (false, y_rest)) : ℝ) + (Q (eBool.symm (true, y_rest)) : ℝ))) ^ 2 = _
  rw [hs.1, hs.2]

/-- State-independent CountSketch hashed feedback specification on filtered tests `(R', D')`. -/
def hashedFeedbackSpec {n K M q X : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hD_ge : ∀ i, R' i ^ 2 ≤ D' i) :
    StateIndepFeedbackSpec (Fin K → QubitVec n)
      (mkHashedParams n K M q X W).r
      (mkHashedParams n K M q X W).g
      M
      (mkHashedParams n K M q X W).B
      (1 / 2) where
  N_cnt := fun k _ => hashedStepSlots n K M q X W k
  hN_cnt := fun k _ => hashedStepSlots_pos n K M q X W k
  M_cell := fun k _ =>
    max 1 ⌈Real.sqrt ((M : ℝ) * (hashedStepSlots n K M q X W k : ℝ) /
      ((hashedStepU_nat n K M q X W k) ^ 2 * W))⌉₊
  hM_cell := fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  u := hashedStepU n K M q X W
  hu_pos := fun k => by
    have hX2 : 2 ≤ X := by
      have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
      omega
    have hg1 : 1 ≤ Nat.clog 2 (X ^ 2) :=
      Nat.clog_pos (by norm_num) (by nlinarith : 1 < X ^ 2)
    have hr_pos : (0 : ℝ) < ((mkHashedParams n K M q X W).r : ℝ) := by
      dsimp only [mkHashedParams]
      have : 0 < 18 * 2 ^ 20 * q * Nat.clog 2 (X ^ 2) := by positivity
      exact_mod_cast this
    have hu_star_pos : 0 < hashedUStar n K M q X W := by
      unfold hashedUStar; positivity
    unfold hashedStepU; split_ifs <;> positivity
  d_mult := fun _ _ => 1
  hd_mult_pos := fun _ _ _ => rfl
  hd_mult_bound := fun _ _ => by norm_num
  RawOut := fun k => Fin (hashedStepSlots n K M q X W k) → SlotOutcome M (hashedStepBins n K M q X W k)
  instFintypeRaw := fun _ => inferInstance
  instDecEqRaw := fun _ => Classical.decEq _
  instNonemptyRaw := fun k =>
    ⟨fun _ => (fun _ => ⟨0, by have := hashedStepBins_pos n K M q X W k; omega⟩, fun _ => 0, fun _ => 0, fun _ => 0)⟩
  shotPOVM := fun k y_past =>
    let hp := mkHashedParams n K M q X W
    let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i => mkQuantumTestOfRD (R' i) (D' i) (hD_ge i)
    let uk := hashedStepU n K M q X W k
    let Lk := hashedStepSlots n K M q X W k.val
    let F_k : HermitianMat (Fin K → QubitVec n) ℂ :=
      if k.val = 0 then 0
      else
        let y_ext : Fin (hp.g * hp.s + 1) → Fin M → ℝ :=
          fun j i => if hj : j.val < k.val then y_past ⟨j.val, hj⟩ i else 0
        WUP.FeedbackInfo.feedbackFieldOp tests uk (1 / 2)
          (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext k)
    multiSlotPOVM F_k R' (2 * uk / Real.sqrt (Lk : ℝ)) (hashedStepBins_pos n K M q X W k.val) Lk
  decode := fun k traj idx =>
    let Lk := hashedStepSlots n K M q X W k
    let eShot : (Σ _i : Fin M, Fin Lk) ≃ Fin (∑ _i : Fin M, Lk) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
    let p := eShot.symm idx
    WUP.FeedbackInfo.boolToQubit.symm (slotSignBit (traj p.2) p.1)

/-- Concrete `FreshReplayChannel` for `hashedFeedbackSpec` mixing over `(j > 0, slot t < L_j)` with
    weights `π_j / L_j`, matching `∑_{j > 0} π_j multiSlotReplay F_j R' (2 u_j / √L_j) L_j ω`! -/
def hashedReplayChannelOfRecord {n K M q X : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hD_ge : ∀ i, R' i ^ 2 ≤ D' i)
    (rec : WUP.FeedbackInfo.DepPrefix (hashedFeedbackSpec (W := W) hM hq hX R' D' hD_ge).StepOut
      ((mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1)) :
    FreshReplayChannel (Fin K → QubitVec n) :=
  let hp := mkHashedParams n K M q X W
  let T := hp.g * hp.s
  let S := hashedFeedbackSpec (W := W) hM hq hX R' D' hD_ge
  let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i => mkQuantumTestOfRD (R' i) (D' i) (hD_ge i)
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hg1 : 1 ≤ hp.g := Nat.clog_pos (by norm_num) (by nlinarith : 1 < X ^ 2)
  have hgr : hp.g ≤ hp.r := by
    dsimp only [hp, mkHashedParams]
    have : 1 ≤ 18 * 2 ^ 20 * q := by omega
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hsched := WUP.InfoGain.circular_rotation_schedule hp.r hp.g (1 / 2) hg1 hgr (by norm_num) (by norm_num)
  let MixIdx := Σ j' : Fin T, Fin (hashedStepSlots n K M q X W (j'.val + 1))
  let eMix : Fin (Fintype.card MixIdx) ≃ MixIdx := (Fintype.equivFin MixIdx).symm
  let piW : Fin T → ℝ := fun j' =>
    WUP.InfoGain.rotp hp.r hp.g (1 / 2) ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ ⟨hp.g, Nat.lt_succ_self hp.g⟩ /
      WUP.InfoGain.rotP hp.r hp.g (1 / 2) ⟨T, Nat.lt_succ_self T⟩ ⟨hp.g, Nat.lt_succ_self hp.g⟩
  let wDist : ProbDistribution (Fin (Fintype.card MixIdx)) :=
    ProbDistribution.mk'
      (fun idx => piW (eMix idx).1 / (hashedStepSlots n K M q X W ((eMix idx).1.val + 1) : ℝ))
      (fun idx => div_nonneg
        (hsched.2.2.2.2.2.1 ⟨(eMix idx).1.val + 1, Nat.succ_lt_succ (eMix idx).1.isLt⟩ (Nat.succ_pos _)).1
        (Nat.cast_nonneg _))
      (by
        rw [Equiv.sum_comp eMix (fun p : MixIdx => piW p.1 / (hashedStepSlots n K M q X W (p.1.val + 1) : ℝ))]
        rw [Fintype.sum_sigma]
        have hinner : ∀ j' : Fin T,
            ∑ _t : Fin (hashedStepSlots n K M q X W (j'.val + 1)),
              piW j' / (hashedStepSlots n K M q X W (j'.val + 1) : ℝ) = piW j' := fun j' => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hpos : (0 : ℝ) < (hashedStepSlots n K M q X W (j'.val + 1) : ℝ) := by
            exact_mod_cast hashedStepSlots_pos n K M q X W (j'.val + 1)
          field_simp [hpos.ne']
        simp_rw [hinner]
        have hbij : ∑ j' : Fin T, piW j' =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              WUP.InfoGain.rotp hp.r hp.g (1 / 2) j ⟨hp.g, Nat.lt_succ_self hp.g⟩ /
                WUP.InfoGain.rotP hp.r hp.g (1 / 2) ⟨T, Nat.lt_succ_self T⟩ ⟨hp.g, Nat.lt_succ_self hp.g⟩ := by
          refine Finset.sum_bij (fun j' _ => ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)
            (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩)
            (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun j hj => ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
              Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
            (fun _ _ => rfl)
        rw [hbij]; exact hsched.2.2.2.2.2.2)
  { m_mix := Fintype.card MixIdx
    weights := wDist
    m_rep := M
    F_op := fun idx =>
      let j' := (eMix idx).1
      let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
      let y_ext : Fin (T + 1) → Fin M → ℝ :=
        fun k i => if hk : k.val < j.val then S.stepReadout k (WUP.FeedbackInfo.depGet k.val k.isLt rec) i else 0
      WUP.FeedbackInfo.feedbackFieldOp tests (hashedStepU n K M q X W j) (1 / 2)
        (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext j)
    R_op := R'
    u_step := fun idx =>
      let j' := (eMix idx).1
      let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
      2 * hashedStepU n K M q X W j / Real.sqrt (hashedStepSlots n K M q X W j.val : ℝ)
    slotIdx := fun idx => (eMix idx).2.val }

lemma hashedReplayChannelOfRecord_exp_val {n K M q X : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hD_ge : ∀ i, R' i ^ 2 ≤ D' i)
    (rec : WUP.FeedbackInfo.DepPrefix (hashedFeedbackSpec (W := W) hM hq hX R' D' hD_ge).StepOut
      ((mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1))
    (ω : MState (Fin K → QubitVec n)) (i : Fin M) :
    let hp := mkHashedParams n K M q X W
    let S := hashedFeedbackSpec (W := W) hM hq hX R' D' hD_ge
    let P := S.toFeedbackProtocol ω
    let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i' => mkQuantumTestOfRD (R' i') (D' i') (hD_ge i')
    ((hashedReplayChannelOfRecord (W := W) hM hq hX R' D' hD_ge rec).apply ω).exp_val (R' i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (hp.g * hp.s + 1) => 0 < j.val),
        P.piWeight j *
          (multiSlotReplay
            (WUP.FeedbackInfo.feedbackFieldOp tests (hashedStepU n K M q X W j) (1 / 2)
              (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2))
                (fun k i' => if hk : k.val < j.val then P.yPastOf rec j ⟨k.val, hk⟩ i' else 0) j))
            R' (2 * hashedStepU n K M q X W j / Real.sqrt (hashedStepSlots n K M q X W j.val : ℝ))
            (hashedStepSlots n K M q X W j.val) (hashedStepSlots_pos n K M q X W j.val) ω).exp_val (R' i) := by
  intro hp S P tests
  rw [FreshReplayChannel.apply, mixMState_exp_val]
  let T := hp.g * hp.s
  let MixIdx := Σ j' : Fin T, Fin (hashedStepSlots n K M q X W (j'.val + 1))
  let eMix : Fin (Fintype.card MixIdx) ≃ MixIdx := (Fintype.equivFin MixIdx).symm
  let fMix : MixIdx → ℝ := fun p =>
    let j : Fin (T + 1) := ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩
    let y_ext : Fin (T + 1) → Fin M → ℝ :=
      fun k i' => if hk : k.val < j.val then S.stepReadout k (WUP.FeedbackInfo.depGet k.val k.isLt rec) i' else 0
    ((WUP.InfoGain.rotp hp.r hp.g (1 / 2) j ⟨hp.g, Nat.lt_succ_self hp.g⟩ /
        WUP.InfoGain.rotP hp.r hp.g (1 / 2) ⟨T, Nat.lt_succ_self T⟩ ⟨hp.g, Nat.lt_succ_self hp.g⟩) /
      (hashedStepSlots n K M q X W j.val : ℝ)) *
      (slotReplayState
        (WUP.FeedbackInfo.feedbackFieldOp tests (hashedStepU n K M q X W j) (1 / 2)
          (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext j))
        R' (2 * hashedStepU n K M q X W j / Real.sqrt (hashedStepSlots n K M q X W j.val : ℝ)) ω p.2.val).exp_val (R' i)
  change ∑ idx : Fin (Fintype.card MixIdx), fMix (eMix idx) = _
  rw [Equiv.sum_comp eMix fMix]
  dsimp only [fMix]
  rw [Fintype.sum_sigma]
  refine Finset.sum_bij (fun j' _ => ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)
    (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩)
    (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun j hj => ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
      Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
    (fun j' _ => ?_)
  rw [multiSlotReplay_exp_val]
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [div_eq_mul_inv]
  rfl

private lemma multiSlotReplay_one_exp_val {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    {L : ℕ} (hLpos : 1 ≤ L) (hL1 : L = 1) (ω : MState d) (A : HermitianMat d ℂ) :
    (multiSlotReplay F R (u / Real.sqrt (L : ℝ)) L hLpos ω).exp_val A =
      (replayState F R u ω).exp_val A := by
  subst hL1
  rw [multiSlotReplay_exp_val]
  simp [slotReplayState, slotInputState]

set_option maxHeartbeats 2400000 in
open scoped Matrix.Norms.L2Operator in
private lemma hashedRun_rates {n K M q X : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hW0 : 0 < W) (hWM : W ≤ (M : ℝ))
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hR_norm : ∀ i, ‖(R' i).mat‖ ≤ 1 / 2)
    (hD_ge : ∀ i, R' i ^ 2 ≤ D' i)
    (hD_sum : ∑ i : Fin M, D' i ≤ (W / 4) • (1 : HermitianMat (Fin K → QubitVec n) ℂ)) :
    let hp := mkHashedParams n K M q X W
    let u_star := hashedUStar n K M q X W
    let S := hashedFeedbackSpec (W := W) hM hq hX R' D' hD_ge
    let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i => mkQuantumTestOfRD (R' i) (D' i) (hD_ge i)
    ∀ ω : MState (Fin K → QubitVec n),
      let P := S.toFeedbackProtocol ω
      let b : Fin M → ℝ := fun i => ω.exp_val (R' i)
      let σ_step : ∀ j : Fin (hp.g * hp.s + 1), (Fin j.val → Fin M → ℝ) → MState (Fin K → QubitVec n) := fun j y_past =>
        if j.val = 0 then ω
        else
          let y_ext : Fin (hp.g * hp.s + 1) → Fin M → ℝ :=
            fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
          let F_j := WUP.FeedbackInfo.feedbackFieldOp tests (hashedStepU n K M q X W j) (1 / 2)
            (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext j)
          multiSlotReplay F_j R' (2 * hashedStepU n K M q X W j / Real.sqrt (hashedStepSlots n K M q X W j.val : ℝ))
            (hashedStepSlots n K M q X W j.val) (hashedStepSlots_pos n K M q X W j.val) ω
      let mBar : WUP.FeedbackInfo.DepPrefix P.StepOut (hp.g * hp.s + 1) → Fin M → ℝ := fun h i =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin (hp.g * hp.s + 1) => 0 < j.val),
          P.piWeight j * (σ_step j (P.yPastOf h j)).exp_val (R' i)
      probExpect P.stepLaw (fun h => WUP.InfoGain.vecNormSq (fun i => mBar h i - b i)) ≤
        (2 : ℝ) ^ (-(20 : ℤ)) * W / (q : ℝ) ∧
      ∀ i : Fin M, probEvent P.stepLaw (fun h => (1 / 32 : ℝ) < |P.hHat u_star h i - mBar h i|) ≤ 1 / (X : ℝ) := by
    intro hp u_star S tests
    let d := Fin K → QubitVec n
    have hsum_R2_le : ∑ i : Fin M, R' i ^ 2 ≤ (W / 4) • (1 : HermitianMat d ℂ) :=
      (Finset.sum_le_sum fun i _ => hD_ge i).trans hD_sum
    have htests_R : ∀ i, (tests i).R = R' i := fun i => (mkQuantumTestOfRD_R_D (R' i) (D' i) (hD_ge i)).1
    have htests_D : ∀ i, (tests i).D = D' i := fun i => (mkQuantumTestOfRD_R_D (R' i) (D' i) (hD_ge i)).2
    have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
    have hg1 : 1 ≤ hp.g := Nat.clog_pos (by norm_num) (by nlinarith : 1 < X ^ 2)
    have hgr : hp.g ≤ hp.r := by
      dsimp only [hp, mkHashedParams]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hr1 : 1 ≤ hp.r := le_trans hg1 hgr
    have hr_pos : (0 : ℝ) < (hp.r : ℝ) := Nat.cast_pos.mpr hr1
    have hγ0 : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    have hγ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have hs_bds := WUP.InfoGain.rotStep_bounds hr1 hγ0 hγ1
    have hs_pos_nat : 0 < hp.s := hs_bds.1
    have hs_pos : (0 : ℝ) < (hp.s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
    have hs_ge : 512 * (hp.r : ℝ) ≤ (hp.s : ℝ) := by
      have h1 := hs_bds.2.1; change 256 * ((hp.r : ℝ) / (1 / 2)) ≤ (hp.s : ℝ) at h1; linarith
    have hs_le : (hp.s : ℝ) ≤ 1024 * (hp.r : ℝ) := by
      have h1 := hs_bds.2.2; change (hp.s : ℝ) ≤ 512 * ((hp.r : ℝ) / (1 / 2)) at h1; linarith
    have hu_star_pos : 0 < u_star := by unfold u_star hashedUStar; positivity
    have hu_star_sq : u_star ^ 2 = 1 / (32768 * (hp.r : ℝ)) := by
      unfold u_star hashedUStar; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hu_star_sq_10 : u_star ^ 2 ≤ (2 : ℝ) ^ (-(10 : ℤ)) := by
      rw [hu_star_sq]
      have hr1r : (1 : ℝ) ≤ (hp.r : ℝ) := by exact_mod_cast hr1
      rw [show (2 : ℝ) ^ (-(10 : ℤ)) = 1 / 1024 by norm_num]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hu_star_le_32 : u_star ≤ 1 / 32 := by
      have h1 : u_star ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
        refine hu_star_sq_10.trans (by norm_num)
      nlinarith [sq_nonneg (u_star - 1 / 32)]
    have hstepU_le : ∀ k : Fin (hp.g * hp.s + 1), hashedStepU n K M q X W k ≤ u_star := fun k => by
      unfold hashedStepU
      split_ifs
      · have h1 : (2 : ℝ) ^ (-(hp.g : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast, inv_le_one₀ (by positivity)]
          exact one_le_pow₀ (by norm_num)
        nlinarith
      · have h1 : (2 : ℝ) ^ (-((hp.g - 1 - (k.val - 1) / hp.s : ℕ) : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast, inv_le_one₀ (by positivity)]
          exact one_le_pow₀ (by norm_num)
        nlinarith
    have hstepU_pos : ∀ k : Fin (hp.g * hp.s + 1), 0 < hashedStepU n K M q X W k :=
      S.hu_pos
    have hstepU_mono : Monotone (hashedStepU n K M q X W) := by
      intro k₁ k₂ hle
      unfold hashedStepU
      have hpow_mono : ∀ a b : ℕ, b ≤ a → (2 : ℝ) ^ (-(a : ℤ)) ≤ (2 : ℝ) ^ (-(b : ℤ)) := fun a b hba => by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hba)
      by_cases h1 : k₁.val = 0
      · by_cases h2 : k₂.val = 0
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte]
          have hsub : (mkHashedParams n K M q X W).g - 1 - (k₂.val - 1) / (mkHashedParams n K M q X W).s ≤
              (mkHashedParams n K M q X W).g := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
          exact mul_le_mul_of_nonneg_right (hpow_mono (mkHashedParams n K M q X W).g _ hsub) hu_star_pos.le
      · have h2 : k₂.val ≠ 0 := by
          have : k₁.val ≤ k₂.val := hle; omega
        simp only [h1, h2, ↓reduceIte]
        have hdiv : (k₁.val - 1) / (mkHashedParams n K M q X W).s ≤ (k₂.val - 1) / (mkHashedParams n K M q X W).s :=
          Nat.div_le_div_right (by have : k₁.val ≤ k₂.val := hle; omega)
        exact mul_le_mul_of_nonneg_right (hpow_mono _ _ (by omega)) hu_star_pos.le
    have hstepU_last : ∀ j : Fin (hp.g * hp.s + 1), 0 < j.val →
        (j.val - 1) / hp.s = hp.g - 1 → hashedStepU n K M q X W j = u_star := fun j hj hturn => by
      change (j.val - 1) / (mkHashedParams n K M q X W).s = (mkHashedParams n K M q X W).g - 1 at hturn
      unfold hashedStepU; simp only [hj.ne', ↓reduceIte, hturn, Nat.sub_self, Nat.cast_zero,
        neg_zero, zpow_zero, one_mul]; rfl
    have hstepU_step : ∀ k j : Fin (hp.g * hp.s + 1), k < j →
        WUP.InfoGain.pathGram (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) j k ≠ 0 →
        hashedStepU n K M q X W j ≤ 2 * hashedStepU n K M q X W k := by
      intro k j hkj hgram
      have hshare : ∃ c : Fin (hp.g + 1),
          WUP.InfoGain.rotp hp.r hp.g (1 / 2) j c ≠ 0 ∧ WUP.InfoGain.rotp hp.r hp.g (1 / 2) k c ≠ 0 := by
        by_contra hall; push Not at hall
        apply hgram; unfold WUP.InfoGain.pathGram WUP.InfoGain.vecDot
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hjc : WUP.InfoGain.rotp hp.r hp.g (1 / 2) j c = 0
        · simp [hjc]
        · rw [hall c hjc, mul_zero]
      rcases hshare with ⟨c, hjc, hkc⟩
      have hjpos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hkj
      have hj_supp : c.val = (j.val - 1) / hp.s ∨ c.val = (j.val - 1) / hp.s + 1 :=
        (WUP.FeedbackInfo.rotp_row_support_iff hg1 hgr hγ0 hγ1 j hjpos c).mp hjc
      have hpow_step : ∀ a b : ℕ, a ≤ b + 1 → (2 : ℝ) ^ (-(b : ℤ)) ≤ 2 * (2 : ℝ) ^ (-(a : ℤ)) := fun a b hab => by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        have hle : (2 : ℝ) ^ a ≤ 2 * (2 : ℝ) ^ b := by
          calc (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (b + 1) := pow_le_pow_right₀ (by norm_num) hab
            _ = 2 * (2 : ℝ) ^ b := by rw [pow_succ]; ring
        have hpos_a : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
        have hpos_b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hpos_b hpos_a]; linarith
      change (if j.val = 0 then (2 : ℝ) ^ (-(hp.g : ℤ)) * u_star
          else (2 : ℝ) ^ (-((hp.g - 1 - (j.val - 1) / hp.s : ℕ) : ℤ)) * u_star) ≤
        2 * (if k.val = 0 then (2 : ℝ) ^ (-(hp.g : ℤ)) * u_star
          else (2 : ℝ) ^ (-((hp.g - 1 - (k.val - 1) / hp.s : ℕ) : ℤ)) * u_star)
      by_cases hk0 : k.val = 0
      · have hk_eq : k = 0 := Fin.ext hk0
        subst hk_eq
        have hc0 : c.val = 0 := by
          have hkc' : WUP.InfoGain.rotp hp.r hp.g (1 / 2)
              (0 : Fin (hp.g * WUP.InfoGain.rotStep hp.r (1 / 2) + 1)) c ≠ 0 := hkc
          rw [WUP.FeedbackInfo.rotp_zero_coord] at hkc'
          by_contra hne; simp [hne] at hkc'
        have hqj0 : (j.val - 1) / hp.s = 0 := by
          rw [hc0] at hj_supp
          rcases hj_supp with h | h
          · exact h.symm
          · exact absurd h.symm (Nat.succ_ne_zero _)
        simp only [hjpos.ne', Fin.val_zero, ↓reduceIte, hqj0, Nat.sub_zero]
        have h1 := hpow_step hp.g (hp.g - 1) (by omega)
        nlinarith [hu_star_pos]
      · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hk_supp : c.val = (k.val - 1) / hp.s ∨ c.val = (k.val - 1) / hp.s + 1 :=
          (WUP.FeedbackInfo.rotp_row_support_iff hg1 hgr hγ0 hγ1 k hkpos c).mp hkc
        have hq_diff : (j.val - 1) / hp.s ≤ (k.val - 1) / hp.s + 1 := by
          rcases hj_supp with hj1 | hj2 <;> rcases hk_supp with hk1 | hk2 <;> omega
        simp only [hjpos.ne', hk0, ↓reduceIte]
        have h1 := hpow_step (hp.g - 1 - (k.val - 1) / hp.s) (hp.g - 1 - (j.val - 1) / hp.s) (by omega)
        nlinarith [hu_star_pos]
    have hlog_step : ∀ k : Fin (hp.g * hp.s + 1),
        Real.logb 2 (1 / hashedStepU n K M q X W k) ≤ (1 : ℝ) * (hashedStepBins n K M q X W k.val : ℝ) := by
      intro k
      have hk_nat : hashedStepU_nat n K M q X W k.val = hashedStepU n K M q X W k := by
        unfold hashedStepU_nat
        have hlt : k.val < (mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1 := k.isLt
        simp only [hlt, ↓reduceDIte]; rfl
      rw [one_mul, ← hk_nat]
      have h1 : Real.logb 2 (1 / hashedStepU_nat n K M q X W k.val) ≤
          (Nat.ceil (Real.logb 2 (1 / hashedStepU_nat n K M q X W k.val)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (Real.logb 2 (1 / hashedStepU_nat n K M q X W k.val)) ≤
          hashedStepBins n K M q X W k.val :=
        (Nat.le_add_left _ (n * K)).trans (Nat.le_pow_clog (by norm_num) _)
      exact h1.trans (by exact_mod_cast h2)
    have hcard_d : ∀ k : Fin (hp.g * hp.s + 1),
        Fintype.card d ≤ 2 ^ (8 * hashedStepBins n K M q X W k.val) := fun k => by
      have hcard : Fintype.card d = 2 ^ (n * K) := by
        dsimp only [d]
        rw [Fintype.card_fun, Fintype.card_fun, show Fintype.card Qubit = 2 from Fintype.card_fin 2,
          Fintype.card_fin, Fintype.card_fin, ← pow_mul]
      rw [hcard]
      have hle : n * K ≤ hashedStepBins n K M q X W k.val :=
        (Nat.le_add_right (n * K) _).trans (Nat.le_pow_clog (by norm_num) _)
      exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    -- Main theorem helper for any input `ω : MState d`
    have hrun_rates : ∀ ω : MState d,
        let P := S.toFeedbackProtocol ω
        let b : Fin M → ℝ := fun i => ω.exp_val (R' i)
        let σ_step : ∀ j : Fin (hp.g * hp.s + 1), (Fin j.val → Fin M → ℝ) → MState d := fun j y_past =>
          if j.val = 0 then ω
          else
            let y_ext : Fin (hp.g * hp.s + 1) → Fin M → ℝ :=
              fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
            let F_j := WUP.FeedbackInfo.feedbackFieldOp tests (hashedStepU n K M q X W j) (1 / 2)
              (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext j)
            multiSlotReplay F_j R' (2 * hashedStepU n K M q X W j / Real.sqrt (hashedStepSlots n K M q X W j.val : ℝ))
              (hashedStepSlots n K M q X W j.val) (hashedStepSlots_pos n K M q X W j.val) ω
        let mBar : WUP.FeedbackInfo.DepPrefix P.StepOut (hp.g * hp.s + 1) → Fin M → ℝ := fun h i =>
          ∑ j ∈ Finset.univ.filter (fun j : Fin (hp.g * hp.s + 1) => 0 < j.val),
            P.piWeight j * (σ_step j (P.yPastOf h j)).exp_val (R' i)
        probExpect P.stepLaw (fun h => WUP.InfoGain.vecNormSq (fun i => mBar h i - b i)) ≤
          (2 : ℝ) ^ (-(20 : ℤ)) * W / (q : ℝ) ∧
        ∀ i : Fin M, probEvent P.stepLaw (fun h => (1 / 32 : ℝ) < |P.hHat u_star h i - mBar h i|) ≤ 1 / (X : ℝ) := by
      intro ω P b σ_step mBar
      have hV_le_W4 : ∀ τ : MState d, totalVar tests τ ≤ W / 4 := fun τ => by
        unfold totalVar QuantumTest.testVar QuantumTest.testMean
        have h1 : ∑ i : Fin M, (τ.exp_val (tests i).D - (τ.exp_val (tests i).R) ^ 2) ≤
            ∑ i : Fin M, τ.exp_val (D' i) :=
          Finset.sum_le_sum fun i _ => by rw [htests_D i]; nlinarith [sq_nonneg (τ.exp_val (tests i).R)]
        have h2 : ∑ i : Fin M, τ.exp_val (D' i) ≤ W / 4 := by
          have hsum_eq : ∑ i : Fin M, τ.exp_val (D' i) = τ.exp_val (∑ i : Fin M, D' i) := by
            simp only [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
              MState.mat_M, HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
          rw [hsum_eq]
          have hle := τ.exp_val_le_exp_val hD_sum
          rwa [τ.exp_val_smul, τ.exp_val_one, mul_one] at hle
        exact h1.trans h2
      have hcentered_sum : ∀ τ : MState d,
          ∑ i : Fin M, τ.exp_val ((R' i - b i • (1 : HermitianMat d ℂ)) ^ 2) ≤
            totalVar tests τ + WUP.InfoGain.vecNormSq (fun i => τ.exp_val (R' i) - b i) := fun τ => by
        unfold totalVar WUP.InfoGain.vecNormSq
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hsq : (R' i - b i • (1 : HermitianMat d ℂ)) ^ 2 =
            R' i ^ 2 - (2 * b i) • R' i + (b i ^ 2) • (1 : HermitianMat d ℂ) := by
          ext x y
          simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_add, HermitianMat.mat_sub,
            HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
          push_cast; ring
        rw [hsq, τ.exp_val_add, τ.exp_val_sub, τ.exp_val_smul, τ.exp_val_smul, τ.exp_val_one]
        have hDR := τ.exp_val_le_exp_val (hD_ge i)
        unfold QuantumTest.testVar QuantumTest.testMean
        rw [htests_R i, htests_D i]; nlinarith
      -- Helper: relate `P.shotSignSum k.val (S.decode k.val traj) i` to `hashedYOut (L_k) traj i`!
      have hdecode_sum : ∀ (k : Fin (hp.g * hp.s + 1)) (traj : S.RawOut k.val) (i : Fin M),
          P.shotSignSum k.val (S.decode k.val traj) i =
            hashedYOut (hashedStepSlots n K M q X W k.val) traj i := fun k traj i => by
        let Lk := hashedStepSlots n K M q X W k.val
        let eShot : (Σ _i : Fin M, Fin Lk) ≃ Fin (∑ _i : Fin M, Lk) :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
        unfold WUP.FeedbackInfo.FeedbackProtocol.shotSignSum hashedYOut
        have hNi : P.N_cnt k.val i = Lk := rfl
        rw [hNi, one_div]; congr 1
        refine Finset.sum_bij (fun q _ => (eShot.symm q).2)
          (fun _ _ => Finset.mem_univ _)
          (fun q₁ hq₁ q₂ hq₂ heq => eShot.symm.injective
            (Sigma.ext ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) (heq_of_eq heq)))
          (fun t _ => ⟨eShot ⟨i, t⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change ((eShot.symm (eShot ⟨i, t⟩)).1) = i; simp⟩,
            by simp⟩)
          (fun q hq => by
            dsimp only [S, hashedFeedbackSpec]
            rw [WUP.FeedbackInfo.signVal_boolToQubit_symm, qubitSign_slotSignBit]
            have h1 : (eShot.symm q).1 = i := (Finset.mem_filter.mp hq).2
            rw [h1])
      -- Build heterogeneous replay options: Option (i) `.field` when `L_j = 1`, Option (ii) `.holevo` when `L_j > 1`!
      let T := hp.g * hp.s
      let isOne : Fin T → Bool := fun j' => decide (hashedStepSlots n K M q X W (j'.val + 1) = 1)
      let d_rep_of : Bool → Type := fun flag => match flag with | true => QubitVec M × d | false => d
      let : ∀ flag, Fintype (d_rep_of flag) := fun flag => match flag with | true => inferInstance | false => inferInstance
      let : ∀ flag, DecidableEq (d_rep_of flag) := fun flag => match flag with | true => inferInstance | false => inferInstance
      let d_rep : Fin T → Type := fun j' => d_rep_of (isOne j')
      let σ₀_joint : MState (QubitVec M × d) := (MState.pure (ketPlusAll M)) ⊗ᴹ ω
      let T_op_joint : Fin M → HermitianMat (QubitVec M × d) ℂ :=
        fun i => HermitianMat.kronecker (1 : HermitianMat (QubitVec M) ℂ) (R' i - b i • (1 : HermitianMat d ℂ))
      let T_op_data : Fin M → HermitianMat d ℂ := fun i => R' i - b i • (1 : HermitianMat d ℂ)
      let opts_of : ∀ (j' : Fin T) (flag : Bool),
          WUP.FeedbackInfo.StepReplayOption (j'.val + 1) M (P.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) (1 / 2) (d_rep_of flag) :=
        fun j' flag =>
          let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
          let uj := hashedStepU n K M q X W j
          let Lj := hashedStepSlots n K M q X W j.val
          match flag with
          | true =>
              WUP.FeedbackInfo.StepReplayOption.field σ₀_joint
                (weakMeasH ((-16 * uj ^ 2 / (1 / 2)) • ∑ i : Fin M, D' i) R' (2 * uj))
                T_op_joint
                (fun cHat =>
                  (32 * uj ^ 2 / (1 / 2)) * (∑ i : Fin M, cHat i * b i) -
                  (16 * uj ^ 2 / (1 / 2)) * (∑ i : Fin M, (cHat i) ^ 2))
          | false =>
              letI : Nonempty (Fin Lj) := ⟨⟨0, hashedStepSlots_pos n K M q X W j.val⟩⟩
              WUP.FeedbackInfo.StepReplayOption.holevo (Fin Lj) inferInstance (unifProb (α := Fin Lj))
                (fun t y_past =>
                  let y_ext : Fin (T + 1) → Fin M → ℝ :=
                    fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
                  let F_j := WUP.FeedbackInfo.feedbackFieldOp tests uj (1 / 2)
                    (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext j)
                  slotReplayState F_j R' (2 * uj / Real.sqrt (Lj : ℝ)) ω t.val)
                T_op_data
      let opts : ∀ j' : Fin T,
          WUP.FeedbackInfo.StepReplayOption (j'.val + 1) M (P.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) (1 / 2) (d_rep j') :=
        fun j' => opts_of j' (isOne j')
      -- Hamiltonian identity for Option (i) when `L_j = 1` (mirroring `FeedbackInfo.Rates.lean:700-724`)
      have hH_field_eq : ∀ (j' : Fin T) (cHat : Fin M → ℝ),
          let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
          let uj := hashedStepU n K M q X W j
          weakMeasH ((-16 * uj ^ 2 / (1 / 2)) • ∑ i : Fin M, D' i) R' (2 * uj) +
            (∑ i : Fin M, ((32 * uj ^ 2 / (1 / 2)) * cHat i) • T_op_joint i) +
            ((32 * uj ^ 2 / (1 / 2)) * (∑ i : Fin M, cHat i * b i) -
              (16 * uj ^ 2 / (1 / 2)) * (∑ i : Fin M, (cHat i) ^ 2)) • (1 : HermitianMat (QubitVec M × d) ℂ) =
          weakMeasH (WUP.FeedbackInfo.feedbackFieldOp tests uj (1 / 2) cHat) R' (2 * uj) := by
        intro j' cHat j uj
        apply Subtype.ext
        change (weakMeasH ((-16 * uj ^ 2 / (1 / 2)) • ∑ i : Fin M, D' i) R' (2 * uj) +
            (∑ i : Fin M, ((32 * uj ^ 2 / (1 / 2)) * cHat i) • T_op_joint i) +
            ((32 * uj ^ 2 / (1 / 2)) * (∑ i : Fin M, cHat i * b i) -
              (16 * uj ^ 2 / (1 / 2)) * (∑ i : Fin M, (cHat i) ^ 2)) • (1 : HermitianMat (QubitVec M × d) ℂ)).mat =
          (weakMeasH (WUP.FeedbackInfo.feedbackFieldOp tests uj (1 / 2) cHat) R' (2 * uj)).mat
        rw [HermitianMat.mat_add, HermitianMat.mat_add, weakMeasH_eq_sum, weakMeasH_eq_sum]
        ext ⟨z₁, x⟩ ⟨z₂, y⟩
        simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
          HermitianMat.kronecker_mat, HermitianMat.mat_one, Matrix.add_apply, Matrix.smul_apply,
          Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul,
          WUP.FeedbackInfo.feedbackFieldOp, lossOp, T_op_joint, HermitianMat.mat_sub, Matrix.sub_apply,
          Complex.real_smul, htests_R, htests_D]
        by_cases hz : z₁ = z₂
        · subst hz
          simp only [↓reduceIte, one_mul, Prod.mk.injEq, true_and]
          have hcomb :
              ((-16 * uj ^ 2 / (1 / 2) : ℝ) : ℂ) * (∑ i : Fin M, (D' i).mat x y) +
              ∑ i : Fin M, (((32 * uj ^ 2 / (1 / 2)) * cHat i : ℝ) : ℂ) *
                ((R' i).mat x y - (b i : ℂ) * (if x = y then 1 else 0)) +
              (((32 * uj ^ 2 / (1 / 2)) * (∑ i : Fin M, cHat i * b i) -
                (16 * uj ^ 2 / (1 / 2)) * (∑ i : Fin M, (cHat i) ^ 2) : ℝ) : ℂ) * (if x = y then 1 else 0) =
              ((-16 * uj ^ 2 / (1 / 2) : ℝ) : ℂ) * ∑ i : Fin M,
                ((D' i).mat x y - ((2 * cHat i : ℝ) : ℂ) * (R' i).mat x y +
                  ((cHat i ^ 2 : ℝ) : ℂ) * (if x = y then 1 else 0)) := by
            simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
              Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
            simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          linear_combination hcomb
        · simp [hz, probeZ_apply]
      -- Invoke `prop_feedback_rates_general`!
      have hrates := WUP.FeedbackInfo.prop_feedback_rates_general
        hg1 hgr hγ0 hγ1 P P.u u_star hstepU_le hstepU_last hstepU_pos (fun _ => le_rfl)
        hstepU_mono hstepU_step b (totalVar tests ω) 0 W
        (totalVar_nonneg tests ω) hW0.le
        8 1 1 hashedCHol 2 hashedLambda
        (by norm_num) (by norm_num) (by norm_num) hashedCHol_pos.le (by norm_num)
        (by rw [hu_star_sq]; ring_nf; exact le_rfl)
        hashedLambda_suffices (Nat.le_ceil _)
        (fun j y_past i => (σ_step j y_past).exp_val (R' i))
        (fun _ => rfl)
        (fun j y_past => totalVar tests (σ_step j y_past))
        (fun _ _ _ => totalVar_nonneg tests _)
        -- (1) `hΔ_bound`: from `hashed_readout_and_field` Part 2!
        (fun j hj y_past => by
          dsimp only [σ_step]; simp only [hj.ne', ↓reduceIte]
          let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
          let cHat := WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext j
          let F_j := WUP.FeedbackInfo.feedbackFieldOp tests (hashedStepU n K M q X W j) (1 / 2) cHat
          let Lj := hashedStepSlots n K M q X W j.val
          let kk := hashedStepBins n K M q X W j.val
          let σ := multiSlotReplay F_j R' (2 * hashedStepU n K M q X W j / Real.sqrt (Lj : ℝ)) Lj
            (hashedStepSlots_pos n K M q X W j.val) ω
          have hrf := (hashed_readout_and_field F_j R' (hashedStepBins_pos n K M q X W j.val)
            (hashedStepSlots_pos n K M q X W j.val) le_rfl (hstepU_pos j) (hlog_step j)
            hashedZeta_pos hashedZeta_bound hW0.le
            (by
              rcases hashedStepSlots_isLeastPowFour n K M q X W j.val hW0.le with ⟨_, _, hl, _⟩
              have hnat : hashedStepU_nat n K M q X W j.val = hashedStepU n K M q X W j := by
                unfold hashedStepU_nat
                have hlt : j.val < (mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1 := j.isLt
                simp only [hlt, ↓reduceDIte]; rfl
              simpa [hnat, Lj] using hl)
            rfl hR_norm hsum_R2_le ω).2
          have hF_exp : σ.exp_val F_j - ω.exp_val F_j =
              (-16 * (hashedStepU n K M q X W j) ^ 2 / (1 / 2)) * (lossVal tests σ cHat - lossVal tests ω cHat) := by
            simp only [F_j, WUP.FeedbackInfo.feedbackFieldOp, lossVal, MState.exp_val_smul]; ring
          rw [hF_exp, abs_mul] at hrf
          have hcoef : |-16 * (hashedStepU n K M q X W j) ^ 2 / (1 / 2)| =
              32 * (hashedStepU n K M q X W j) ^ 2 := by
            rw [show -16 * (hashedStepU n K M q X W j) ^ 2 / (1 / 2) = -(32 * (hashedStepU n K M q X W j) ^ 2) by ring,
              abs_neg, abs_of_pos (by have := hstepU_pos j; positivity)]
          rw [hcoef] at hrf
          have hloss : |lossVal tests σ cHat - lossVal tests ω cHat| ≤ (1 / 32 : ℝ) * W := by
            have hu2 : 0 < (hashedStepU n K M q X W j) ^ 2 := sq_pos_of_pos (hstepU_pos j)
            nlinarith
          rw [loss_bias_variance, loss_bias_variance] at hloss
          have hΔ := (le_abs_self _).trans hloss
          have he_nn : 0 ≤ totalVar tests σ - 0 + WUP.InfoGain.vecNormSq (fun i => σ.exp_val (R' i) - b i) :=
            add_nonneg (by linarith [totalVar_nonneg tests σ]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hEq : ∀ τ : MState d, ∑ i : Fin M, ((tests i).testMean τ - cHat i) ^ 2 =
              ∑ i : Fin M, (τ.exp_val (R' i) - cHat i) ^ 2 := fun τ =>
            Finset.sum_congr rfl fun i _ => by unfold QuantumTest.testMean; rw [htests_R i]
          rw [hEq σ, hEq ω] at hΔ
          change (totalVar tests σ + ∑ i : Fin M, (σ.exp_val (R' i) - cHat i) ^ 2) -
              (totalVar tests ω + ∑ i : Fin M, (ω.exp_val (R' i) - cHat i) ^ 2) ≤
            (1 / 2 : ℝ) * (W + (totalVar tests σ - 0 + WUP.InfoGain.vecNormSq (fun i => σ.exp_val (R' i) - b i))) / 8
          linarith [hΔ, he_nn, hW0])
        -- (2) `hβ_bound`: from `hashed_readout_and_field` Part 1 (`C_β = 1`)!
        (fun j hj => by
          have hpt : ∀ h : WUP.FeedbackInfo.DepPrefix P.StepOut (T + 1),
              WUP.InfoGain.vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - (σ_step j (P.yPastOf h j)).exp_val (R' i)) ≤
                1 * (P.u j) ^ 4 * (W + (totalVar tests (σ_step j (P.yPastOf h j)) - 0 +
                  WUP.InfoGain.vecNormSq (fun i => (σ_step j (P.yPastOf h j)).exp_val (R' i) - b i))) := by
            intro h
            let y_past := P.yPastOf h j
            let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
            let F_j := WUP.FeedbackInfo.feedbackFieldOp tests (hashedStepU n K M q X W j) (1 / 2)
              (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext j)
            let Lj := hashedStepSlots n K M q X W j.val
            let σ := multiSlotReplay F_j R' (2 * hashedStepU n K M q X W j / Real.sqrt (Lj : ℝ)) Lj
              (hashedStepSlots_pos n K M q X W j.val) ω
            have hσ_eq : σ_step j y_past = σ := by dsimp only [σ_step]; simp only [hj.ne', ↓reduceIte]; rfl
            rw [hσ_eq]
            have hrf := (hashed_readout_and_field F_j R' (hashedStepBins_pos n K M q X W j.val)
              (hashedStepSlots_pos n K M q X W j.val) le_rfl (hstepU_pos j) (hlog_step j)
              hashedZeta_pos hashedZeta_bound hW0.le
              (by
                have hls := hashedStepSlots_isLeastPowFour n K M q X W j.val hW0.le
                rcases hls with ⟨m, hmL, hsw, _⟩
                have hnat : hashedStepU_nat n K M q X W j.val = hashedStepU n K M q X W j := by
                  unfold hashedStepU_nat
                  have hlt : j.val < (mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1 := j.isLt
                  simp only [hlt, ↓reduceDIte]; rfl
                simpa [hnat, Lj] using hsw)
              rfl hR_norm hsum_R2_le ω).1
            have hsq_i : ∀ i : Fin M, (P.hVal j y_past i - σ.exp_val (R' i)) ^ 2 ≤
                4 * (P.u j) ^ 4 * σ.exp_val (R' i ^ 2) := fun i => by
              have hh_eq : P.hVal j y_past i =
                  probExpect (multiSlotLaw F_j R' (2 * hashedStepU n K M q X W j / Real.sqrt (Lj : ℝ))
                    (hashedStepBins_pos n K M q X W j.val) Lj ω) (fun traj => hashedYOut Lj traj i) /
                    (2 * hashedStepU n K M q X W j) := by
                unfold WUP.FeedbackInfo.FeedbackProtocol.hVal
                have hd1 : P.d_mult j i = 1 := rfl
                rw [hd1, one_div, inv_mul_eq_div]
                congr 1
                change probExpect (probMap (S.decode j.val) ((S.shotPOVM j y_past).measure ω))
                  (fun y => P.shotSignSum j.val y i) = _
                rw [probExpect_map]
                have hmeas : (S.shotPOVM j y_past).measure ω =
                    multiSlotLaw F_j R' (2 * hashedStepU n K M q X W j / Real.sqrt (Lj : ℝ))
                      (hashedStepBins_pos n K M q X W j.val) Lj ω := by
                  dsimp only [S, hashedFeedbackSpec]; simp only [hj.ne', ↓reduceIte]
                  exact multiSlotPOVM_measure _ _ _ _ _ _
                rw [hmeas]
                congr 1; funext traj; exact hdecode_sum j traj i
              rw [hh_eq]
              have hb := hrf i
              have hq_nn : 0 ≤ σ.exp_val (R' i ^ 2) := (WUP.FeedbackInfo.exp_val_sq_bounds σ (R' i)).1
              have h1 := sq_le_sq.mpr ((hb).trans (le_abs_self _))
              rw [mul_pow, mul_pow, Real.sq_sqrt hq_nn] at h1
              have hu_eq : P.u j = hashedStepU n K M q X W j := rfl
              rw [hu_eq]
              linarith
            have hsum_q : ∑ i : Fin M, σ.exp_val (R' i ^ 2) ≤ W / 4 := by
              have heq : ∑ i : Fin M, σ.exp_val (R' i ^ 2) = σ.exp_val (∑ i : Fin M, R' i ^ 2) := by
                simp only [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
                  MState.mat_M, HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
              rw [heq]
              have hle := σ.exp_val_le_exp_val hsum_R2_le
              rwa [σ.exp_val_smul, σ.exp_val_one, mul_one] at hle
            have he_nn : 0 ≤ totalVar tests σ - 0 + WUP.InfoGain.vecNormSq (fun i => σ.exp_val (R' i) - b i) :=
              add_nonneg (by linarith [totalVar_nonneg tests σ]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            calc WUP.InfoGain.vecNormSq (fun i => P.hVal j y_past i - σ.exp_val (R' i))
                ≤ ∑ i : Fin M, 4 * (P.u j) ^ 4 * σ.exp_val (R' i ^ 2) := Finset.sum_le_sum fun i _ => hsq_i i
              _ = 4 * (P.u j) ^ 4 * ∑ i : Fin M, σ.exp_val (R' i ^ 2) := by rw [← Finset.mul_sum]
              _ ≤ 4 * (P.u j) ^ 4 * (W / 4) := mul_le_mul_of_nonneg_left hsum_q (by positivity)
              _ = (P.u j) ^ 4 * W := by ring
              _ ≤ 1 * (P.u j) ^ 4 * (W + (totalVar tests σ - 0 + WUP.InfoGain.vecNormSq (fun i => σ.exp_val (R' i) - b i))) := by
                  nlinarith [pow_nonneg (show 0 ≤ P.u j from (hstepU_pos j).le) 4]
          calc probExpect P.stepLaw (fun h => _)
              ≤ probExpect P.stepLaw (fun h => 1 * (P.u j) ^ 4 * (W + (totalVar tests (σ_step j (P.yPastOf h j)) - 0 +
                  WUP.InfoGain.vecNormSq (fun i => (σ_step j (P.yPastOf h j)).exp_val (R' i) - b i)))) :=
                probExpect_mono P.stepLaw hpt
            _ = _ := by rw [probExpect_smul, probExpect_add, probExpect_const])
        -- (3) `hnoise_cond`: `d' = 0`, `C_noise = 8` from `hashed_slot_prediction_and_subgaussian` Part 3!
        (fun k => by
          refine ⟨fun _ => 0, ?_⟩
          have hpt : ∀ h : WUP.FeedbackInfo.DepPrefix P.StepOut (T + 1),
              let Q := P.shotLaw k (P.yPastOf h k)
              ∑ q' : Fin (P.S_shot k.val), probExpect Q (fun y =>
                let μ := WUP.FeedbackInfo.signFullMean Q q' (fun r' => y r'.1)
                (μ - 0) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q') : ℝ)) ≤
              8 * (P.u k) ^ 2 * W := by
            intro h Q
            let y_past := P.yPastOf h k
            let y_ext : Fin (T + 1) → Fin M → ℝ := fun j i => if hj : j.val < k.val then y_past ⟨j.val, hj⟩ i else 0
            let uk := hashedStepU n K M q X W k
            let Lk := hashedStepSlots n K M q X W k.val
            let kk := hashedStepBins n K M q X W k.val
            let F_k : HermitianMat d ℂ :=
              if k.val = 0 then 0
              else WUP.FeedbackInfo.feedbackFieldOp tests uk (1 / 2)
                (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext k)
            let eShot : (Σ _i : Fin M, Fin Lk) ≃ Fin (P.S_shot k.val) :=
              Fintype.equivFinOfCardEq (by
                rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; rfl)
            let ePair : Fin (P.S_shot k.val) ≃ Fin Lk × Fin M :=
              eShot.symm.trans ((Equiv.sigmaEquivProd (Fin M) (Fin Lk)).trans (Equiv.prodComm (Fin M) (Fin Lk)))
            have hQ_eq : Q = probMap (fun traj r => WUP.FeedbackInfo.boolToQubit.symm (slotSignBit (traj (ePair r).1) (ePair r).2))
                (multiSlotLaw F_k R' (2 * uk / Real.sqrt (Lk : ℝ)) (hashedStepBins_pos n K M q X W k.val) Lk ω) := by
              change probMap (S.decode k.val) ((S.shotPOVM k y_past).measure ω) = _
              have hmeas : (S.shotPOVM k y_past).measure ω =
                  multiSlotLaw F_k R' (2 * uk / Real.sqrt (Lk : ℝ)) (hashedStepBins_pos n K M q X W k.val) Lk ω := by
                dsimp only [S, hashedFeedbackSpec]
                exact multiSlotPOVM_measure _ _ _ _ _ _
              rw [hmeas]; rfl
            have hterm : ∀ q' : Fin (P.S_shot k.val),
                probExpect Q (fun y =>
                  (WUP.FeedbackInfo.signFullMean Q q' (fun r' => y r'.1) - 0) ^ 2 +
                    (WUP.FeedbackInfo.signFullMean Q q' (fun r' => y r'.1)) ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q') : ℝ)) ≤
                2 * condExpectSq (multiSlotLaw F_k R' (2 * uk / Real.sqrt (Lk : ℝ)) (hashedStepBins_pos n K M q X W k.val) Lk ω)
                  (fun traj => slotSignOut (traj (ePair q').1) (ePair q').2) (otherSlotSigns (ePair q').1 (ePair q').2) := fun q' => by
              have h1L : (1 : ℝ) ≤ (Lk : ℝ) := by exact_mod_cast hashedStepSlots_pos n K M q X W k.val
              have hle2 : ∀ μ : ℝ, (μ - 0) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q') : ℝ) ≤ 2 * μ ^ 2 := fun μ => by
                have hN_eq : (P.N_cnt k.val (P.shotCoord k.val q') : ℝ) = (Lk : ℝ) := rfl
                rw [hN_eq, sub_zero]
                have hdiv : μ ^ 2 / (Lk : ℝ) ≤ μ ^ 2 := div_le_self (sq_nonneg μ) h1L
                linarith
              calc probExpect Q (fun y => _)
                  ≤ probExpect Q (fun y => 2 * (WUP.FeedbackInfo.signFullMean Q q' (fun r' => y r'.1)) ^ 2) :=
                    probExpect_mono Q (fun y => hle2 _)
                _ = 2 * probExpect Q (fun y => (WUP.FeedbackInfo.signFullMean Q q' (fun r' => y r'.1)) ^ 2) :=
                    probExpect_smul Q 2 _
                _ = _ := by rw [hQ_eq, signFullMean_sq_eq_condExpectSq]
            have hpred := (hashed_slot_prediction_and_subgaussian F_k R'
              (hashedStepBins_pos n K M q X W k.val) (hashedStepSlots_pos n K M q X W k.val)
              (hstepU_pos k) ((hstepU_le k).trans (hu_star_le_32.trans (by norm_num)))
              rfl hR_norm hsum_R2_le ω).2.2.1
            let gPair : Fin Lk × Fin M → ℝ := fun p =>
              condExpectSq (multiSlotLaw F_k R' (2 * uk / Real.sqrt (Lk : ℝ)) (hashedStepBins_pos n K M q X W k.val) Lk ω)
                (fun traj => slotSignOut (traj p.1) p.2) (otherSlotSigns p.1 p.2)
            calc ∑ q' : Fin (P.S_shot k.val), probExpect Q _
                ≤ ∑ q' : Fin (P.S_shot k.val), 2 * gPair (ePair q') :=
                  Finset.sum_le_sum fun q' _ => hterm q'
              _ = 2 * ∑ p : Fin Lk × Fin M, gPair p := by
                  rw [← Finset.mul_sum, Equiv.sum_comp ePair gPair]
              _ = 2 * ∑ t : Fin Lk, ∑ i : Fin M,
                    condExpectSq (multiSlotLaw F_k R' (2 * uk / Real.sqrt (Lk : ℝ)) (hashedStepBins_pos n K M q X W k.val) Lk ω)
                      (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) := by rw [Fintype.sum_prod_type]
              _ ≤ 2 * (4 * uk ^ 2 * W) := mul_le_mul_of_nonneg_left hpred (by norm_num)
              _ = 8 * (P.u k) ^ 2 * W := by rw [show P.u k = uk from rfl]; ring
          have h1 : probExpect P.stepLaw (fun h => _) ≤ 8 * (P.u k) ^ 2 * W :=
            (probExpect_mono P.stepLaw hpt).trans (le_of_eq (probExpect_const P.stepLaw _))
          refine h1.trans ?_
          split_ifs with hk0
          · exact le_rfl
          · have he_nn : 0 ≤ probExpect P.stepLaw (fun h =>
                totalVar tests (σ_step k (P.yPastOf h k)) - 0 +
                  WUP.InfoGain.vecNormSq (fun i => (σ_step k (P.yPastOf h k)).exp_val (R' i) - b i)) :=
              probExpect_nonneg P.stepLaw fun h =>
                add_nonneg (by linarith [totalVar_nonneg tests (σ_step k (P.yPastOf h k))])
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            nlinarith [sq_nonneg (P.u k)])
        -- (4) `hmesh`: from `M_cell k i ≥ √(M * L_k / (u_k^2 * W))`!
        (fun k => by
          let uk := hashedStepU n K M q X W k
          let Lk := hashedStepSlots n K M q X W k.val
          have hnat : hashedStepU_nat n K M q X W k.val = uk := by
            unfold hashedStepU_nat
            have hlt : k.val < (mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1 := k.isLt
            simp only [hlt, ↓reduceDIte]; rfl
          have hM_ge : Real.sqrt ((M : ℝ) * (Lk : ℝ) / (uk ^ 2 * W)) ≤ (P.M_cell k.val ⟨0, hM⟩ : ℝ) := by
            have h1 : ⌈Real.sqrt ((M : ℝ) * (Lk : ℝ) / (uk ^ 2 * W))⌉₊ ≤ P.M_cell k.val ⟨0, hM⟩ := by
              change ⌈Real.sqrt ((M : ℝ) * (Lk : ℝ) / (uk ^ 2 * W))⌉₊ ≤
                max 1 ⌈Real.sqrt ((M : ℝ) * (Lk : ℝ) / ((hashedStepU_nat n K M q X W k.val) ^ 2 * W))⌉₊
              rw [hnat]; exact le_max_right _ _
            exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
          have hM_sq : (M : ℝ) * (Lk : ℝ) / (uk ^ 2 * W) ≤ (P.M_cell k.val ⟨0, hM⟩ : ℝ) ^ 2 := by
            have hnn : 0 ≤ (M : ℝ) * (Lk : ℝ) / (uk ^ 2 * W) := by have := hstepU_pos k; positivity
            calc (M : ℝ) * (Lk : ℝ) / (uk ^ 2 * W) = (Real.sqrt ((M : ℝ) * (Lk : ℝ) / (uk ^ 2 * W))) ^ 2 :=
                  (Real.sq_sqrt hnn).symm
              _ ≤ (P.M_cell k.val ⟨0, hM⟩ : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_ge 2
          have hconst : ∀ i : Fin M, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) =
              (Lk : ℝ) / ((P.M_cell k.val ⟨0, hM⟩ : ℝ) ^ 2) := fun _ => rfl
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hMc_pos : (0 : ℝ) < (P.M_cell k.val ⟨0, hM⟩ : ℝ) ^ 2 := by
            have : 0 < P.M_cell k.val ⟨0, hM⟩ := P.hM_cell k.val ⟨0, hM⟩; positivity
          have huW_pos : 0 < uk ^ 2 * W := mul_pos (sq_pos_of_pos (hstepU_pos k)) hW0
          rw [mul_div_assoc', div_le_iff₀ hMc_pos]
          have hmul := mul_le_mul_of_nonneg_left hM_sq huW_pos.le
          rw [mul_div_cancel₀ _ huW_pos.ne'] at hmul
          rw [show P.u k = uk from rfl]
          linarith)
        -- (5) `opts` (Option (i) `.field` for `L_j = 1`, Option (ii) `.holevo` for `L_j > 1`)
        opts
        -- `hopt_mean`
        (fun j' y_past i => by
          let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
          let uj := hashedStepU n K M q X W j
          let Lj := hashedStepSlots n K M q X W j.val
          let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
          let cHat := WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext j
          let F_j := WUP.FeedbackInfo.feedbackFieldOp tests uj (1 / 2) cHat
          let σ := multiSlotReplay F_j R' (2 * uj / Real.sqrt (Lj : ℝ)) Lj (hashedStepSlots_pos n K M q X W j.val) ω
          suffices ∀ (flag : Bool), isOne j' = flag →
              (opts_of j' flag).avgExpVal (r := hp.r) (g := hp.g) (γ := 1 / 2) j (P.u j) y_past
                ((opts_of j' flag).driftOp i).mat = σ.exp_val (R' i) - b i by
            have h := this (isOne j') rfl
            dsimp only [σ_step]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            exact h
          rintro (_ | _) hflag
          · dsimp only [opts_of, WUP.FeedbackInfo.StepReplayOption.avgExpVal, WUP.FeedbackInfo.StepReplayOption.driftOp, T_op_data, σ]
            have hLpos : (0 : ℝ) < (Lj : ℝ) := by exact_mod_cast hashedStepSlots_pos n K M q X W j.val
            have : Nonempty (Fin Lj) := ⟨⟨0, hashedStepSlots_pos n K M q X W j.val⟩⟩
            have hterm : ∀ t : Fin Lj,
                (unifProb t : ℝ) * (((slotReplayState F_j R' (2 * uj / Real.sqrt (Lj : ℝ)) ω t.val).m *
                  (R' i - b i • (1 : HermitianMat d ℂ)).mat).trace.re) =
                (Lj : ℝ)⁻¹ * ((slotReplayState F_j R' (2 * uj / Real.sqrt (Lj : ℝ)) ω t.val).exp_val (R' i) - b i) := fun t => by
              have hu : (unifProb t : ℝ) = (Lj : ℝ)⁻¹ := by simp [unifProb, ProbDistribution.mk']
              rw [hu]
              congr 1
              change (slotReplayState F_j R' (2 * uj / Real.sqrt (Lj : ℝ)) ω t.val).exp_val (R' i - b i • 1) = _
              rw [MState.exp_val_sub, MState.exp_val_smul, MState.exp_val_one, mul_one]
            change (∑ t : Fin Lj, (unifProb t : ℝ) * (((slotReplayState F_j R' (2 * uj / Real.sqrt (Lj : ℝ)) ω t.val).m *
                (R' i - b i • (1 : HermitianMat d ℂ)).mat).trace.re)) = _
            simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
            rw [← multiSlotReplay_exp_val F_j R' _ Lj (hashedStepSlots_pos n K M q X W j.val) ω (R' i),
              ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]
          · have hL1 : Lj = 1 := of_decide_eq_true hflag
            dsimp only [opts_of, WUP.FeedbackInfo.StepReplayOption.avgExpVal, WUP.FeedbackInfo.StepReplayOption.driftOp, σ]
            have hpt_t : ∀ t : ℝ,
                ((WUP.InfoGain.evolveState (weakMeasH ((-16 * uj ^ 2 / (1 / 2)) • ∑ i' : Fin M, D' i') R' (2 * uj) +
                  (∑ i' : Fin M, ((32 * uj ^ 2 / (1 / 2)) * cHat i') • T_op_joint i') +
                  ((32 * uj ^ 2 / (1 / 2)) * (∑ i' : Fin M, cHat i' * b i') -
                    (16 * uj ^ 2 / (1 / 2)) * (∑ i' : Fin M, (cHat i') ^ 2)) • (1 : HermitianMat (QubitVec M × d) ℂ))
                  t σ₀_joint).m * (T_op_joint i).mat).trace.re =
                (reducedDataState F_j R' (2 * uj) ω t).exp_val (R' i - b i • (1 : HermitianMat d ℂ)) := fun t => by
              rw [hH_field_eq j' cHat]
              have hev : WUP.InfoGain.evolveState (weakMeasH F_j R' (2 * uj)) t σ₀_joint =
                  weakMeasState F_j R' (2 * uj) ω t := by
                apply MState.ext_m; rw [WUP.InfoGain.evolveState_mat, weakMeasState, mstateConj_m]
              rw [hev]
              exact weakMeasState_exp_val_data F_j R' (2 * uj) ω t (R' i - b i • (1 : HermitianMat d ℂ))
            have hrep1 := multiSlotReplay_one_exp_val F_j R' (2 * uj)
              (hashedStepSlots_pos n K M q X W j.val) hL1 ω (R' i)
            rw [hrep1,
              show (replayState F_j R' (2 * uj) ω).exp_val (R' i) - b i =
                  (replayState F_j R' (2 * uj) ω).exp_val (R' i - b i • (1 : HermitianMat d ℂ)) by
                rw [MState.exp_val_sub, MState.exp_val_smul, MState.exp_val_one, mul_one],
              replayState_exp_val]
            exact intervalIntegral.integral_congr fun t _ => hpt_t t)
        -- `hopt_sq` (`C_T = 1`)
        (fun j' => by
          let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
          let uj := hashedStepU n K M q X W j
          let Lj := hashedStepSlots n K M q X W j.val
          have hpt : ∀ h : WUP.FeedbackInfo.DepPrefix P.StepOut (T + 1),
              ∑ i : Fin M, (opts j').avgExpVal (r := hp.r) (g := hp.g) (γ := 1 / 2) j (P.u j) (P.yPastOf h j)
                (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) ≤
              W + (totalVar tests (σ_step j (P.yPastOf h j)) - 0 +
                WUP.InfoGain.vecNormSq (fun i => (σ_step j (P.yPastOf h j)).exp_val (R' i) - b i)) := by
            intro h
            let y_past := P.yPastOf h j
            let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
            let cHat := WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext j
            let F_j := WUP.FeedbackInfo.feedbackFieldOp tests uj (1 / 2) cHat
            let σ := multiSlotReplay F_j R' (2 * uj / Real.sqrt (Lj : ℝ)) Lj (hashedStepSlots_pos n K M q X W j.val) ω
            have hσ_eq : σ_step j y_past = σ := by
              unfold σ_step; rw [ite_eq_right_iff.mpr fun h0 => absurd h0 (Nat.succ_ne_zero _)]
            rw [hσ_eq]
            have hterm_eq : ∀ i : Fin M,
                (opts j').avgExpVal (r := hp.r) (g := hp.g) (γ := 1 / 2) j (P.u j) y_past
                  (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) =
                σ.exp_val ((R' i - b i • (1 : HermitianMat d ℂ)) ^ 2) := fun i => by
              suffices ∀ (flag : Bool), isOne j' = flag →
                  (opts_of j' flag).avgExpVal (r := hp.r) (g := hp.g) (γ := 1 / 2) j (P.u j) y_past
                    (((opts_of j' flag).driftOp i).mat * ((opts_of j' flag).driftOp i).mat) =
                  σ.exp_val ((R' i - b i • (1 : HermitianMat d ℂ)) ^ 2) by
                exact this (isOne j') rfl
              rintro (_ | _) hflag
              · dsimp only [opts_of, WUP.FeedbackInfo.StepReplayOption.avgExpVal, WUP.FeedbackInfo.StepReplayOption.driftOp, T_op_data]
                have : Nonempty (Fin Lj) := ⟨⟨0, hashedStepSlots_pos n K M q X W j.val⟩⟩
                change (∑ t : Fin Lj, (unifProb t : ℝ) *
                    (((slotReplayState F_j R' (2 * uj / Real.sqrt (Lj : ℝ)) ω t.val).m *
                      ((R' i - b i • (1 : HermitianMat d ℂ)).mat * (R' i - b i • (1 : HermitianMat d ℂ)).mat)).trace.re)) = _
                dsimp only [σ]; rw [multiSlotReplay_exp_val, Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                have hu : (unifProb t : ℝ) = (Lj : ℝ)⁻¹ := by simp [unifProb, ProbDistribution.mk']
                rw [hu]; congr 1
                change _ = ((slotReplayState F_j R' (2 * uj / Real.sqrt (Lj : ℝ)) ω t.val).m *
                  ((R' i - b i • (1 : HermitianMat d ℂ)) ^ 2).mat).trace.re
                rw [HermitianMat.mat_pow, sq]
              · have hL1 : Lj = 1 := of_decide_eq_true hflag
                dsimp only [opts_of, WUP.FeedbackInfo.StepReplayOption.avgExpVal, WUP.FeedbackInfo.StepReplayOption.driftOp]
                have hT2 : (T_op_joint i).mat * (T_op_joint i).mat =
                    (HermitianMat.kronecker (1 : HermitianMat (QubitVec M) ℂ) ((R' i - b i • (1 : HermitianMat d ℂ)) ^ 2)).mat := by
                  dsimp only [T_op_joint]
                  rw [HermitianMat.kronecker_mat, HermitianMat.kronecker_mat, HermitianMat.mat_one,
                    ← Matrix.mul_kronecker_mul, Matrix.mul_one, HermitianMat.mat_pow, sq]
                have hpt_t : ∀ t : ℝ,
                    ((WUP.InfoGain.evolveState (weakMeasH ((-16 * uj ^ 2 / (1 / 2)) • ∑ i' : Fin M, D' i') R' (2 * uj) +
                      (∑ i' : Fin M, ((32 * uj ^ 2 / (1 / 2)) * cHat i') • T_op_joint i') +
                      ((32 * uj ^ 2 / (1 / 2)) * (∑ i' : Fin M, cHat i' * b i') -
                        (16 * uj ^ 2 / (1 / 2)) * (∑ i' : Fin M, (cHat i') ^ 2)) • (1 : HermitianMat (QubitVec M × d) ℂ))
                      t σ₀_joint).m * ((T_op_joint i).mat * (T_op_joint i).mat)).trace.re =
                    (reducedDataState F_j R' (2 * uj) ω t).exp_val ((R' i - b i • (1 : HermitianMat d ℂ)) ^ 2) := fun t => by
                  rw [hH_field_eq j' cHat, hT2]
                  have hev : WUP.InfoGain.evolveState (weakMeasH F_j R' (2 * uj)) t σ₀_joint =
                      weakMeasState F_j R' (2 * uj) ω t := by
                    apply MState.ext_m; rw [WUP.InfoGain.evolveState_mat, weakMeasState, mstateConj_m]
                  rw [hev]; exact weakMeasState_exp_val_data F_j R' (2 * uj) ω t _
                have hrep1 : σ.exp_val ((R' i - b i • (1 : HermitianMat d ℂ)) ^ 2) =
                    (replayState F_j R' (2 * uj) ω).exp_val ((R' i - b i • (1 : HermitianMat d ℂ)) ^ 2) :=
                  multiSlotReplay_one_exp_val F_j R' (2 * uj) (hashedStepSlots_pos n K M q X W j.val) hL1 ω _
                rw [hrep1, replayState_exp_val]
                exact intervalIntegral.integral_congr fun t _ => hpt_t t
            rw [Finset.sum_congr rfl fun i _ => hterm_eq i]
            linarith [hcentered_sum σ, hW0]
          calc probExpect P.stepLaw (fun h => _)
              ≤ probExpect P.stepLaw (fun h => W + (totalVar tests (σ_step j (P.yPastOf h j)) - 0 +
                  WUP.InfoGain.vecNormSq (fun i => (σ_step j (P.yPastOf h j)).exp_val (R' i) - b i))) :=
                probExpect_mono P.stepLaw hpt
            _ = _ := by rw [one_mul, probExpect_add, probExpect_const]; rfl)
        -- `hopt_hol`: from `hashed_dimension_holevo_bound` when `L_j > 1`!
        (fun j' Stop instFin q_stop τ T_op hopt enc => by
          let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
          let Lj := hashedStepSlots n K M q X W j.val
          suffices ∀ (flag : Bool) (τ' : Stop → (Fin (j'.val + 1) → Fin M → ℝ) → MState (d_rep_of flag))
              (T_op' : Fin M → HermitianMat (d_rep_of flag) ℂ),
              isOne j' = flag →
              opts_of j' flag = WUP.FeedbackInfo.StepReplayOption.holevo Stop instFin q_stop τ' T_op' →
              ∑ t : Stop, (q_stop t : ℝ) * WUP.InfoGain.holevoInfo (WUP.InfoGain.uniformSigns P.totalBits) (fun sv => τ' t (enc sv)) ≤
                hashedCHol * (P.u j) ^ 2 * W by
            exact this (isOne j') τ T_op rfl hopt
          rintro (_ | _) τ' T_op' hflag hopt'
          · have hL1 : Lj ≠ 1 := of_decide_eq_false hflag
            have hLgt : 1 < Lj := by have := hashedStepSlots_pos n K M q X W j.val; omega
            have hls := hashedStepSlots_isLeastPowFour n K M q X W j.val hW0.le
            have hnat : hashedStepU_nat n K M q X W j.val = hashedStepU n K M q X W j := by
              unfold hashedStepU_nat
              have hlt : j.val < (mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1 := j.isLt
              simp only [hlt, ↓reduceDIte]; rfl
            rw [hnat] at hls
            have hdim_rep : Fintype.card (d_rep_of false) ≤ 2 ^ (8 * hashedStepBins n K M q X W j.val) :=
              hcard_d j
            have : Nonempty (d_rep_of false) := ⟨fun _ _ => 0⟩
            let : Fintype Stop := instFin
            have hper_t : ∀ t : Stop,
                WUP.InfoGain.holevoInfo (WUP.InfoGain.uniformSigns P.totalBits) (fun sv => τ' t (enc sv)) ≤
                  hashedCHol * (P.u j) ^ 2 * W := fun t => by
              rw [WUP.FeedbackInfo.holevoInfo_eq_weakMeas_holevoInfo]
              have hb := hashed_dimension_holevo_bound hashedZeta_pos hls hLgt hdim_rep
                (WUP.InfoGain.uniformSigns P.totalBits) (fun sv => τ' t (enc sv))
              have hle := hb.2.1.trans hb.2.2.le
              have hrew : Real.log 2 / (4 * hashedZeta) * W * (hashedStepU n K M q X W j) ^ 2 =
                  hashedCHol * (P.u j) ^ 2 * W := by unfold hashedCHol; rw [show P.u j = hashedStepU n K M q X W j from rfl]; ring
              linarith
            calc ∑ t : Stop, (q_stop t : ℝ) * WUP.InfoGain.holevoInfo (WUP.InfoGain.uniformSigns P.totalBits) (fun sv => τ' t (enc sv))
                ≤ ∑ t : Stop, (q_stop t : ℝ) * (hashedCHol * (P.u j) ^ 2 * W) :=
                  Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hper_t t) (prob_nonneg q_stop t)
              _ = hashedCHol * (P.u j) ^ 2 * W := by rw [← Finset.sum_mul, q_stop.normalized, one_mul]
          · dsimp only [opts_of] at hopt'
            cases hopt')
        -- (6) `hsubg`: from `hashed_slot_prediction_and_subgaussian` Part 5 (`C_sg = 2`)!
        (fun j hj hturn y_past i t => by
          let uk := hashedStepU n K M q X W j
          let Lk := hashedStepSlots n K M q X W j.val
          let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
          let F_j := WUP.FeedbackInfo.feedbackFieldOp tests uk (1 / 2)
            (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext j)
          have hmeas : (S.shotPOVM j y_past).measure ω =
              multiSlotLaw F_j R' (2 * uk / Real.sqrt (Lk : ℝ)) (hashedStepBins_pos n K M q X W j.val) Lk ω := by
            dsimp only [S, hashedFeedbackSpec]; simp only [hj.ne', ↓reduceIte]
            exact multiSlotPOVM_measure _ _ _ _ _ _
          have hlaw : P.shotLaw j y_past = probMap (S.decode j.val)
              (multiSlotLaw F_j R' (2 * uk / Real.sqrt (Lk : ℝ)) (hashedStepBins_pos n K M q X W j.val) Lk ω) := by
            change probMap (S.decode j.val) ((S.shotPOVM j y_past).measure ω) = _; rw [hmeas]; rfl
          dsimp only
          rw [hlaw]
          erw [probExpect_map, probExpect_map]
          have hfun : ∀ traj, P.shotSignSum j.val (S.decode j.val traj) i = hashedYOut Lk traj i :=
            fun traj => hdecode_sum j traj i
          simp_rw [hfun]
          have hsg := (hashed_slot_prediction_and_subgaussian F_j R'
            (hashedStepBins_pos n K M q X W j.val) (hashedStepSlots_pos n K M q X W j.val)
            (hstepU_pos j) ((hstepU_le j).trans (hu_star_le_32.trans (by norm_num)))
            rfl hR_norm hsum_R2_le ω).2.2.2.2 i t
          dsimp only [uk, Lk]
          rw [show (4 : ℝ) * t ^ 2 / 2 = 2 * t ^ 2 by ring] at hsg
          refine (le_of_eq ?_).trans hsg
          congr!)
      -- Bound step-0 cold-start bias `32 * vecNormSq β₀ ≤ (1/2) * 2^(-20) * W / q`!
      have hβ0_bound : 32 * WUP.InfoGain.vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i) ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ)) * W / (q : ℝ) := by
        let u0 := hashedStepU n K M q X W 0
        have hu0_eq : u0 = (2 : ℝ) ^ (-(hp.g : ℤ)) * u_star := by
          unfold u0 hashedStepU; simp only [Fin.val_zero, ↓reduceIte]; rfl
        have hcold := probe_space_cold_start_param hM hX (hashedStepBins_pos n K M q X W 0) hWM hu_star_pos.le
          (Or.inr hu_star_sq_10)
        have hL0_eq : hashedStepSlots n K M q X W 0 = 1 := by
          unfold hashedStepSlots hashedStepPow4
          have hnat : hashedStepU_nat n K M q X W 0 = u0 := by
            unfold hashedStepU_nat u0; dsimp only; split_ifs with h0
            · rfl
            · exact absurd (Nat.zero_lt_succ _) h0
          rw [hnat]
          have hle1 : W * u0 ^ 2 / (32 * hashedZeta * (hashedStepBins n K M q X W 0 : ℝ)) ≤ 1 := by
            have hden : 0 < 32 * hashedZeta * (hashedStepBins n K M q X W 0 : ℝ) := by
              have := hashedZeta_pos
              have : (0 : ℝ) < (hashedStepBins n K M q X W 0 : ℝ) := by exact_mod_cast hashedStepBins_pos n K M q X W 0
              positivity
            rw [div_le_one hden]
            have hk : (1 : ℝ) ≤ (hashedStepBins n K M q X W 0 : ℝ) := by
              exact_mod_cast hashedStepBins_pos n K M q X W 0
            have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
            calc W * u0 ^ 2 ≤ (2 : ℝ) ^ (-(48 : ℤ)) / (192 * Real.exp 1) := hcold.1
              _ ≤ (2 : ℝ) ^ (-(48 : ℤ)) / (192 * 1) :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num)
                  (mul_le_mul_of_nonneg_left he (by norm_num))
              _ ≤ 32 * hashedZeta := by unfold hashedZeta; norm_num
              _ ≤ _ := le_mul_of_one_le_right (by have := hashedZeta_pos; positivity) hk
          have hc1 : ⌈W * u0 ^ 2 / (32 * hashedZeta * (hashedStepBins n K M q X W 0 : ℝ))⌉₊ ≤ 1 :=
            Nat.ceil_le.mpr (by simpa using hle1)
          have hclog0 : Nat.clog 4 ⌈W * u0 ^ 2 / (32 * hashedZeta * (hashedStepBins n K M q X W 0 : ℝ))⌉₊ = 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [hclog0]; rfl
        let σ₀ := multiSlotReplay (0 : HermitianMat d ℂ) R' (2 * u0 / Real.sqrt (hashedStepSlots n K M q X W 0 : ℝ))
          (hashedStepSlots n K M q X W 0) (hashedStepSlots_pos n K M q X W 0) ω
        have hσ0_eq : σ₀ = replayState (0 : HermitianMat d ℂ) R' (2 * u0) ω := by
          dsimp only [σ₀]
          have hgen : ∀ (L' : ℕ) (hL' : 1 ≤ L') (heq : L' = 1),
              multiSlotReplay (0 : HermitianMat d ℂ) R' (2 * u0 / Real.sqrt (L' : ℝ)) L' hL' ω =
              replayState (0 : HermitianMat d ℂ) R' (2 * u0) ω := by
            rintro _ _ rfl
            apply MState.ext_m
            have hm : (multiSlotReplay (0 : HermitianMat d ℂ) R' (2 * u0 / Real.sqrt ((1 : ℕ) : ℝ)) 1 le_rfl ω).m =
                ∑ t : Fin 1, (((unifProb (α := Fin 1) t : ℝ) : ℂ) •
                  (slotReplayState (0 : HermitianMat d ℂ) R' (2 * u0 / Real.sqrt ((1 : ℕ) : ℝ)) ω t.val).m) := rfl
            rw [hm, Fin.sum_univ_one]
            have hu1 : (unifProb (α := Fin 1) 0 : ℝ) = 1 := by simp [unifProb, ProbDistribution.mk']
            rw [hu1, Complex.ofReal_one, one_smul]
            simp [slotReplayState, slotInputState]
          exact hgen _ _ hL0_eq
        have hrf0 := (hashed_readout_and_field (0 : HermitianMat d ℂ) R'
          (hashedStepBins_pos n K M q X W 0) (hashedStepSlots_pos n K M q X W 0)
          le_rfl (hstepU_pos 0) (hlog_step 0) hashedZeta_pos hashedZeta_bound hW0.le
          (by
            have hls := hashedStepSlots_isLeastPowFour n K M q X W 0 hW0.le
            rcases hls with ⟨_, _, hsw, _⟩
            have hnat : hashedStepU_nat n K M q X W 0 = u0 := by
              unfold hashedStepU_nat u0; dsimp only; split_ifs with h0
              · rfl
              · exact absurd (Nat.zero_lt_succ _) h0
            simpa [hnat] using hsw)
          rfl hR_norm hsum_R2_le ω).1
        have hterm_sq : ∀ i : Fin M, (P.hVal 0 (fun j => Fin.elim0 j) i - b i) ^ 2 ≤
            8 * u0 ^ 4 * σ₀.exp_val (R' i ^ 2) + 2 * (W * u0 ^ 2) ^ 2 := fun i => by
          have hh0 : P.hVal 0 (fun j => Fin.elim0 j) i =
              probExpect (multiSlotLaw (0 : HermitianMat d ℂ) R' (2 * u0 / Real.sqrt (hashedStepSlots n K M q X W 0 : ℝ))
                (hashedStepBins_pos n K M q X W 0) (hashedStepSlots n K M q X W 0) ω)
                (fun traj => hashedYOut (hashedStepSlots n K M q X W 0) traj i) / (2 * u0) := by
            unfold WUP.FeedbackInfo.FeedbackProtocol.hVal
            have hd1 : P.d_mult 0 i = 1 := rfl
            rw [hd1, one_div, inv_mul_eq_div]; congr 1
            change probExpect (probMap (S.decode 0) ((S.shotPOVM 0 _).measure ω)) (fun y => P.shotSignSum 0 y i) = _
            erw [probExpect_map]
            have hmeas : (S.shotPOVM 0 (fun j => Fin.elim0 j)).measure ω =
                multiSlotLaw (0 : HermitianMat d ℂ) R' (2 * u0 / Real.sqrt (hashedStepSlots n K M q X W 0 : ℝ))
                  (hashedStepBins_pos n K M q X W 0) (hashedStepSlots n K M q X W 0) ω := by
              dsimp only [S, hashedFeedbackSpec]; simp only [Fin.val_zero, ↓reduceIte]
              exact multiSlotPOVM_measure _ _ _ _ _ _
            rw [hmeas]; congr 1; funext traj; exact hdecode_sum 0 traj i
          have h1 : |P.hVal 0 (fun j => Fin.elim0 j) i - σ₀.exp_val (R' i)| ≤
              2 * u0 ^ 2 * Real.sqrt (σ₀.exp_val (R' i ^ 2)) := by rw [hh0]; exact hrf0 i
          have h2 : |σ₀.exp_val (R' i) - b i| ≤ W * u0 ^ 2 := by
            rw [hσ0_eq]
            have hcs := cold_start_replay_bound_of_sum_sq_le R' hW0.le hsum_R2_le (2 * u0) ω (R' i)
            calc |(replayState 0 R' (2 * u0) ω).exp_val (R' i) - ω.exp_val (R' i)|
                ≤ (W * (2 * u0) ^ 2 / 2) * ‖(R' i).mat‖ := hcs
              _ ≤ (W * (2 * u0) ^ 2 / 2) * (1 / 2) := mul_le_mul_of_nonneg_left (hR_norm i) (by positivity)
              _ = W * u0 ^ 2 := by ring
          have hq_nn : 0 ≤ σ₀.exp_val (R' i ^ 2) := (WUP.FeedbackInfo.exp_val_sq_bounds σ₀ (R' i)).1
          have ha_sq : (P.hVal 0 (fun j => Fin.elim0 j) i - σ₀.exp_val (R' i)) ^ 2 ≤
              4 * u0 ^ 4 * σ₀.exp_val (R' i ^ 2) := by
            have hs := sq_le_sq.mpr (h1.trans (le_abs_self _))
            rw [mul_pow, mul_pow, Real.sq_sqrt hq_nn] at hs; linarith
          have hb_sq : (σ₀.exp_val (R' i) - b i) ^ 2 ≤ (W * u0 ^ 2) ^ 2 := by
            have hs := sq_le_sq.mpr (h2.trans (le_abs_self _)); linarith
          nlinarith [sq_nonneg ((P.hVal 0 (fun j => Fin.elim0 j) i - σ₀.exp_val (R' i)) - (σ₀.exp_val (R' i) - b i))]
        have hsum_q0 : ∑ i : Fin M, σ₀.exp_val (R' i ^ 2) ≤ W / 4 := by
          have heq : ∑ i : Fin M, σ₀.exp_val (R' i ^ 2) = σ₀.exp_val (∑ i : Fin M, R' i ^ 2) := by
            simp only [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
              MState.mat_M, HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
          rw [heq]; have hle := σ₀.exp_val_le_exp_val hsum_R2_le
          rwa [σ₀.exp_val_smul, σ₀.exp_val_one, mul_one] at hle
        have hvec0 : WUP.InfoGain.vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i) ≤
            4 * (M : ℝ) ^ 2 * u0 ^ 4 * W := by
          unfold WUP.InfoGain.vecNormSq
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          calc ∑ i : Fin M, (P.hVal 0 (fun j => Fin.elim0 j) i - b i) ^ 2
              ≤ ∑ i : Fin M, (8 * u0 ^ 4 * σ₀.exp_val (R' i ^ 2) + 2 * (W * u0 ^ 2) ^ 2) :=
                Finset.sum_le_sum fun i _ => hterm_sq i
            _ = 8 * u0 ^ 4 * (∑ i : Fin M, σ₀.exp_val (R' i ^ 2)) + 2 * (M : ℝ) * W ^ 2 * u0 ^ 4 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ 8 * u0 ^ 4 * (W / 4) + 2 * (M : ℝ) * ((M : ℝ) * W) * u0 ^ 4 := by
                have hW2 : W ^ 2 ≤ (M : ℝ) * W := by rw [sq]; exact mul_le_mul_of_nonneg_right hWM hW0.le
                have h1 := mul_le_mul_of_nonneg_left hsum_q0 (show 0 ≤ 8 * u0 ^ 4 by positivity)
                have h2 : 2 * (M : ℝ) * W ^ 2 * u0 ^ 4 ≤ 2 * (M : ℝ) * ((M : ℝ) * W) * u0 ^ 4 := by gcongr
                linarith
            _ = 2 * u0 ^ 4 * W + 2 * (M : ℝ) ^ 2 * u0 ^ 4 * W := by ring
            _ ≤ 4 * (M : ℝ) ^ 2 * u0 ^ 4 * W := by
                have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1
                nlinarith [show 0 ≤ u0 ^ 4 * W by positivity]
        have h2g : (X : ℝ) ^ 2 ≤ (2 : ℝ) ^ hp.g := by
          have : X ^ 2 ≤ 2 ^ hp.g := Nat.le_pow_clog (by norm_num) (X ^ 2)
          exact_mod_cast this
        have h16g : (2 : ℝ) ^ (96 : ℕ) * (M : ℝ) ^ (24 : ℕ) ≤ ((2 : ℝ) ^ hp.g) ^ 4 := by
          have hXM : (2 : ℝ) ^ (12 : ℕ) * (M : ℝ) ^ 3 ≤ (X : ℝ) := by exact_mod_cast hX
          have h1 := pow_le_pow_left₀ (by positivity) hXM 8
          have h2 := pow_le_pow_left₀ (by positivity) h2g 4
          have hL : ((2 : ℝ) ^ (12 : ℕ) * (M : ℝ) ^ 3) ^ 8 = (2 : ℝ) ^ (96 : ℕ) * (M : ℝ) ^ (24 : ℕ) := by ring
          have hM8 : ((X : ℝ) ^ 2) ^ 4 = (X : ℝ) ^ 8 := by ring
          linarith
        have hu0_4 : u0 ^ 4 ≤ u_star ^ 2 / ((2 : ℝ) ^ (96 : ℕ) * (M : ℝ) ^ (24 : ℕ)) := by
          rw [hu0_eq, mul_pow, zpow_neg, zpow_natCast, inv_pow, inv_mul_eq_div]
          have hu4 : u_star ^ 4 ≤ u_star ^ 2 := by
            have hu1 : u_star ^ 2 ≤ 1 := hu_star_sq_10.trans (by norm_num)
            nlinarith [sq_nonneg u_star]
          exact (div_le_div_of_nonneg_right hu4 (by positivity)).trans
            (div_le_div_of_nonneg_left (sq_nonneg u_star) (by positivity) h16g)
        have hu_star_q : u_star ^ 2 ≤ 1 / (q : ℝ) := by
          rw [hu_star_sq]
          have hq_le_r : (q : ℝ) ≤ 32768 * (hp.r : ℝ) := by
            have hg1r : (1 : ℝ) ≤ (Nat.clog 2 (X ^ 2) : ℝ) := by exact_mod_cast hg1
            have hqr : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
            dsimp only [hp, mkHashedParams]; push_cast; nlinarith
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) hq_le_r
        have hM2_le : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ (24 : ℕ) := by
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          exact pow_le_pow_right₀ hM1 (by norm_num)
        calc 32 * WUP.InfoGain.vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i)
            ≤ 32 * (4 * (M : ℝ) ^ 2 * u0 ^ 4 * W) := mul_le_mul_of_nonneg_left hvec0 (by norm_num)
          _ = 128 * (M : ℝ) ^ 2 * u0 ^ 4 * W := by ring
          _ ≤ 128 * (M : ℝ) ^ 2 * (u_star ^ 2 / ((2 : ℝ) ^ (96 : ℕ) * (M : ℝ) ^ (24 : ℕ))) * W := by gcongr
          _ ≤ 128 * (M : ℝ) ^ (24 : ℕ) * ((1 / (q : ℝ)) / ((2 : ℝ) ^ (96 : ℕ) * (M : ℝ) ^ (24 : ℕ))) * W := by gcongr
          _ = (128 / (2 : ℝ) ^ (96 : ℕ)) * W / (q : ℝ) := by
              have hMpos : (0 : ℝ) < (M : ℝ) ^ (24 : ℕ) := by positivity
              have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
              field_simp [hMpos.ne', hqpos.ne']
          _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ)) * W / (q : ℝ) := by
              have h1 : (128 : ℝ) / (2 : ℝ) ^ (96 : ℕ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ)) := by norm_num
              have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hW0.le) hqpos.le
      constructor
      · -- MSE bound: `9*(g/r)*(V_ω + W/2) + 32‖β₀‖² ≤ 2^(-20) W / q`
        have h1 : probExpect P.stepLaw (fun h => WUP.InfoGain.vecNormSq (fun i => mBar h i - b i)) ≤
            9 * ((hp.g : ℝ) / (hp.r : ℝ)) * (totalVar tests ω - 0 + (1 / 2 : ℝ) * W) +
              32 * WUP.InfoGain.vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i) := hrates.1
        have h9 : 9 * ((hp.g : ℝ) / (hp.r : ℝ)) * (totalVar tests ω - 0 + (1 / 2 : ℝ) * W) ≤
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ)) * W / (q : ℝ) := by
          have hVW : totalVar tests ω - 0 + (1 / 2 : ℝ) * W ≤ W := by linarith [hV_le_W4 ω]
          have hgr_eq : (hp.g : ℝ) / (hp.r : ℝ) = 1 / (18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ)) := by
            dsimp only [hp, mkHashedParams]; push_cast
            have hgpos : (0 : ℝ) < (Nat.clog 2 (X ^ 2) : ℝ) := by exact_mod_cast hg1
            have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
            field_simp [hgpos.ne', hqpos.ne']; ring
          calc 9 * ((hp.g : ℝ) / (hp.r : ℝ)) * (totalVar tests ω - 0 + (1 / 2 : ℝ) * W)
              ≤ 9 * ((hp.g : ℝ) / (hp.r : ℝ)) * W :=
                mul_le_mul_of_nonneg_left hVW (by positivity)
            _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ)) * W / (q : ℝ) := by
                rw [hgr_eq, show (2 : ℝ) ^ (-(20 : ℤ)) = ((2 : ℝ) ^ (20 : ℕ))⁻¹ by norm_num]
                have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
                field_simp [hqpos.ne']; ring
        have hsum_rhs : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ)) * W / (q : ℝ) +
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ)) * W / (q : ℝ) = (2 : ℝ) ^ (-(20 : ℤ)) * W / (q : ℝ) := by ring
        linarith [h1, h9, hβ0_bound, hsum_rhs]
      · -- Tail bound: `|hBar - mBar| ≤ u_star^2 ≤ 1/64` + `hrates.2.2` at `θ = 1/64`
        intro i
        have hsched := WUP.InfoGain.circular_rotation_schedule hp.r hp.g (1 / 2) hg1 hgr hγ0 hγ1
        have hbias_pt : ∀ h : WUP.FeedbackInfo.DepPrefix P.StepOut (T + 1),
            |P.hBar h i - mBar h i| ≤ 1 / 64 := by
          intro h
          change |∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), P.piWeight j * P.hVal j (P.yPastOf h j) i -
              ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), P.piWeight j * (σ_step j (P.yPastOf h j)).exp_val (R' i)| ≤ 1 / 64
          rw [← Finset.sum_sub_distrib]
          have hj_b : ∀ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
              |P.hVal j (P.yPastOf h j) i - (σ_step j (P.yPastOf h j)).exp_val (R' i)| ≤ u_star ^ 2 := by
            intro j hj
            have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
            let y_past := P.yPastOf h j
            let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
            let F_j := WUP.FeedbackInfo.feedbackFieldOp tests (hashedStepU n K M q X W j) (1 / 2)
              (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext j)
            let Lj := hashedStepSlots n K M q X W j.val
            let σ := multiSlotReplay F_j R' (2 * hashedStepU n K M q X W j / Real.sqrt (Lj : ℝ)) Lj
              (hashedStepSlots_pos n K M q X W j.val) ω
            have hσ_eq : σ_step j y_past = σ := by dsimp only [σ_step]; simp only [hjpos.ne', ↓reduceIte]; rfl
            rw [hσ_eq]
            have hrf := (hashed_readout_and_field F_j R' (hashedStepBins_pos n K M q X W j.val)
              (hashedStepSlots_pos n K M q X W j.val) le_rfl (hstepU_pos j) (hlog_step j)
              hashedZeta_pos hashedZeta_bound hW0.le
              (by
                have hls := hashedStepSlots_isLeastPowFour n K M q X W j.val hW0.le
                rcases hls with ⟨_, _, hsw, _⟩
                have hnat : hashedStepU_nat n K M q X W j.val = hashedStepU n K M q X W j := by
                  unfold hashedStepU_nat
                  have hlt : j.val < (mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1 := j.isLt
                  simp only [hlt, ↓reduceDIte]; rfl
                simpa [hnat, Lj] using hsw)
              rfl hR_norm hsum_R2_le ω).1 i
            have hh_eq : P.hVal j y_past i =
                probExpect (multiSlotLaw F_j R' (2 * hashedStepU n K M q X W j / Real.sqrt (Lj : ℝ))
                  (hashedStepBins_pos n K M q X W j.val) Lj ω) (fun traj => hashedYOut Lj traj i) /
                  (2 * hashedStepU n K M q X W j) := by
              unfold WUP.FeedbackInfo.FeedbackProtocol.hVal
              have hd1 : P.d_mult j i = 1 := rfl
              rw [hd1, one_div, inv_mul_eq_div]; congr 1
              change probExpect (probMap (S.decode j.val) ((S.shotPOVM j y_past).measure ω))
                (fun y => P.shotSignSum j.val y i) = _
              rw [probExpect_map]
              have hmeas : (S.shotPOVM j y_past).measure ω =
                  multiSlotLaw F_j R' (2 * hashedStepU n K M q X W j / Real.sqrt (Lj : ℝ))
                    (hashedStepBins_pos n K M q X W j.val) Lj ω := by
                dsimp only [S, hashedFeedbackSpec]; simp only [hjpos.ne', ↓reduceIte]
                exact multiSlotPOVM_measure _ _ _ _ _ _
              rw [hmeas]; congr 1; funext traj; exact hdecode_sum j traj i
            rw [hh_eq]
            have hqi_le : Real.sqrt (σ.exp_val (R' i ^ 2)) ≤ 1 / 2 := by
              have h2 := (WUP.FeedbackInfo.exp_val_sq_bounds σ (R' i)).2
              have h3 : σ.exp_val (R' i ^ 2) ≤ (1 / 2 : ℝ) ^ 2 := by
                have := pow_le_pow_left₀ (norm_nonneg (R' i).mat) (hR_norm i) 2; linarith
              exact (Real.sqrt_le_sqrt h3).trans (by rw [Real.sqrt_sq (by norm_num)])
            have huj2 : (hashedStepU n K M q X W j) ^ 2 ≤ u_star ^ 2 :=
              pow_le_pow_left₀ (hstepU_pos j).le (hstepU_le j) 2
            calc |probExpect _ _ / (2 * hashedStepU n K M q X W j) - σ.exp_val (R' i)|
                ≤ 2 * (hashedStepU n K M q X W j) ^ 2 * Real.sqrt (σ.exp_val (R' i ^ 2)) := hrf
              _ ≤ 2 * u_star ^ 2 * (1 / 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left huj2 (by norm_num)) hqi_le (Real.sqrt_nonneg _) (by positivity)
              _ = u_star ^ 2 := by ring
          calc |∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
                  (P.piWeight j * P.hVal j (P.yPastOf h j) i - P.piWeight j * (σ_step j (P.yPastOf h j)).exp_val (R' i))|
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
                  |P.piWeight j * (P.hVal j (P.yPastOf h j) i - (σ_step j (P.yPastOf h j)).exp_val (R' i))| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [← mul_sub]))
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), P.piWeight j * u_star ^ 2 := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hpnn : 0 ≤ P.piWeight j := (hsched.2.2.2.2.2.1 j (Finset.mem_filter.mp hj).2).1
                rw [abs_mul, abs_of_nonneg hpnn]
                exact mul_le_mul_of_nonneg_left (hj_b j hj) hpnn
            _ = u_star ^ 2 := by
                have hpi_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
                    (P.piWeight : Fin (T + 1) → ℝ) j) = 1 := hsched.2.2.2.2.2.2
                have hsmul : (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
                    (P.piWeight : Fin (T + 1) → ℝ) j * u_star ^ 2) =
                    (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
                    (P.piWeight : Fin (T + 1) → ℝ) j) * u_star ^ 2 :=
                  (Finset.sum_mul _ (P.piWeight : Fin (T + 1) → ℝ) (u_star ^ 2)).symm
                exact hsmul.trans (by rw [hpi_sum, one_mul])
            _ ≤ 1 / 64 := hu_star_sq_10.trans (by norm_num)
        have hsub_ev : ∀ h : WUP.FeedbackInfo.DepPrefix P.StepOut (T + 1),
            (1 / 32 : ℝ) < |P.hHat u_star h i - mBar h i| →
            (1 / 64 : ℝ) ≤ |P.hHat u_star h i - P.hBar h i| := fun h hgt => by
          have htri := abs_sub_le (P.hHat u_star h i) (P.hBar h i) (mBar h i)
          linarith [hbias_pt h]
        have h1 := (probEvent_mono P.stepLaw hsub_ev).trans (hrates.2.2 i (θ := 1 / 64) (by norm_num))
        have hexp_ge : Real.log (2 * (X : ℝ)) ≤
            (hp.B : ℝ) * (hp.s : ℝ) * u_star ^ 2 * (1 / 64 : ℝ) ^ 2 / (4 * 2) := by
          have hlog_le : Real.log (2 * (X : ℝ)) ≤ (hp.g : ℝ) + 1 := by
            rw [Real.log_le_iff_le_exp (by positivity)]
            have h2X : 2 * (X : ℝ) ≤ (2 : ℝ) ^ (hp.g + 1) := by
              have h2g : X ^ 2 ≤ 2 ^ hp.g := Nat.le_pow_clog (by norm_num) (X ^ 2)
              have hX_le : (X : ℝ) ≤ (2 : ℝ) ^ hp.g := by
                have hnat : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
                exact_mod_cast hnat.trans h2g
              rw [pow_succ]; linarith
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hpow : (2 : ℝ) ^ (hp.g + 1) ≤ Real.exp ((hp.g + 1 : ℕ) : ℝ) := by
              have := pow_le_pow_left₀ (by norm_num) h2e (hp.g + 1)
              rwa [← Real.exp_nat_mul, mul_one] at this
            push_cast at hpow; exact h2X.trans hpow
          have hB_ge : 4096 * (512 * (hp.r : ℝ)) ≤ (hp.B : ℝ) := by
            have h1 : 4096 ≤ hashedLambda := by unfold hashedLambda; norm_num
            have h2 : hashedLambda * (hp.s : ℝ) ≤ (hp.B : ℝ) := Nat.le_ceil _
            calc 4096 * (512 * (hp.r : ℝ)) ≤ hashedLambda * (hp.s : ℝ) := mul_le_mul h1 hs_ge (by positivity) (by positivity)
              _ ≤ (hp.B : ℝ) := h2
          have hsu_ge : (1 / 64 : ℝ) ≤ (hp.s : ℝ) * u_star ^ 2 := by
            rw [hu_star_sq]
            have h1 := mul_le_mul_of_nonneg_right hs_ge (show 0 ≤ 1 / (32768 * (hp.r : ℝ)) by positivity)
            have h2 : 512 * (hp.r : ℝ) * (1 / (32768 * (hp.r : ℝ))) = 1 / 64 := by field_simp [hr_pos.ne']; ring
            linarith
          have hg1_le_r : (hp.g : ℝ) + 1 ≤ (hp.r : ℝ) := by
            have hg1r : (1 : ℝ) ≤ (Nat.clog 2 (X ^ 2) : ℝ) := by exact_mod_cast hg1
            have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            dsimp only [hp, mkHashedParams]; push_cast
            nlinarith
          calc Real.log (2 * (X : ℝ)) ≤ (hp.g : ℝ) + 1 := hlog_le
            _ ≤ (hp.r : ℝ) := hg1_le_r
            _ ≤ (4096 * (512 * (hp.r : ℝ))) * (1 / 64 : ℝ) * (1 / 64 : ℝ) ^ 2 / (4 * 2) := by linarith
            _ ≤ (hp.B : ℝ) * ((hp.s : ℝ) * u_star ^ 2) * (1 / 64 : ℝ) ^ 2 / (4 * 2) := by
                have := mul_le_mul hB_ge hsu_ge (by norm_num) (by positivity)
                linarith
            _ = (hp.B : ℝ) * (hp.s : ℝ) * u_star ^ 2 * (1 / 64 : ℝ) ^ 2 / (4 * 2) := by ring
        calc probEvent P.stepLaw _
            ≤ 2 * Real.exp (-((hp.B : ℝ) * (hp.s : ℝ) * u_star ^ 2 * (1 / 64 : ℝ) ^ 2 / (4 * 2))) := by
              refine h1.trans (le_of_eq ?_)
              congr 2; change -((hp.B : ℝ)) * (hp.s : ℝ) * u_star ^ 2 * (1 / 64 : ℝ) ^ 2 / (4 * 2) = _; ring
          _ ≤ 2 * Real.exp (-Real.log (2 * (X : ℝ))) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp_ge)) (by norm_num)
          _ = 1 / (X : ℝ) := by
              rw [Real.exp_neg, Real.exp_log (by positivity)]
              have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
              field_simp [hXpos.ne']
    exact hrun_rates

/-- **Unconditional `HashedFeedbackRateSpec` directly instantiated from certified
    `WUP.FeedbackInfo.prop_feedback_rates_general` + `WUP.WeakMeasurement.CountSketch`
    (Option (i) uniform-stop field when `L = 1`, Option (ii) Holevo dimension bound when `L > 1`,
    ZERO oracles, ZERO proxies!).** -/
def hashedFeedbackRateSpec_of_feedbackInfo : HashedFeedbackRateSpec where
  C_hash := hashedCHash
  C_star := hashedCStar
  hC_hash := hashedCHash_ge1
  hC_star := hashedCStar_ge1
  run := fun {n K M q X} {W} _hn _hK hM hq hX hW0 hWM R' D' hR0 hR1 hD_def hD_sum =>
    let d := Fin K → QubitVec n
    have hE_bounds : ∀ i : Fin M,
        0 ≤ (2 : ℝ) • R' i ∧ (2 : ℝ) • R' i ≤ (1 : HermitianMat d ℂ) := fun i => by
      refine ⟨?_, ?_⟩
      · rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
        exact (HermitianMat.zero_le_iff.mp (hR0 i)).smul (by norm_num)
      · have hle := hR1 i
        rw [HermitianMat.le_iff] at hle ⊢
        have heq : ((1 : HermitianMat d ℂ) - (2 : ℝ) • R' i).mat =
            ((2 : ℝ) : ℂ) • (((1 / 2 : ℝ) • (1 : HermitianMat d ℂ) - R' i).mat) := by
          ext x y
          simp only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
            Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
          push_cast; ring
        rw [heq]
        exact hle.smul (by norm_num)
    have hR_op : ∀ i : Fin M,
        (open scoped Matrix.Norms.L2Operator in ‖(R' i).mat‖ ≤ 1 / 2) ∧ R' i ^ 2 ≤ D' i := fun i => by
      have hop := effect_half_op_bounds (fun j => (2 : ℝ) • R' j)
        (fun j => (hE_bounds j).1) (fun j => (hE_bounds j).2) i
      dsimp only at hop
      have h1 : (1 / 2 : ℝ) • ((2 : ℝ) • R' i) = R' i := by rw [smul_smul]; norm_num
      have h2 : (1 / 4 : ℝ) • ((2 : ℝ) • R' i) = D' i := by rw [smul_smul, hD_def i]; norm_num
      rw [h1, h2] at hop
      exact ⟨hop.2.2.1, hop.2.2.2⟩
    have hR_norm : ∀ i : Fin M, open scoped Matrix.Norms.L2Operator in ‖(R' i).mat‖ ≤ 1 / 2 :=
      fun i => (hR_op i).1
    have hD_ge : ∀ i : Fin M, R' i ^ 2 ≤ D' i := fun i => (hR_op i).2
    let hp := mkHashedParams n K M q X W
    let u_star := hashedUStar n K M q X W
    let S := hashedFeedbackSpec (W := W) hM hq hX R' D' hD_ge
    let tests : Fin M → QuantumTest d := fun i => mkQuantumTestOfRD (R' i) (D' i) (hD_ge i)
    have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
    have hg1 : 1 ≤ hp.g := Nat.clog_pos (by norm_num) (by nlinarith : 1 < X ^ 2)
    have hgr : hp.g ≤ hp.r := by
      dsimp only [hp, mkHashedParams]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hr1 : 1 ≤ hp.r := le_trans hg1 hgr
    have hγ0 : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    have hγ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have hs_bds := WUP.InfoGain.rotStep_bounds hr1 hγ0 hγ1
    have hs_pos_nat : 0 < hp.s := hs_bds.1
    have hs_le : (hp.s : ℝ) ≤ 1024 * (hp.r : ℝ) := by
      have h1 := hs_bds.2.2; change (hp.s : ℝ) ≤ 512 * ((hp.r : ℝ) / (1 / 2)) at h1; linarith
    have hu_star_pos : 0 < u_star := by unfold u_star hashedUStar; positivity
    have hu_star_sq : u_star ^ 2 = 1 / (32768 * (hp.r : ℝ)) := by
      unfold u_star hashedUStar; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hu_star_sq_10 : u_star ^ 2 ≤ (2 : ℝ) ^ (-(10 : ℤ)) := by
      rw [hu_star_sq]
      have hr1r : (1 : ℝ) ≤ (hp.r : ℝ) := by exact_mod_cast hr1
      rw [show (2 : ℝ) ^ (-(10 : ℤ)) = 1 / 1024 by norm_num]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hrun_rates := hashedRun_rates hM hq hX hW0 hWM R' D' hR_norm hD_ge hD_sum
    { g_turns := hp.g
      hg_turns := rfl
      r_rot := hp.r
      hr_rot := by
        dsimp only [hp, mkHashedParams, hashedCStar]; push_cast
        have hg_nn : (0 : ℝ) ≤ (Nat.clog 2 (X ^ 2) : ℝ) := Nat.cast_nonneg _
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith
      u_star := u_star
      hu_pos := hu_star_pos
      hu_cold := Or.inr hu_star_sq_10
      hu_inv_bound := by
        unfold u_star hashedUStar hashedCStar
        rw [one_div_one_div]
        have hsqrt_le : Real.sqrt (32768 * (hp.r : ℝ)) ≤ 32768 * (hp.r : ℝ) := by
          have h1 : (1 : ℝ) ≤ 32768 * (hp.r : ℝ) := by
            have hr1r : (1 : ℝ) ≤ (hp.r : ℝ) := by exact_mod_cast hr1
            linarith
          calc Real.sqrt (32768 * (hp.r : ℝ))
              ≤ Real.sqrt ((32768 * (hp.r : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = 32768 * (hp.r : ℝ) := Real.sqrt_sq (by linarith)
        refine hsqrt_le.trans ?_
        dsimp only [hp, mkHashedParams]; push_cast
        have hg_nn : (0 : ℝ) ≤ (Nat.clog 2 (X ^ 2) : ℝ) := Nat.cast_nonneg _
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith
      k_bins := 2 ^ Nat.clog 2 (n * K + Nat.ceil (Real.logb 2 (1 / u_star)))
      hk_bins := rfl
      proto := S.estProto u_star
      hbatches := fun tr => by
        have h1 := S.transcriptCopies_estProto u_star tr
        have hB_le : (hp.B : ℝ) ≤ (hashedLambda + 1) * (hp.s : ℝ) := by
          have hceil : (hp.B : ℝ) ≤ hashedLambda * (hp.s : ℝ) + 1 :=
            (Nat.ceil_lt_add_one (by have := hashedLambda_ge1; positivity)).le
          have hs1 : (1 : ℝ) ≤ (hp.s : ℝ) := by exact_mod_cast hs_pos_nat
          linarith
        have h2 : (((hp.g + 1) * hp.s * hp.B : ℕ) : ℝ) ≤ hashedCHash * (q : ℝ) ^ 2 * ((hp.g : ℝ) + 1) ^ 3 := by
          push_cast
          have hΛ1 : 0 ≤ hashedLambda + 1 := by linarith [hashedLambda_ge1]
          have hC_ge : (hashedLambda + 1) * (1024 * 18 * (2 : ℝ) ^ (20 : ℕ)) ^ 2 ≤ hashedCHash := le_max_right _ _
          have hr_eq : (hp.r : ℝ) = 18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (hp.g : ℝ) := by
            dsimp only [hp, mkHashedParams]; push_cast; ring
          have hg_le : (hp.g : ℝ) ≤ (hp.g : ℝ) + 1 := by linarith
          calc ((hp.g : ℝ) + 1) * (hp.s : ℝ) * (hp.B : ℝ)
              ≤ ((hp.g : ℝ) + 1) * (hp.s : ℝ) * ((hashedLambda + 1) * (hp.s : ℝ)) := by gcongr
            _ = (hashedLambda + 1) * ((hp.g : ℝ) + 1) * (hp.s : ℝ) ^ 2 := by ring
            _ ≤ (hashedLambda + 1) * ((hp.g : ℝ) + 1) * (1024 * (hp.r : ℝ)) ^ 2 := by gcongr
            _ = (hashedLambda + 1) * (1024 * 18 * (2 : ℝ) ^ (20 : ℕ)) ^ 2 *
                  (q : ℝ) ^ 2 * (((hp.g : ℝ) + 1) * (hp.g : ℝ) ^ 2) := by rw [hr_eq]; ring
            _ ≤ hashedCHash * (q : ℝ) ^ 2 * ((hp.g : ℝ) + 1) ^ 3 := by
                have hcub : ((hp.g : ℝ) + 1) * (hp.g : ℝ) ^ 2 ≤ ((hp.g : ℝ) + 1) ^ 3 := by
                  have hgn : 0 ≤ (hp.g : ℝ) := Nat.cast_nonneg _; nlinarith
                calc (hashedLambda + 1) * (1024 * 18 * (2 : ℝ) ^ (20 : ℕ)) ^ 2 *
                        (q : ℝ) ^ 2 * (((hp.g : ℝ) + 1) * (hp.g : ℝ) ^ 2)
                    ≤ hashedCHash * (q : ℝ) ^ 2 * (((hp.g : ℝ) + 1) * (hp.g : ℝ) ^ 2) := by gcongr
                  _ ≤ hashedCHash * (q : ℝ) ^ 2 * ((hp.g : ℝ) + 1) ^ 3 := by
                      have := hashedCHash_ge1; gcongr
        exact h1.trans h2
      replay := fun tr => hashedReplayChannelOfRecord (W := W) hM hq hX R' D' hD_ge (S.recordOfTranscript u_star tr)
      hmse := fun ω => by
        rw [S.probExpect_estProto_record u_star ω
          (fun rec => ∑ i : Fin M, (((hashedReplayChannelOfRecord (W := W) hM hq hX R' D' hD_ge rec).apply ω).exp_val (R' i) - ω.exp_val (R' i)) ^ 2)]
        have hrew : (fun rec : WUP.FeedbackInfo.DepPrefix S.StepOut (hp.g * WUP.InfoGain.rotStep hp.r (1 / 2) + 1) =>
              ∑ i : Fin M,
                (((hashedReplayChannelOfRecord (W := W) hM hq hX R' D' hD_ge rec).apply ω).exp_val (R' i) - ω.exp_val (R' i)) ^ 2) =
            (fun rec => WUP.InfoGain.vecNormSq (fun i =>
              (∑ j ∈ Finset.univ.filter (fun j : Fin (hp.g * WUP.InfoGain.rotStep hp.r (1 / 2) + 1) => 0 < j.val),
                (S.toFeedbackProtocol ω).piWeight j *
                  ((if j.val = 0 then ω else
                    multiSlotReplay
                      (WUP.FeedbackInfo.feedbackFieldOp tests (hashedStepU n K M q X W j) (1 / 2)
                        (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2))
                          (fun k i' => if hk : k.val < j.val then (S.toFeedbackProtocol ω).yPastOf rec j ⟨k.val, hk⟩ i' else 0) j))
                      R' (2 * hashedStepU n K M q X W j / Real.sqrt (hashedStepSlots n K M q X W j.val : ℝ))
                      (hashedStepSlots n K M q X W j.val) (hashedStepSlots_pos n K M q X W j.val) ω).exp_val (R' i))) -
              ω.exp_val (R' i))) := by
          funext rec; unfold WUP.InfoGain.vecNormSq
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hashedReplayChannelOfRecord_exp_val (W := W) hM hq hX R' D' hD_ge rec ω i]
          congr 2; refine Finset.sum_congr rfl fun j hj => ?_
          simp only [(Finset.mem_filter.mp hj).2.ne', ↓reduceIte]; rfl
        rw [hrew]
        exact (hrun_rates ω).1
      htail := fun ω i => by
        have hpt_out : ∀ tr : AdaptiveBatchProtocol.Transcript (S.estProto u_star),
            AdaptiveBatchProtocol.transcriptOut tr i = S.hHat u_star (S.recordOfTranscript u_star tr) i := fun tr =>
          congrFun (S.transcriptOut_estProto_eq u_star tr) i
        simp_rw [hpt_out]
        have hev := S.probEvent_estProto_record_eq u_star ω rfl
          (fun rec => (1 / 32 : ℝ) < |S.hHat u_star rec i - ((hashedReplayChannelOfRecord (W := W) hM hq hX R' D' hD_ge rec).apply ω).exp_val (R' i)|)
          (fun rec => (1 / 32 : ℝ) < |(S.toFeedbackProtocol ω).hHat u_star rec i -
            ∑ j ∈ Finset.univ.filter (fun j : Fin (hp.g * hp.s + 1) => 0 < j.val),
              (S.toFeedbackProtocol ω).piWeight j *
                ((if j.val = 0 then ω else
                  multiSlotReplay
                    (WUP.FeedbackInfo.feedbackFieldOp tests (hashedStepU n K M q X W j) (1 / 2)
                      (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2))
                        (fun k i' => if hk : k.val < j.val then (S.toFeedbackProtocol ω).yPastOf rec j ⟨k.val, hk⟩ i' else 0) j))
                    R' (2 * hashedStepU n K M q X W j / Real.sqrt (hashedStepSlots n K M q X W j.val : ℝ))
                    (hashedStepSlots n K M q X W j.val) (hashedStepSlots_pos n K M q X W j.val) ω).exp_val (R' i))|)
          (fun rec => by
            rw [hashedReplayChannelOfRecord_exp_val (W := W) hM hq hX R' D' hD_ge rec ω i]
            dsimp only [StateIndepFeedbackSpec.castRec]
            refine iff_of_eq (congrArg (fun x => (1 / 32 : ℝ) < |S.hHat u_star rec i - x|) ?_)
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [(Finset.mem_filter.mp hj).2.ne', ↓reduceIte]
            rfl)
        rw [hev]; exact (hrun_rates ω).2 i }

lemma hashedFeedbackRateSpec_of_feedbackInfo_C_hash :
    hashedFeedbackRateSpec_of_feedbackInfo.C_hash = hashedCHash := rfl

lemma hashedFeedbackRateSpec_of_feedbackInfo_C_star :
    hashedFeedbackRateSpec_of_feedbackInfo.C_star = hashedCStar := rfl

end HashedFeedbackRateInstance

/-! ## Section 4: Unconditional Appendix H & Main Theorem 2 Exports (ZERO Engine Oracles!) -/

section UnconditionalHeadlines

/-- **Proposition H.3 (Ideal Single-Pass Peeling, `prop:single-pass-peeling`, 100% UNCONDITIONAL):**
    ZERO external oracle specs! Directly instantiates `prop_single_pass_peeling_ideal_of_engine`
    with `freshL2EngineSpec_of_feedbackInfo`. -/
theorem prop_single_pass_peeling_ideal {n M S k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    (∃ (B_f : ℕ) (P_f : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f),
      (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_f,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) ≤
        (4 * 2 * 4096 * 18 ^ 4 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 * (paperLog ((M : ℝ) / ε)) ^ 5) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.protocolLaw P_f ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2))) ∧
    (∃ (B_r S_r : ℕ)
      (P_r : (Fin S_r → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (hmeas : ∀ (ρ : MState (QubitVec n)) (traj : Fin J → PeelingSigns M),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P_r u) ρ traj : ℝ))),
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ (u : Fin S_r → ℝ) (tr : AdaptiveBatchProtocol.Transcript (P_r u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let P_comp : ℕ := Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) +
          16 * keepStepsSpec (peelingX M l : ℝ)
        (2 * (M + P_comp) : ℝ) + 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) ≤
          (2 : ℝ) ^ (50 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (avgOutputLaw P_r hmeas ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2))) :=
  prop_single_pass_peeling_ideal_of_engine hn hM hS hε0 hε1 hMeps2 hkq hkq_le O hO
    freshL2EngineSpec_of_feedbackInfo

/-- **Proposition H.3 (Compiled Single-Pass Peeling, `prop:single-pass-peeling`, parameterized ONLY by `SolovayKitaevSpec`):**
    Directly instantiates `prop_single_pass_peeling_of_engine` with `freshL2EngineSpec_of_feedbackInfo`. -/
theorem prop_single_pass_peeling {n M a S k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (∃ (B_f : ℕ) (P_f : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f),
      (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_f,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) ≤
        (4 * 2 * 4096 * 18 ^ 4 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 * (paperLog ((M : ℝ) / ε)) ^ 5) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.protocolLaw P_f ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2))) ∧
    (∃ (B_r S_r : ℕ)
      (P_r : (Fin S_r → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (hmeas : ∀ (ρ : MState (QubitVec n)) (traj : Fin J → PeelingSigns M),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P_r u) ρ traj : ℝ))),
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ (u : Fin S_r → ℝ) (tr : AdaptiveBatchProtocol.Transcript (P_r u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let res := projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk
        let P_comp : ℕ := Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) +
          16 * keepStepsSpec (peelingX M l : ℝ)
        (2 * (M + P_comp) : ℝ) + (res.auxQubits : ℝ) ≤
          (2 : ℝ) ^ (50 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) ∧
      ((∑ j : Fin J,
        (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ) ^ 3) *
          ((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
            (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ)) ≤
        sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 9)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (avgOutputLaw P_r hmeas ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2))) :=
  prop_single_pass_peeling_of_engine hn hM haS hS hε0 hε1 hMeps2 hkq hkq_le O hO U_O hU_O hU_zb sk
    freshL2EngineSpec_of_feedbackInfo

/-- **Lemma H.5 (`lem:shared-qsvt-compile`, parameterized ONLY by `SolovayKitaevSpec`):**
    Directly instantiates `lem_shared_qsvt_compile_of_engine` with `freshL2EngineSpec_of_feedbackInfo`. -/
theorem lem_shared_qsvt_compile {n M a S k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let N_shots : ℕ := max 1 ⌈(4 * 2 * 4096 * 18 ^ 4 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
      (paperLog ((M : ℝ) / ε)) ^ 5⌉₊
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
        (freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) ≤
      (N_shots : ℝ)) ∧
    (∀ (s : ℕ) (hs : 1 ≤ s) (c_μ C : ℝ), 0 ≤ c_μ → 4 * c_μ ^ 2 ≤ C → 256 ≤ C →
      (∀ (Ω : Type) [Fintype Ω] (μ : ProbDistribution Ω) (Abort : Fin N_shots → Fin M → Ω → Prop)
        [∀ t i, DecidablePred (Abort t i)],
        (∀ t i, probEvent μ (Abort t i) ≤ 1 / (40 * (M : ℝ) ^ 3 * (N_shots : ℝ))) →
        probEvent μ (fun ω => ∃ t : Fin N_shots, ∃ i : Fin M, Abort t i ω) ≤ 1 / (40 * (M : ℝ) ^ 2)) ∧
      (∀ (K_hist : ℕ) (a_c : Fin K_hist → ℝ) (u_k : Fin K_hist → ℝ) (y : Fin K_hist → Fin M → ℝ)
        (u_j c_a c_u : ℝ), 0 ≤ u_j → 0 ≤ c_a → 0 ≤ c_u →
        ∑ k : Fin K_hist, |a_c k| ≤ c_a * (s : ℝ) →
        (∀ k : Fin K_hist, a_c k ≠ 0 → 0 < u_k k ∧ u_j ≤ 2 * u_k k) →
        (∀ k i, (2 * u_k k * y k i) ^ 2 ≤ C * paperLog ((M * N_shots : ℕ) : ℝ) / (s : ℝ)) →
        u_j * Real.sqrt (s : ℝ) ≤ c_u →
        let v : Fin M → ℝ := fun i => 32 * u_j * ((∑ k : Fin K_hist, a_c k * y k i) - 1 / 4)
        (u_j / 2) * ∑ i : Fin M, (|v i| + 1) ≤
          ((M : ℝ) / 2) * (32 * c_a * c_u * Real.sqrt (C * paperLog ((M * N_shots : ℕ) : ℝ)) +
            8 * u_j ^ 2 + u_j))) ∧
    (∀ (A d : Type) [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
      (u : ℝ) (_hu : 0 < u) (v : Fin M → ℝ) (E : Fin M → HermitianMat d ℂ)
      (U_E : Fin M → Matrix (A × d) (A × d) ℂ)
      (_hUE : ∀ i, U_E i ∈ Matrix.unitaryGroup (A × d) ℂ)
      (_hUE_zb : ∀ i, zeroBlock (U_E i) = (E i).mat),
      let _ : NeZero M := ⟨by omega⟩
      let t_scale : ℝ := (u / 2) * ∑ i : Fin M, (|v i| + 1)
      let H_mat : Matrix (QubitVec M × d) (QubitVec M × d) ℂ :=
        ∑ i : Fin M,
          ((((u / 2) * v i : ℝ) : ℂ) • (Matrix.of fun p q => if p.1 = q.1 then (E i).mat p.2 q.2 else 0) +
           ((u / 2 : ℝ) : ℂ) • (Matrix.of fun p q => probeZ M i p.1 q.1 * (E i).mat p.2 q.2))
      ∃ U_H : Matrix ((Fin (2 * M) × A) × (QubitVec M × d)) ((Fin (2 * M) × A) × (QubitVec M × d)) ℂ,
        IsBlockEncoding U_H H_mat t_scale 0) ∧
    (∀ (α Out : Type) [Fintype α] [Fintype Out] [DecidableEq Out] (p : ℕ)
      (K_real K_ideal : (k : Fin N_shots) → (Fin k.val → α) → ProbDistribution α)
      (ε_vec H_norm : Fin N_shots → ℝ) (D_out : Fin N_shots → ℕ),
      (∀ (k : Fin N_shots) (h : Fin k.val → α),
        tvDist (K_real k h) (K_ideal k h) ≤
          ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ))) →
      (∀ k : Fin N_shots,
        ε_vec k + (D_out k : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + H_norm k * (2 : ℝ) ^ (-(p : ℝ)) ≤
          1 / (40 * (M : ℝ) ^ 2 * (N_shots : ℝ))) →
      ∀ (compiledLaw : ProbDistribution (Fin N_shots → α)),
        tvDist compiledLaw (pathLaw N_shots K_real) ≤ 1 / (40 * (M : ℝ) ^ 2) →
        ∀ (decide : (Fin N_shots → α) → Out),
          tvDist (probMap decide compiledLaw) (probMap decide (pathLaw N_shots K_ideal)) ≤
            1 / (20 * (M : ℝ) ^ 2)) ∧
    ((∑ j : Fin J,
      let l := J - 1 - j.val
      let shots_j : ℝ := (peelingStages M k_q l : ℝ) *
        (freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M l : ℝ)) ^ 3)
      let callsPerShot : ℝ := (2 : ℝ) ^ (12 : ℕ) * (M : ℝ) * (peelingAExp M l : ℝ)
      shots_j * callsPerShot *
        ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ)) ≤
      sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
        L_gate ^ (sk.polyDeg + 10)) ∧
    (sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 10) ≤
      sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (176 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
        (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 15)) ∧
    (∀ j : Fin J,
      let l := J - 1 - j.val
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      (M : ℝ) + (res.auxQubits : ℝ) + 20 * paperLog ((M : ℝ) / ε) ≤
        (M : ℝ) + 35000 * ((S : ℝ) + paperLog ((M : ℝ) / ε))) :=
  lem_shared_qsvt_compile_of_engine hn hM haS hS hε0 hε1 hMeps2 hkq hkq_le O hO U_O hU_O hU_zb sk
    freshL2EngineSpec_of_feedbackInfo

/-- **Theorem H.8 (Ideal Probe-Space Shadow Tomography, `thm:probe-space`, 100% UNCONDITIONAL):**
    ZERO external oracle specs! Directly instantiates `thm_probe_space_ideal_of_engine`
    with `hashedFeedbackRateSpec_of_feedbackInfo`. -/
theorem thm_probe_space_ideal {n M S k_q : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
    ∃ (B_s : ℕ) (P_s : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B_s),
      (B_s : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_s,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedFeedbackRateSpec_of_feedbackInfo.C_hash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let K_j := peelingK M k_q j.val l
        let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K_j +
          Nat.ceil (Real.logb 2 (hashedFeedbackRateSpec_of_feedbackInfo.C_star * (q : ℝ) * ((g_of l : ℝ) + 1))))
        ((n * K_j : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) ≤
          (2 : ℝ) ^ (40 : ℕ) * paperLog hashedFeedbackRateSpec_of_feedbackInfo.C_star *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P_s (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ) :=
  thm_probe_space_ideal_of_engine hn hM hS hε0 hε1 hMeps2 hδ0 hδ1 hkq hkq_le O hO
    hashedFeedbackRateSpec_of_feedbackInfo

/-- **Theorem H.8 (Compiled Probe-Space Shadow Tomography, `thm:probe-space`, parameterized ONLY by `SolovayKitaevSpec`):**
    Directly instantiates `thm_probe_space_of_engine` with `hashedFeedbackRateSpec_of_feedbackInfo`. -/
theorem thm_probe_space {n M a S k_q : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let b_runs : ℕ := 2 * k_med + 1
    let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
    let stageBatches : ℕ → ℝ := fun l =>
      (4096 * (1 + k_q) : ℝ) + hashedFeedbackRateSpec_of_feedbackInfo.C_hash * (q : ℝ) ^ 2 * ((g_of l : ℝ) + 1) ^ 3
    ∃ (B_s : ℕ) (P_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_s),
      (B_s : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript (medianAmpProto k_med P_one),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedFeedbackRateSpec_of_feedbackInfo.C_hash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let K_j := peelingK M k_q j.val l
        let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
        let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K_j +
          Nat.ceil (Real.logb 2 (hashedFeedbackRateSpec_of_feedbackInfo.C_star * (q : ℝ) * ((g_of l : ℝ) + 1))))
        ((n * K_j : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + (res.auxQubits : ℝ) ≤
          (2 : ℝ) ^ (40 : ℕ) * paperLog hashedFeedbackRateSpec_of_feedbackInfo.C_star *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      ((b_runs : ℝ) * (∑ j : Fin J,
          let l := J - 1 - j.val
          let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
          (peelingStages M k_q l : ℝ) * stageBatches l * (2 * (peelingX M l : ℝ)) * (res.cliffordTGates : ℝ)) ≤
        sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (170 : ℕ) * hashedFeedbackRateSpec_of_feedbackInfo.C_hash *
          paperLog ((M : ℝ) / δ) *
          (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 70)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw (medianAmpProto k_med P_one) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ ∧
        probEvent (AdaptiveBatchProtocol.protocolLaw P_one ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2) ∧
        ∀ (compRun : ProbDistribution (Fin J → PeelingSigns M)),
          tvDist compRun (AdaptiveBatchProtocol.protocolLaw P_one ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) →
          probEvent (probProdPi (fun _ : Fin b_runs => compRun)) (fun runs =>
            ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) ≤ δ) :=
  thm_probe_space_of_engine hn hM haS hS hε0 hε1 hMeps2 hδ0 hδ1 hkq hkq_le O hO U_O hU_O hU_zb sk
    hashedFeedbackRateSpec_of_feedbackInfo

/-- **Main Theorem 2 (Ideal, `thm:main-general`, 100% UNCONDITIONAL — ZERO EXTERNAL SPECS!):**
    Full-list shadow tomography for `M` arbitrary bounded observables `‖O_i‖ ≤ 1` on `n` qubits
    with all three branches (retained batch, fresh unfiltered, fresh space-optimal CountSketch). -/
theorem thm_main_general_ideal {n M S : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
    (∃ (B_r S_r : ℕ) (P_r : (Fin S_r → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B_r),
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ (u : Fin S_r → ℝ) (tr : AdaptiveBatchProtocol.Transcript (P_r u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let P_comp : ℕ := Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) +
          16 * keepStepsSpec (peelingX M l : ℝ)
        (2 * (M + P_comp) : ℝ) + 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε')) ≤
          (2 : ℝ) ^ (51 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) ∧
      (∀ ρ : MState (QubitVec n),
        avgBox S_r (fun u =>
          probEvent (AdaptiveBatchProtocol.transcriptLaw (P_r u) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|)) ≤ δ)) ∧
    (∃ (B_f : ℕ) (P_f : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B_f),
      (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_f,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (44 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P_f (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ)) ∧
    (∃ (B_s : ℕ) (P_s : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B_s),
      (B_s : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_s,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedFeedbackRateSpec_of_feedbackInfo.C_hash *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let K_j := peelingK M 1 j.val l
        let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K_j +
          Nat.ceil (Real.logb 2 (hashedFeedbackRateSpec_of_feedbackInfo.C_star * (2 : ℝ) * ((g_of l : ℝ) + 1))))
        ((n * K_j : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε')) ≤
          (2 : ℝ) ^ (42 : ℕ) * paperLog hashedFeedbackRateSpec_of_feedbackInfo.C_star *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P_s (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ)) :=
  thm_main_general_ideal_of_engine hn hM hS hε0 hε1 hδ0 hδ1 O hO
    freshL2EngineSpec_of_feedbackInfo hashedFeedbackRateSpec_of_feedbackInfo

/-- **Main Theorem 2 (Compiled, `thm:main-general`, parameterized ONLY by `SolovayKitaevSpec`!):**
    Full-list compiled shadow tomography on `a`-ancilla (`a ≤ S`) block encodings `U_O` with
    Clifford+T gate bounds `Õ(M^2 S / ε + M n / ε^2)`, live qubits `O(S + n ε^{-2} log^2 M)`,
    and `poly(n, M, S, 1/ε, log(1/δ))` time across all three branches. -/
theorem thm_main_general_compiled {n M a S : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let b_runs : ℕ := 2 * k_med + 1
    let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
    let spaceStageBatches : ℕ → ℝ := fun l =>
      (4096 * 2 : ℝ) + hashedFeedbackRateSpec_of_feedbackInfo.C_hash * (2 : ℝ) ^ 2 * ((g_of l : ℝ) + 1) ^ 3
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (∃ (B_r S_r : ℕ)
      (P_r_one : (Fin S_r → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (hmeas_r : ∀ (ρ : MState (QubitVec n)) (traj : Fin J → PeelingSigns M),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P_r_one u) ρ traj : ℝ))),
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ (u : Fin (sumSeeds b_runs (fun _ => S_r)) → ℝ)
        (tr : AdaptiveBatchProtocol.Transcript (seededMedianAmpProto k_med P_r_one u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      ((∑ j : Fin J,
        (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ) ^ 3) *
          ((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
            (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ)) ≤
        sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (171 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 9)) ∧
      (∀ ρ : MState (QubitVec n),
        avgBox (sumSeeds b_runs (fun _ => S_r)) (fun u =>
          probEvent (AdaptiveBatchProtocol.transcriptLaw (seededMedianAmpProto k_med P_r_one u)
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|)) ≤ δ ∧
        ∀ (compRun : ProbDistribution (Fin J → PeelingSigns M)),
          tvDist compRun (avgOutputLaw P_r_one hmeas_r ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) →
          probEvent (probProdPi (fun _ : Fin b_runs => compRun)) (fun runs =>
            ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) ≤ δ)) ∧
    (∃ (B_f : ℕ) (P_f_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f),
      (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript (medianAmpProto k_med P_f_one),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (44 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      ((∑ j : Fin J,
        (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (2 : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          ((2 : ℝ) ^ (12 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ)) *
          ((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
            (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ)) ≤
        sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (174 : ℕ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 10)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw (medianAmpProto k_med P_f_one) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ ∧
        ∀ (compRun : ProbDistribution (Fin J → PeelingSigns M)),
          tvDist compRun (AdaptiveBatchProtocol.protocolLaw P_f_one ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) →
          probEvent (probProdPi (fun _ : Fin b_runs => compRun)) (fun runs =>
            ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) ≤ δ)) ∧
    (∃ (B_s : ℕ) (P_s_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_s),
      (B_s : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript (medianAmpProto k_med P_s_one),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedFeedbackRateSpec_of_feedbackInfo.C_hash *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let K_j := peelingK M 1 j.val l
        let res := projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk
        let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K_j +
          Nat.ceil (Real.logb 2 (hashedFeedbackRateSpec_of_feedbackInfo.C_star * (2 : ℝ) * ((g_of l : ℝ) + 1))))
        ((n * K_j : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + (res.auxQubits : ℝ) ≤
          (2 : ℝ) ^ (42 : ℕ) * paperLog hashedFeedbackRateSpec_of_feedbackInfo.C_star *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      ((b_runs : ℝ) * ∑ j : Fin J,
          (peelingStages M 1 (J - 1 - j.val) : ℝ) * spaceStageBatches (J - 1 - j.val) *
          (2 * (peelingX M (J - 1 - j.val) : ℝ)) *
          ((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
            (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (240 : ℕ) * hashedFeedbackRateSpec_of_feedbackInfo.C_hash *
          paperLog ((M : ℝ) / δ) *
          (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε) ^ (sk.polyDeg + 70)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw (medianAmpProto k_med P_s_one) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun tr => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut tr i - ρ.exp_val (O i)|) ≤ δ ∧
        ∀ (compRun : ProbDistribution (Fin J → PeelingSigns M)),
          tvDist compRun (AdaptiveBatchProtocol.protocolLaw P_s_one ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) →
          probEvent (probProdPi (fun _ : Fin b_runs => compRun)) (fun runs =>
            ∃ i : Fin M, ε < |realMedian (fun r => peelingMidAt J (runs r) i) - ρ.exp_val (O i)|) ≤ δ)) :=
  thm_main_general_compiled_of_engine hn hM haS hS hε0 hε1 hδ0 hδ1 O hO U_O hU_O hU_zb sk
    freshL2EngineSpec_of_feedbackInfo hashedFeedbackRateSpec_of_feedbackInfo

end UnconditionalHeadlines

/-! ## Section 5: Finite-Seed Discretization & Exact `ADAPTGradients` Oracle Witnesses -/

section UnseededRetainedDiscretization

/-- Monomial basis index of degree `≤ K_max` over `d × d` entries of `ρ.m`, `Re/Im`, and `Out`. -/
abbrev PolyBasisIdx (d Out : Type) (K_max : ℕ) : Type :=
  Out × (Σ r : Fin (K_max + 1), Fin r.val → d × d) × Bool

/-- Monomial basis function on `MState d × Out`: degree-`r` product of entries of `ρ.m`
    (taking `.re` or `.im`), supported on output `o₀`. -/
def polyBasisFun {d Out : Type} [Fintype d] [DecidableEq d] [DecidableEq Out] {K_max : ℕ}
    (idx : PolyBasisIdx d Out K_max) (p : MState d × Out) : ℝ :=
  if p.2 = idx.1 then
    let z : ℂ := ∏ t : Fin idx.2.1.1.val, p.1.m (idx.2.1.2 t).1 (idx.2.1.2 t).2
    if idx.2.2 then z.re else z.im
  else 0

/-- Finite-dimensional real subspace of `MState d × Out → ℝ` spanned by monomials of degree `≤ K_max`. -/
def polySubspace (d Out : Type) [Fintype d] [DecidableEq d] [Fintype Out] [DecidableEq Out]
    (K_max : ℕ) : Submodule ℝ (MState d × Out → ℝ) :=
  Submodule.span ℝ (Set.range (polyBasisFun (d := d) (Out := Out) (K_max := K_max)))

lemma mstate_entry_norm_le_one {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (a b : d) : ‖ρ.m a b‖ ≤ 1 := by
  have hpsd : ρ.m.PosSemidef := HermitianMat.zero_le_iff.mp ρ.nonneg
  have hdiag_nn : ∀ x : d, 0 ≤ (ρ.m x x).re := fun x => by
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Pi.single x (1 : ℂ))
    have hre : 0 ≤ (star (Pi.single x (1 : ℂ)) ⬝ᵥ (ρ.m *ᵥ Pi.single x (1 : ℂ))).re :=
      (Complex.le_def.mp hv).1
    simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using hre
  have hdiag_im : ∀ x : d, (ρ.m x x).im = 0 := fun x => by
    have h := congrFun₂ ρ.M.H x x
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_eq_iff_im] at h
    exact h
  have htr : ∑ x : d, (ρ.m x x).re = 1 := by
    have h := ρ.tr
    change Complex.re (∑ x : d, ρ.m x x) = 1 at h
    rwa [Complex.re_sum] at h
  by_cases hab : a = b
  · subst hab
    have hle : (ρ.m a a).re ≤ 1 := by
      rw [← htr]
      exact Finset.single_le_sum (fun x _ => hdiag_nn x) (Finset.mem_univ a)
    have hnorm : ‖ρ.m a a‖ = (ρ.m a a).re := by
      rw [Complex.norm_def, Complex.normSq_apply, hdiag_im a, mul_zero, add_zero, Real.sqrt_mul_self (hdiag_nn a)]
    linarith
  · by_cases hz : ρ.m a b = 0
    · simp [hz]
    · have hnp : 0 < ‖ρ.m a b‖ := norm_pos_iff.mpr hz
      let u : ℂ := -(ρ.m a b) / (‖ρ.m a b‖ : ℂ)
      let v : d → ℂ := Pi.single a u + Pi.single b (1 : ℂ)
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
      have hre : 0 ≤ (star v ⬝ᵥ (ρ.m *ᵥ v)).re := (Complex.le_def.mp hv).1
      have hu_norm : star u * u = 1 := by
        dsimp only [u]
        rw [star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
          neg_mul_neg, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← sq,
          div_self (by exact_mod_cast (sq_pos_of_pos hnp).ne')]
      have hu_cross : star u * ρ.m a b = -(‖ρ.m a b‖ : ℂ) := by
        dsimp only [u]
        rw [star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
          neg_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
        field_simp [(show (‖ρ.m a b‖ : ℂ) ≠ 0 by exact_mod_cast hnp.ne')]
      have hba : ρ.m b a = star (ρ.m a b) := by
        have hH := (congrFun₂ ρ.M.H b a).symm
        rw [Matrix.conjTranspose_apply] at hH
        exact hH
      have hquad : star v ⬝ᵥ (ρ.m *ᵥ v) =
          ρ.m a a + ρ.m b b + star u * ρ.m a b + star (star u * ρ.m a b) := by
        simp only [dotProduct, v, Pi.add_apply, Pi.star_apply, star_add, Pi.single_apply,
          Matrix.mulVec_add, Matrix.mulVec_single, mul_add, add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp),
            Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp),
            Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp),
            Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
        simp only [↓reduceIte, one_mul, star_one, star_mul', star_star, Pi.smul_apply,
          Matrix.col_apply, op_smul_eq_mul, mul_one, hba]
        have h1 : star u * (ρ.m a a * u) = (star u * u) * ρ.m a a := by ring
        rw [h1, hu_norm, one_mul]; ring
      rw [hquad, hu_cross, star_neg, Complex.star_def, Complex.conj_ofReal] at hre
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
      have hsum2 : (ρ.m a a).re + (ρ.m b b).re ≤ 1 := by
        rw [← htr]
        have hsub : ({a, b} : Finset d) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hdiag_nn x
        rwa [Finset.sum_pair hab] at hle
      linarith

lemma polyBasisFun_abs_le_one {d Out : Type} [Fintype d] [DecidableEq d] [DecidableEq Out]
    {K_max : ℕ} (idx : PolyBasisIdx d Out K_max) (p : MState d × Out) :
    |polyBasisFun idx p| ≤ 1 := by
  have hprod_le : ∏ t : Fin idx.2.1.1.val, ‖p.1.m (idx.2.1.2 t).1 (idx.2.1.2 t).2‖ ≤ 1 := by
    have hnn : ∏ t : Fin idx.2.1.1.val, ‖p.1.m (idx.2.1.2 t).1 (idx.2.1.2 t).2‖₊ ≤ 1 :=
      Finset.prod_le_one fun t _ => by
        exact_mod_cast mstate_entry_norm_le_one p.1 (idx.2.1.2 t).1 (idx.2.1.2 t).2
    have hcoe := NNReal.coe_le_coe.mpr hnn
    simpa only [NNReal.coe_prod, NNReal.coe_one, coe_nnnorm] using hcoe
  unfold polyBasisFun
  split_ifs with h1 h2
  · calc |(∏ t : Fin idx.2.1.1.val, p.1.m (idx.2.1.2 t).1 (idx.2.1.2 t).2).re|
        ≤ ‖∏ t : Fin idx.2.1.1.val, p.1.m (idx.2.1.2 t).1 (idx.2.1.2 t).2‖ := Complex.abs_re_le_norm _
      _ = ∏ t : Fin idx.2.1.1.val, ‖p.1.m (idx.2.1.2 t).1 (idx.2.1.2 t).2‖ := norm_prod _ _
      _ ≤ 1 := hprod_le
  · calc |(∏ t : Fin idx.2.1.1.val, p.1.m (idx.2.1.2 t).1 (idx.2.1.2 t).2).im|
        ≤ ‖∏ t : Fin idx.2.1.1.val, p.1.m (idx.2.1.2 t).1 (idx.2.1.2 t).2‖ := Complex.abs_im_le_norm _
      _ = ∏ t : Fin idx.2.1.1.val, ‖p.1.m (idx.2.1.2 t).1 (idx.2.1.2 t).2‖ := norm_prod _ _
      _ ≤ 1 := hprod_le
  · norm_num

/-- Every element of `polySubspace` is uniformly bounded over ALL `(ρ, o) : MState d × Out`. -/
lemma polySubspace_bounded {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [DecidableEq Out]
    {K_max : ℕ} {f : MState d × Out → ℝ} (hf : f ∈ polySubspace d Out K_max) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : MState d × Out, |f p| ≤ C := by
  refine Submodule.span_induction (p := fun g _ => ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |g p| ≤ C) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨idx, rfl⟩; exact ⟨1, zero_le_one, polyBasisFun_abs_le_one idx⟩
  · exact ⟨0, le_rfl, fun _ => by simp⟩
  · rintro g₁ g₂ _ _ ⟨C₁, hC₁, hg₁⟩ ⟨C₂, hC₂, hg₂⟩
    exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun p => (abs_add_le (g₁ p) (g₂ p)).trans (add_le_add (hg₁ p) (hg₂ p))⟩
  · rintro c g _ ⟨C, hC, hg⟩
    exact ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun p => by
      change |c * g p| ≤ |c| * C; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg p) (abs_nonneg c)⟩

/-- Product of a degree-`r₁` monomial in `ρ.m` (`.re`/`.im`) with an element of `polySubspace r₂`
    lies in `polySubspace (r₁ + r₂)` (using Hermiticity `star (ρ.m a b) = ρ.m b a`). -/
lemma polySubspace_mul_monomial {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [DecidableEq Out]
    {r₁ r₂ : ℕ} (a₁ : Fin r₁ → d × d) (isRe : Bool) {f : MState d × Out → ℝ}
    (hf : f ∈ polySubspace d Out r₂) :
    (fun p : MState d × Out =>
      (let z : ℂ := ∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2
       if isRe then z.re else z.im) * f p) ∈ polySubspace d Out (r₁ + r₂) := by
  refine Submodule.span_induction
    (p := fun g _ => (fun p : MState d × Out =>
      (let z : ℂ := ∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2; if isRe then z.re else z.im) * g p) ∈
      polySubspace d Out (r₁ + r₂)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨o₀, ⟨⟨r, hr⟩, a₂⟩, b₂⟩, rfl⟩
    let r_sum : Fin (r₁ + r₂ + 1) := ⟨r₁ + r, by omega⟩
    let a_cat : Fin (r₁ + r) → d × d := fun t =>
      if h : t.val < r₁ then a₁ ⟨t.val, h⟩ else a₂ ⟨t.val - r₁, by change t.val - r₁ < r; have := t.isLt; omega⟩
    let a_conj : Fin (r₁ + r) → d × d := fun t =>
      if h : t.val < r₁ then a₁ ⟨t.val, h⟩ else
        ((a₂ ⟨t.val - r₁, by change t.val - r₁ < r; have := t.isLt; omega⟩).2,
         (a₂ ⟨t.val - r₁, by change t.val - r₁ < r; have := t.isLt; omega⟩).1)
    have hcat_prod : ∀ ρ : MState d,
        (∏ t : Fin (r₁ + r), ρ.m (a_cat t).1 (a_cat t).2) =
        (∏ t : Fin r₁, ρ.m (a₁ t).1 (a₁ t).2) * (∏ t : Fin r, ρ.m (a₂ t).1 (a₂ t).2) := fun ρ => by
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => by dsimp only [a_cat]; simp [t.isLt]
      · refine Finset.prod_congr rfl fun t _ => by
          dsimp only [a_cat]
          have hnot : ¬ r₁ + t.val < r₁ := by omega
          simp [hnot]
    have hconj_prod : ∀ ρ : MState d,
        (∏ t : Fin (r₁ + r), ρ.m (a_conj t).1 (a_conj t).2) =
        (∏ t : Fin r₁, ρ.m (a₁ t).1 (a₁ t).2) * star (∏ t : Fin r, ρ.m (a₂ t).1 (a₂ t).2) := fun ρ => by
      rw [Fin.prod_univ_add, star_prod]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => by dsimp only [a_conj]; simp [t.isLt]
      · refine Finset.prod_congr rfl fun t _ => by
          dsimp only [a_conj]
          have hnot : ¬ r₁ + t.val < r₁ := by omega
          simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
          exact (congrFun₂ ρ.M.H (a₂ t).2 (a₂ t).1).symm
    let b_plus_re : PolyBasisIdx d Out (r₁ + r₂) := (o₀, ⟨r_sum, a_cat⟩, true)
    let b_conj_re : PolyBasisIdx d Out (r₁ + r₂) := (o₀, ⟨r_sum, a_conj⟩, true)
    let b_plus_im : PolyBasisIdx d Out (r₁ + r₂) := (o₀, ⟨r_sum, a_cat⟩, false)
    let b_conj_im : PolyBasisIdx d Out (r₁ + r₂) := (o₀, ⟨r_sum, a_conj⟩, false)
    have hmem : ∀ idx : PolyBasisIdx d Out (r₁ + r₂),
        polyBasisFun idx ∈ polySubspace d Out (r₁ + r₂) := fun idx =>
      Submodule.subset_span ⟨idx, rfl⟩
    cases isRe <;> cases b₂
    · -- Im * Im = (1/2) * Re(z₁ * star z₂) - (1/2) * Re(z₁ * z₂)
      have heq : (fun p : MState d × Out =>
            (∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2).im * polyBasisFun (o₀, ⟨⟨r, hr⟩, a₂⟩, false) p) =
          (1 / 2 : ℝ) • polyBasisFun b_conj_re + (-(1 / 2 : ℝ)) • polyBasisFun b_plus_re := by
        funext ⟨ρ, o⟩; dsimp only [polyBasisFun, b_conj_re, b_plus_re, r_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases ho : o = o₀
        · simp only [ho, ↓reduceIte, Bool.false_eq_true]
          rw [hconj_prod ρ, hcat_prod ρ]
          generalize (∏ t : Fin r₁, ρ.m (a₁ t).1 (a₁ t).2) = z₁
          generalize (∏ t : Fin r, ρ.m (a₂ t).1 (a₂ t).2) = z₂
          simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
        · simp [ho]
      change (fun p : MState d × Out =>
          (∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2).im * polyBasisFun (o₀, ⟨⟨r, hr⟩, a₂⟩, false) p) ∈ _
      rw [heq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _))
    · -- Im * Re = (1/2) * Im(z₁ * z₂) + (1/2) * Im(z₁ * star z₂)
      have heq : (fun p : MState d × Out =>
            (∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2).im * polyBasisFun (o₀, ⟨⟨r, hr⟩, a₂⟩, true) p) =
          (1 / 2 : ℝ) • polyBasisFun b_plus_im + (1 / 2 : ℝ) • polyBasisFun b_conj_im := by
        funext ⟨ρ, o⟩; dsimp only [polyBasisFun, b_plus_im, b_conj_im, r_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases ho : o = o₀
        · simp only [ho, ↓reduceIte, Bool.false_eq_true]
          rw [hconj_prod ρ, hcat_prod ρ]
          generalize (∏ t : Fin r₁, ρ.m (a₁ t).1 (a₁ t).2) = z₁
          generalize (∏ t : Fin r, ρ.m (a₂ t).1 (a₂ t).2) = z₂
          simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
        · simp [ho]
      change (fun p : MState d × Out =>
          (∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2).im * polyBasisFun (o₀, ⟨⟨r, hr⟩, a₂⟩, true) p) ∈ _
      rw [heq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _))
    · -- Re * Im = (1/2) * Im(z₁ * z₂) - (1/2) * Im(z₁ * star z₂)
      have heq : (fun p : MState d × Out =>
            (∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2).re * polyBasisFun (o₀, ⟨⟨r, hr⟩, a₂⟩, false) p) =
          (1 / 2 : ℝ) • polyBasisFun b_plus_im + (-(1 / 2 : ℝ)) • polyBasisFun b_conj_im := by
        funext ⟨ρ, o⟩; dsimp only [polyBasisFun, b_plus_im, b_conj_im, r_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases ho : o = o₀
        · simp only [ho, ↓reduceIte, Bool.false_eq_true]
          rw [hconj_prod ρ, hcat_prod ρ]
          generalize (∏ t : Fin r₁, ρ.m (a₁ t).1 (a₁ t).2) = z₁
          generalize (∏ t : Fin r, ρ.m (a₂ t).1 (a₂ t).2) = z₂
          simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
        · simp [ho]
      change (fun p : MState d × Out =>
          (∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2).re * polyBasisFun (o₀, ⟨⟨r, hr⟩, a₂⟩, false) p) ∈ _
      rw [heq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _))
    · -- Re * Re = (1/2) * Re(z₁ * z₂) + (1/2) * Re(z₁ * star z₂)
      have heq : (fun p : MState d × Out =>
            (∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2).re * polyBasisFun (o₀, ⟨⟨r, hr⟩, a₂⟩, true) p) =
          (1 / 2 : ℝ) • polyBasisFun b_plus_re + (1 / 2 : ℝ) • polyBasisFun b_conj_re := by
        funext ⟨ρ, o⟩; dsimp only [polyBasisFun, b_plus_re, b_conj_re, r_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases ho : o = o₀
        · simp only [ho, ↓reduceIte]
          rw [hconj_prod ρ, hcat_prod ρ]
          generalize (∏ t : Fin r₁, ρ.m (a₁ t).1 (a₁ t).2) = z₁
          generalize (∏ t : Fin r, ρ.m (a₂ t).1 (a₂ t).2) = z₂
          simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
        · simp [ho]
      change (fun p : MState d × Out =>
          (∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2).re * polyBasisFun (o₀, ⟨⟨r, hr⟩, a₂⟩, true) p) ∈ _
      rw [heq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _))
  · have : (fun p : MState d × Out =>
        (let z : ℂ := ∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2; if isRe then z.re else z.im) * (0 : MState d × Out → ℝ) p) = 0 := by
      funext _; simp
    rw [this]; exact Submodule.zero_mem _
  · intro g₁ g₂ _ _ ih₁ ih₂
    have : (fun p : MState d × Out =>
        (let z : ℂ := ∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2; if isRe then z.re else z.im) * (g₁ + g₂) p) =
        (fun p => (let z : ℂ := ∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2; if isRe then z.re else z.im) * g₁ p) +
        (fun p => (let z : ℂ := ∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2; if isRe then z.re else z.im) * g₂ p) := by
      funext _; simp [mul_add]
    rw [this]; exact Submodule.add_mem _ ih₁ ih₂
  · intro c g _ ih
    have : (fun p : MState d × Out =>
        (let z : ℂ := ∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2; if isRe then z.re else z.im) * (c • g) p) =
        c • (fun p => (let z : ℂ := ∏ t : Fin r₁, p.1.m (a₁ t).1 (a₁ t).2; if isRe then z.re else z.im) * g p) := by
      funext _; simp; ring
    rw [this]; exact Submodule.smul_mem _ c ih

lemma polySubspace_mono {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [DecidableEq Out]
    {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) : polySubspace d Out K₁ ≤ polySubspace d Out K₂ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨o₀, ⟨⟨r, hr⟩, a⟩, b⟩, rfl⟩
  exact Submodule.subset_span ⟨(o₀, ⟨⟨r, by omega⟩, a⟩, b), rfl⟩

/-- Every `AdaptiveBatchProtocol` with copy bound `≤ K_max` has its output probability map
    `(ρ, o) ↦ protocolLaw P ρ o` inside `polySubspace d Out K_max`. -/
lemma protocolLaw_mem_polySubspace {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d Out B) (K_max : ℕ),
      (∀ tr : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies tr ≤ K_max) →
      (fun p : MState d × Out => (AdaptiveBatchProtocol.protocolLaw P p.1 p.2 : ℝ)) ∈
        polySubspace d Out K_max
  | .halt o₀, K_max, _ => by
      have heq : (fun p : MState d × Out => (AdaptiveBatchProtocol.protocolLaw (.halt o₀ : AdaptiveBatchProtocol d Out B) p.1 p.2 : ℝ)) =
          polyBasisFun (K_max := K_max) (o₀, ⟨⟨0, Nat.zero_lt_succ K_max⟩, Fin.elim0⟩, true) := by
        funext ⟨ρ, o⟩
        change (probMap (fun _ : PUnit => o₀) (ProbDistribution.constant PUnit.unit) o : ℝ) = _
        rw [probMap_apply]
        unfold polyBasisFun
        simp only [↓reduceIte]
        by_cases ho : o = o₀
        · subst ho; simp [ProbDistribution.constant]
        · have hne : o₀ ≠ o := Ne.symm ho
          simp [ho, hne]
      rw [heq]; exact Submodule.subset_span ⟨_, rfl⟩
  | .step k hk m hm Λ next, K_max, hK => by
      have hk_le : k ≤ K_max := by
        have hne : Nonempty (AdaptiveBatchProtocol.Transcript (next ⟨0, hm⟩)) := by
          clear hK
          induction next ⟨0, hm⟩ with
          | halt _ => exact ⟨PUnit.unit⟩
          | step _ _ m' hm' _ next' ih' => exact ⟨⟨⟨0, hm'⟩, Classical.choice (ih' ⟨0, hm'⟩)⟩⟩
        have h := hK ⟨⟨0, hm⟩, Classical.choice hne⟩
        change k + _ ≤ K_max at h; omega
      have hsplit : (fun p : MState d × Out =>
            (AdaptiveBatchProtocol.protocolLaw (.step k hk m hm Λ next) p.1 p.2 : ℝ)) =
          ∑ y : Fin m, fun p : MState d × Out =>
            (Λ.measure (p.1 ⊗ᴹ^ k) y : ℝ) * (AdaptiveBatchProtocol.protocolLaw (next y) p.1 p.2 : ℝ) := by
        funext ⟨ρ, o⟩
        rw [Finset.sum_apply]
        change (probMap AdaptiveBatchProtocol.transcriptOut
          (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) (AdaptiveBatchProtocol.iidSupply ρ)) o : ℝ) = _
        rw [probMap_apply, Finset.sum_filter, AdaptiveBatchProtocol.sum_transcript_step]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hterm : ∀ t : AdaptiveBatchProtocol.Transcript (next y),
            (if AdaptiveBatchProtocol.transcriptOut (P := .step k hk m hm Λ next) ⟨y, t⟩ = o then
              (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) (AdaptiveBatchProtocol.iidSupply ρ) ⟨y, t⟩ : ℝ)
             else 0) =
            (Λ.measure (ρ ⊗ᴹ^ k) y : ℝ) *
              (if AdaptiveBatchProtocol.transcriptOut t = o then
                (AdaptiveBatchProtocol.transcriptLaw (next y) (AdaptiveBatchProtocol.iidSupply ρ) t : ℝ) else 0) := fun t => by
          by_cases h : AdaptiveBatchProtocol.transcriptOut t = o
          · simp [AdaptiveBatchProtocol.transcriptOut, h]; rfl
          · simp [AdaptiveBatchProtocol.transcriptOut, h]
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_filter]
        rfl
      rw [hsplit]
      refine Submodule.sum_mem _ fun y _ => ?_
      have ih := protocolLaw_mem_polySubspace (next y) (K_max - k) fun t => by
        have h := hK ⟨y, t⟩; change k + _ ≤ K_max at h; omega
      have hmeas_exp : ∀ (ρ : MState d),
          (Λ.measure (ρ ⊗ᴹ^ k) y : ℝ) =
          ∑ a : Fin k → d, ∑ b : Fin k → d,
            (((Λ.mats y).mat a b).re * (∏ t : Fin k, ρ.m (b t) (a t)).re -
             ((Λ.mats y).mat a b).im * (∏ t : Fin k, ρ.m (b t) (a t)).im) := fun ρ => by
        change Complex.re ((Λ.mats y).mat * (ρ ⊗ᴹ^ k).m).trace = _
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
        rfl
      have hfun_eq : (fun p : MState d × Out => (Λ.measure (p.1 ⊗ᴹ^ k) y : ℝ) *
            (AdaptiveBatchProtocol.protocolLaw (next y) p.1 p.2 : ℝ)) =
          ∑ a : Fin k → d, ∑ b : Fin k → d,
            (((Λ.mats y).mat a b).re • (fun p : MState d × Out =>
                (∏ t : Fin k, p.1.m (b t) (a t)).re * (AdaptiveBatchProtocol.protocolLaw (next y) p.1 p.2 : ℝ)) +
             (-((Λ.mats y).mat a b).im) • (fun p : MState d × Out =>
                (∏ t : Fin k, p.1.m (b t) (a t)).im * (AdaptiveBatchProtocol.protocolLaw (next y) p.1 p.2 : ℝ))) := by
        funext ⟨ρ, o⟩
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmeas_exp,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hfun_eq]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
      refine polySubspace_mono (by omega : k + (K_max - k) ≤ K_max) ?_
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (polySubspace_mul_monomial (fun t => (b t, a t)) true ih)
      · exact Submodule.smul_mem _ _ (polySubspace_mul_monomial (fun t => (b t, a t)) false ih)

/-- Any finite-dimensional real subspace `W ⊆ (X → ℝ)` admits a finite set of evaluation points
    `x : Fin N → X` such that `f ↦ (f (x j))_j` is injective on `W` (by induction on `finrank`). -/
lemma exists_injective_eval_points {X : Type*} (W : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ W] :
    ∃ (N : ℕ) (pts : Fin N → X),
      Function.Injective (fun f : W => (fun j : Fin N => f.1 (pts j))) := by
  suffices h : ∀ (m : ℕ) (W : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ W],
      Module.finrank ℝ W ≤ m →
      ∃ (N : ℕ) (pts : Fin N → X),
        Function.Injective (fun f : W => (fun j : Fin N => f.1 (pts j))) from
    h (Module.finrank ℝ W) W le_rfl
  intro m
  induction m with
  | zero =>
      intro W _ hm
      refine ⟨0, Fin.elim0, fun f g _ => ?_⟩
      have hsub : Subsingleton W := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hm)
      exact Subsingleton.elim f g
  | succ m ih =>
      intro W _ hm
      by_cases h0 : W = ⊥
      · refine ⟨0, Fin.elim0, fun f g _ => ?_⟩
        apply Subtype.ext
        have hf0 : f.1 = 0 := (Submodule.mem_bot ℝ).mp (by rw [← h0]; exact f.2)
        have hg0 : g.1 = 0 := (Submodule.mem_bot ℝ).mp (by rw [← h0]; exact g.2)
        rw [hf0, hg0]
      · obtain ⟨f₀, hf₀W, hf₀_ne⟩ : ∃ f₀ ∈ W, f₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 ((Submodule.eq_bot_iff W).mpr hall)
        obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, f₀ x₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hf₀_ne (funext hall)
        let ev₀ : W →ₗ[ℝ] ℝ := { toFun := fun f => f.1 x₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        let K : Submodule ℝ (X → ℝ) := (LinearMap.ker ev₀).map W.subtype
        have hK_le : K ≤ W := Submodule.map_subtype_le W _
        have hK_lt : K < W := lt_of_le_of_ne hK_le fun heq => by
          have hmem : f₀ ∈ K := heq.symm ▸ hf₀W
          rcases hmem with ⟨g, hg_ker, hg_eq⟩
          have : f₀ x₀ = 0 := by rw [← hg_eq]; exact hg_ker
          exact hx₀ this
        have hdim_lt : Module.finrank ℝ K < Module.finrank ℝ W := Submodule.finrank_lt_finrank_of_lt hK_lt
        obtain ⟨N, pts, hinj⟩ := ih K (by omega)
        refine ⟨N + 1, Fin.cons x₀ pts, fun f g hfg => ?_⟩
        have hsub0 : (f - g).1 x₀ = 0 := by
          have := congrFun hfg 0; simp only [Fin.cons_zero] at this
          change f.1 x₀ - g.1 x₀ = 0; linarith
        have hmemK : (f - g).1 ∈ K := ⟨f - g, hsub0, rfl⟩
        have hsub_pts : (fun j : Fin N => (⟨(f - g).1, hmemK⟩ : K).1 (pts j)) =
            (fun j : Fin N => (0 : K).1 (pts j)) := by
          funext j
          have := congrFun hfg j.succ; simp only [Fin.cons_succ] at this
          change f.1 (pts j) - g.1 (pts j) = 0; linarith
        have hzero : (⟨(f - g).1, hmemK⟩ : K) = 0 := hinj hsub_pts
        have hdiff : f - g = 0 := Subtype.ext (congrArg (fun x : K => x.1) hzero)
        exact sub_eq_zero.mp hdiff

/-- **Finite-Seed Discretization Theorem (`discretize_seeded_protocol`):**
    Any continuous-seed family `P_one : (Fin S_r → ℝ) → AdaptiveBatchProtocol d Out B` with finite
    output type `Out` and uniform copy bound `≤ K_max` can be replaced — INDEPENDENTLY of `ρ` —
    by a SINGLE finite-mixture 0-copy-coin-flip protocol `protoBind (protoCoinFlip ν) (fun r => P_one (u_pts r))`
    within arbitrary total variation tolerance `η > 0` uniformly over ALL `ρ : MState d`! -/
theorem discretize_seeded_protocol {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B S_r K_max : ℕ}
    (P_one : (Fin S_r → ℝ) → AdaptiveBatchProtocol d Out B)
    (hmeas : ∀ (ρ : MState d) (o : Out),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P_one u) ρ o : ℝ)))
    (hcopy : ∀ (u : Fin S_r → ℝ) (tr : AdaptiveBatchProtocol.Transcript (P_one u)),
      AdaptiveBatchProtocol.transcriptCopies tr ≤ K_max)
    {η : ℝ} (hη : 0 < η) :
    ∃ (N_c : ℕ) (_ : NeZero N_c) (u_pts : Fin N_c → Fin S_r → ℝ) (ν : ProbDistribution (Fin N_c)),
      (∀ tr : AdaptiveBatchProtocol.Transcript (protoBind (protoCoinFlip (d := d) (B := B) ν) (fun r => P_one (u_pts r))),
        AdaptiveBatchProtocol.transcriptCopies tr ≤ K_max) ∧
      ∀ ρ : MState d,
        tvDist (AdaptiveBatchProtocol.protocolLaw
            (protoBind (protoCoinFlip (d := d) (B := B) ν) (fun r => P_one (u_pts r))) ρ)
          (avgOutputLaw P_one hmeas ρ) ≤ η := by
  let W := polySubspace d Out K_max
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  obtain ⟨N, pts, hinj⟩ := exists_injective_eval_points W
  let ev : W →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun f j => f.1 (pts j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev_inj : Function.Injective ev := hinj
  -- Linear left inverse `L : (Fin N → ℝ) →ₗ[ℝ] W` of `ev`
  obtain ⟨L, hL⟩ := ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hev_inj)
  have hreconst : ∀ (f : MState d × Out → ℝ) (hf : f ∈ W) (p : MState d × Out),
      f p = ∑ j : Fin N, (L (Pi.single j 1)).1 p * f (pts j) := by
    intro f hf p
    have h1 : L (ev ⟨f, hf⟩) = ⟨f, hf⟩ := congrFun (congrArg DFunLike.coe hL) ⟨f, hf⟩
    have h2 : ev ⟨f, hf⟩ = ∑ j : Fin N, f (pts j) • Pi.single j (1 : ℝ) := by
      funext j; rw [Finset.sum_apply]; simp [ev, Pi.single_apply]
    have h3 : (L (ev ⟨f, hf⟩)).1 p = ∑ j : Fin N, f (pts j) * (L (Pi.single j 1)).1 p := by
      rw [h2, map_sum]
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, map_smul, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul]
    have h4 : f p = (L (ev ⟨f, hf⟩)).1 p := congrArg (fun g : W => g.1 p) h1.symm
    rw [h4, h3]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- Uniform bound `C_L ≥ 0` on `|(L (Pi.single j 1)).1 p|`
  have hC_j : ∀ j : Fin N, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : MState d × Out, |(L (Pi.single j 1)).1 p| ≤ C :=
    fun j => polySubspace_bounded (L (Pi.single j 1)).2
  let C_vec : Fin N → ℝ := fun j => Classical.choose (hC_j j)
  have hC_spec : ∀ j : Fin N, 0 ≤ C_vec j ∧ ∀ p : MState d × Out, |(L (Pi.single j 1)).1 p| ≤ C_vec j :=
    fun j => Classical.choose_spec (hC_j j)
  let C_L : ℝ := ∑ j : Fin N, C_vec j
  have hCL_nn : 0 ≤ C_L := Finset.sum_nonneg fun j _ => (hC_spec j).1
  -- Define `Φ : (Fin S_r → ℝ) → (Fin N → ℝ)` and its `avgBox` average `p_avg`
  let Φ : (Fin S_r → ℝ) → (Fin N → ℝ) :=
    fun u j => (AdaptiveBatchProtocol.protocolLaw (P_one u) (pts j).1 (pts j).2 : ℝ)
  let p_avg : Fin N → ℝ := fun j => avgBox S_r (fun u => Φ u j)
  have hΦ_boxInt : ∀ j : Fin N, BoxInt S_r (fun u => Φ u j) := fun j =>
    boxInt_of_measurable_bounded (hmeas (pts j).1 (pts j).2) zero_le_one fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _ _)]
      exact prob_le_one _ _
  -- Show `avgOutputLaw P_one hmeas` also lies in `W` via `hreconst` + linearity of `avgBox`!
  have havg_reconst : ∀ (ρ : MState d) (o : Out),
      (avgOutputLaw P_one hmeas ρ o : ℝ) = ∑ j : Fin N, (L (Pi.single j 1)).1 (ρ, o) * p_avg j := by
    intro ρ o
    change avgBox S_r (fun u => (AdaptiveBatchProtocol.protocolLaw (P_one u) ρ o : ℝ)) = _
    have hpt : (fun u => (AdaptiveBatchProtocol.protocolLaw (P_one u) ρ o : ℝ)) =
        fun u => ∑ j : Fin N, (L (Pi.single j 1)).1 (ρ, o) * Φ u j :=
      funext fun u => hreconst (fun p => (AdaptiveBatchProtocol.protocolLaw (P_one u) p.1 p.2 : ℝ))
        (protocolLaw_mem_polySubspace (P_one u) K_max (hcopy u)) (ρ, o)
    rw [hpt, avgBox_finset_sum Finset.univ (fun j u => (L (Pi.single j 1)).1 (ρ, o) * Φ u j)
      (fun j _ => boxInt_const_mul _ (hΦ_boxInt j))]
    refine Finset.sum_congr rfl fun j _ => avgBox_const_mul S_r _ _
  -- Prove `p_avg ∈ closure (convexHull ℝ (Set.range Φ))` via compact closest-point separation in `Fin N → ℝ`!
  let K_set : Set (Fin N → ℝ) := closure (convexHull ℝ (Set.range Φ))
  have hK_sub : K_set ⊆ Metric.closedBall (0 : Fin N → ℝ) 1 := by
    refine closure_minimal (convexHull_min ?_ (convex_closedBall (0 : Fin N → ℝ) 1)) Metric.isClosed_closedBall
    rintro _ ⟨u, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _ _)]
    exact prob_le_one _ _
  have hK_compact : IsCompact K_set := (isCompact_closedBall (0 : Fin N → ℝ) 1).of_isClosed_subset isClosed_closure hK_sub
  have hK_ne : K_set.Nonempty := ⟨Φ 0, subset_closure (subset_convexHull ℝ _ ⟨0, rfl⟩)⟩
  have hK_conv : Convex ℝ K_set := (convex_convexHull ℝ (Set.range Φ)).closure
  have hp_mem : p_avg ∈ K_set := by
    by_contra hp_not
    let distSq : (Fin N → ℝ) → ℝ := fun y => ∑ j : Fin N, (p_avg j - y j) ^ 2
    have hcont : Continuous distSq :=
      continuous_finsetSum _ fun j _ => (continuous_const.sub (continuous_apply j)).pow 2
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
    have hdist_pos : 0 < distSq y₀ := by
      have hne : p_avg ≠ y₀ := fun h => hp_not (h ▸ hy₀_mem)
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, p_avg j₀ ≠ y₀ j₀ := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      have hterm_pos : 0 < (p_avg j₀ - y₀ j₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀)
      have hle : (p_avg j₀ - y₀ j₀) ^ 2 ≤ distSq y₀ :=
        Finset.single_le_sum (fun j _ => sq_nonneg (p_avg j - y₀ j)) (Finset.mem_univ j₀)
      linarith
    have hsep : ∀ y ∈ K_set, ∑ j : Fin N, (p_avg j - y₀ j) * (y j - y₀ j) ≤ 0 := by
      intro y hy
      by_contra hpos; push Not at hpos
      set a := ∑ j : Fin N, (p_avg j - y₀ j) * (y j - y₀ j)
      set b := ∑ j : Fin N, (y j - y₀ j) ^ 2
      have hb_nn : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
      let t : ℝ := min 1 (a / (b + 1))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hpos (by linarith))
      have ht1 : t ≤ 1 := min_le_left _ _
      have hyt : (1 - t) • y₀ + t • y ∈ K_set := hK_conv hy₀_mem hy (by linarith) ht0.le (by ring)
      have hmin : distSq y₀ ≤ distSq ((1 - t) • y₀ + t • y) := hy₀_min hyt
      have hexp : distSq ((1 - t) • y₀ + t • y) = distSq y₀ - 2 * t * a + t ^ 2 * b := by
        dsimp only [distSq, a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hterm : ∀ j : Fin N, (p_avg j - ((1 - t) * y₀ j + t * y j)) ^ 2 =
            (p_avg j - y₀ j) ^ 2 - 2 * t * ((p_avg j - y₀ j) * (y j - y₀ j)) + t ^ 2 * (y j - y₀ j) ^ 2 :=
          fun j => by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp] at hmin
      have htb : t * b ≤ a := by
        have ht_le : t ≤ a / (b + 1) := min_le_right _ _
        calc t * b ≤ (a / (b + 1)) * b := mul_le_mul_of_nonneg_right ht_le hb_nn
          _ ≤ (a / (b + 1)) * (b + 1) := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hpos.le (by linarith))
          _ = a := div_mul_cancel₀ _ (by linarith)
      nlinarith
    -- Every `u : Fin S_r → ℝ` satisfies `∑ j, c_j * Φ u j ≤ ∑ j, c_j * y₀ j`
    let c : Fin N → ℝ := fun j => p_avg j - y₀ j
    have hpt_le : ∀ u : Fin S_r → ℝ, ∑ j : Fin N, c j * Φ u j ≤ ∑ j : Fin N, c j * y₀ j := fun u => by
      have h := hsep (Φ u) (subset_closure (subset_convexHull ℝ _ ⟨u, rfl⟩))
      have hdiff : ∑ j : Fin N, c j * (Φ u j - y₀ j) =
          (∑ j : Fin N, c j * Φ u j) - (∑ j : Fin N, c j * y₀ j) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have havg_eq : avgBox S_r (fun u => ∑ j : Fin N, c j * Φ u j) = ∑ j : Fin N, c j * p_avg j := by
      rw [avgBox_finset_sum Finset.univ (fun j u => c j * Φ u j) (fun j _ => boxInt_const_mul _ (hΦ_boxInt j))]
      refine Finset.sum_congr rfl fun j _ => avgBox_const_mul S_r _ _
    have havg_le : ∑ j : Fin N, c j * p_avg j ≤ ∑ j : Fin N, c j * y₀ j := by
      rw [← havg_eq, ← avgBox_const S_r (∑ j : Fin N, c j * y₀ j)]
      exact avgBox_mono_Ioc
        (boxInt_finset_sum Finset.univ (fun j u => c j * Φ u j) (fun j _ => boxInt_const_mul _ (hΦ_boxInt j)))
        (boxInt_const S_r _) (fun u _ => hpt_le u)
    have hgap : (∑ j : Fin N, c j * p_avg j) - (∑ j : Fin N, c j * y₀ j) = distSq y₀ := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by dsimp only [c]; ring
    linarith
  -- Extract a finite convex combination `q ∈ convexHull ℝ (Set.range Φ)` within `δ_ev` of `p_avg`!
  let δ_ev : ℝ := η / ((Fintype.card Out : ℝ) * C_L + 1)
  have hδ_ev : 0 < δ_ev := div_pos hη (by positivity)
  obtain ⟨q, hq_hull, hq_dist⟩ := Metric.mem_closure_iff.mp hp_mem δ_ev hδ_ev
  -- Express `q` as a finite convex combination of `Φ (u_r)`!
  rw [convexHull_eq] at hq_hull
  rcases hq_hull with ⟨ι, t_fin, w, z, hw_nn, hw_sum, hz_mem, hq_eq⟩
  have ht_ne : t_fin.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hw_sum; norm_num at hw_sum
  have hcard_pos : 0 < t_fin.card := Finset.card_pos.mpr ht_ne
  let N_c : ℕ := t_fin.card
  have : NeZero N_c := ⟨hcard_pos.ne'⟩
  let e_t : Fin N_c ≃ t_fin := (Fintype.equivFinOfCardEq (Fintype.card_coe t_fin)).symm
  let u_pts : Fin N_c → Fin S_r → ℝ := fun r => Classical.choose (hz_mem (e_t r).1 (e_t r).2)
  have hu_spec : ∀ r : Fin N_c, Φ (u_pts r) = z (e_t r).1 := fun r =>
    Classical.choose_spec (hz_mem (e_t r).1 (e_t r).2)
  let ν : ProbDistribution (Fin N_c) :=
    ProbDistribution.mk' (fun r => w (e_t r).1)
      (fun r => hw_nn (e_t r).1 (e_t r).2)
      (by
        rw [Equiv.sum_comp e_t (fun x : t_fin => w x.1)]
        exact (Finset.sum_coe_sort t_fin w).trans hw_sum)
  have hq_sum : ∀ j : Fin N, q j = ∑ r : Fin N_c, (ν r : ℝ) * Φ (u_pts r) j := fun j => by
    rw [← hq_eq, Finset.centerMass_eq_of_sum_1 t_fin z hw_sum]
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_coe_sort t_fin (fun x => w x * z x j)]
    rw [← Equiv.sum_comp e_t (fun x : t_fin => w x.1 * z x.1 j)]
    refine Finset.sum_congr rfl fun r _ => by rw [hu_spec r]; rfl
  refine ⟨N_c, inferInstance, u_pts, ν, ?_, ?_⟩
  · -- Copy bound: `protoCoinFlip ν` uses 0 copies, so total copies `≤ K_max`!
    intro tr
    have hle := transcriptCopies_protoBind_real_le
      (protoCoinFlip (d := d) (B := B) ν) (fun r => P_one (u_pts r))
      (C₁ := 0) (C₂ := (K_max : ℝ))
      (fun t₁ => by rw [transcriptCopies_protoCoinFlip]; norm_num)
      (fun r t₂ => by exact_mod_cast hcopy (u_pts r) t₂) tr
    rw [zero_add] at hle; exact_mod_cast hle
  · -- Uniform TV bound `≤ η` for ALL `ρ : MState d`!
    intro ρ
    have hlaw_eq : ∀ o : Out,
        (AdaptiveBatchProtocol.protocolLaw
          (protoBind (protoCoinFlip (d := d) (B := B) ν) (fun r => P_one (u_pts r))) ρ o : ℝ) =
        ∑ r : Fin N_c, (ν r : ℝ) * (AdaptiveBatchProtocol.protocolLaw (P_one (u_pts r)) ρ o : ℝ) := fun o => by
      change (AdaptiveBatchProtocol.outputLaw (protoBind (protoCoinFlip ν) (fun r => P_one (u_pts r)))
          (AdaptiveBatchProtocol.iidSupply ρ) o : ℝ) = _
      rw [outputLaw_protoBind, outputLaw_protoCoinFlip, probMap_apply]
      have hf : Finset.univ.filter (fun p : Fin N_c × Out => p.2 = o) = Finset.univ.image (fun r : Fin N_c => (r, o)) := by
        ext ⟨r, o'⟩; simp [eq_comm]
      rw [hf, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
      refine Finset.sum_congr rfl fun r _ => by rw [probBind_apply]; rfl
    have hdiff_o : ∀ o : Out,
        |(AdaptiveBatchProtocol.protocolLaw
            (protoBind (protoCoinFlip (d := d) (B := B) ν) (fun r => P_one (u_pts r))) ρ o : ℝ) -
          (avgOutputLaw P_one hmeas ρ o : ℝ)| ≤ C_L * δ_ev := fun o => by
      rw [hlaw_eq o, havg_reconst ρ o]
      have hre : ∑ r : Fin N_c, (ν r : ℝ) * (AdaptiveBatchProtocol.protocolLaw (P_one (u_pts r)) ρ o : ℝ) =
          ∑ j : Fin N, (L (Pi.single j 1)).1 (ρ, o) * q j := by
        have hinner : ∀ r : Fin N_c,
            (AdaptiveBatchProtocol.protocolLaw (P_one (u_pts r)) ρ o : ℝ) =
            ∑ j : Fin N, (L (Pi.single j 1)).1 (ρ, o) * Φ (u_pts r) j := fun r =>
          hreconst (fun p => (AdaptiveBatchProtocol.protocolLaw (P_one (u_pts r)) p.1 p.2 : ℝ))
            (protocolLaw_mem_polySubspace (P_one (u_pts r)) K_max (hcopy (u_pts r))) (ρ, o)
        simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hq_sum j, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hre, ← Finset.sum_sub_distrib]
      calc |∑ j : Fin N, ((L (Pi.single j 1)).1 (ρ, o) * q j - (L (Pi.single j 1)).1 (ρ, o) * p_avg j)|
          ≤ ∑ j : Fin N, |(L (Pi.single j 1)).1 (ρ, o) * (q j - p_avg j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [← mul_sub]))
        _ ≤ ∑ j : Fin N, C_vec j * δ_ev := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have hq_j : |q j - p_avg j| ≤ δ_ev := by
              have h1 : ‖q j - p_avg j‖ ≤ ‖q - p_avg‖ := norm_le_pi_norm (q - p_avg) j
              have h2 : ‖q - p_avg‖ < δ_ev := by simpa [dist_eq_norm, norm_sub_rev] using hq_dist
              rw [Real.norm_eq_abs] at h1; exact h1.trans h2.le
            exact mul_le_mul ((hC_spec j).2 (ρ, o)) hq_j (abs_nonneg _) (hC_spec j).1
        _ = C_L * δ_ev := by rw [← Finset.sum_mul]
    unfold tvDist
    calc (1 / 2 : ℝ) * ∑ o : Out, |_|
        ≤ (1 / 2 : ℝ) * ∑ _o : Out, (C_L * δ_ev) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => hdiff_o o) (by norm_num)
      _ = (1 / 2 : ℝ) * ((Fintype.card Out : ℝ) * C_L * δ_ev) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (1 / 2 : ℝ) * η := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          dsimp only [δ_ev]
          have hden : 0 < (Fintype.card Out : ℝ) * C_L + 1 := by positivity
          rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith
      _ ≤ η := by linarith

/-- Universal constant for `thm_general_tomo_oracle_witness` (covers retained, fresh, and live qubits). -/
def generalTomoOracleConst : ℝ :=
  max (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5)
    (max ((4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash)
      ((2 : ℝ) ^ (44 : ℕ) * paperLog hashedCStar))

lemma generalTomoOracleConst_pos : 0 < generalTomoOracleConst := by
  unfold generalTomoOracleConst
  exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- **Exact Unseeded Witness for `GeneralTomoOracle` (`WUP.ADAPTGradients.Extensions`):**
    Provides BOTH `estimateRetained` (unseeded `∃ B prot, ... ∀ ρ` via `discretize_seeded_protocol`!)
    and `estimateFresh` (`∃ B liveQubits prot, ... ∀ ρ` via `thm_main_general_ideal` Branch 3),
    covering all `n ≥ 0`, `M ≥ 2`, `a ≤ S`, `0 < ε < 1`, `0 < δ < 1/2` with ZERO external specs! -/
private lemma eps_half_bounds {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ε' : ℝ := min ε (1 / 2)
    0 < ε' ∧ ε' ≤ 1 ∧ ε' ≤ ε ∧ ε / 2 ≤ ε' ∧
    2 ≤ (M : ℝ) / ε' ∧
    1 / ε' ≤ 2 / ε ∧
    1 / ε' ^ 2 ≤ 4 / ε ^ 2 ∧
    paperLog ((M : ℝ) / ε') ≤ 2 * paperLog ((M : ℝ) / ε) := by
  intro ε'
  have h0 : 0 < ε' := lt_min hε0 (by norm_num)
  have h1 : ε' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hle : ε' ≤ ε := min_le_left _ _
  have hhalf : ε / 2 ≤ ε' := le_min (by linarith) (by linarith)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2 : 2 ≤ (M : ℝ) / ε' := by
    rw [le_div_iff₀ h0]; linarith [min_le_right ε (1 / 2)]
  have hinv1 : 1 / ε' ≤ 2 / ε := by
    rw [div_le_div_iff₀ h0 hε0]; linarith
  have hinv2 : 1 / ε' ^ 2 ≤ 4 / ε ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ε') hinv1 2
    have hL : (1 / ε') ^ 2 = 1 / ε' ^ 2 := by ring
    have hR : (2 / ε) ^ 2 = 4 / ε ^ 2 := by ring
    linarith
  have hPL : paperLog ((M : ℝ) / ε') ≤ 2 * paperLog ((M : ℝ) / ε) := by
    have hPL1 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
    have hMeps : (M : ℝ) / ε' ≤ 2 * ((M : ℝ) / ε) := by
      rw [show 2 * ((M : ℝ) / ε) = (M : ℝ) * (2 / ε) by ring, div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
    have hlog : Real.logb 2 ((M : ℝ) / ε') ≤ Real.logb 2 ((M : ℝ) / ε) + 1 := by
      calc Real.logb 2 ((M : ℝ) / ε')
          ≤ Real.logb 2 (2 * ((M : ℝ) / ε)) := Real.logb_le_logb_of_le one_lt_two (by positivity) hMeps
        _ = Real.logb 2 2 + Real.logb 2 ((M : ℝ) / ε) := Real.logb_mul (by norm_num) (by positivity)
        _ = Real.logb 2 ((M : ℝ) / ε) + 1 := by rw [Real.logb_self_eq_one one_lt_two]; ring
    unfold paperLog at hPL1 ⊢
    exact max_le (by linarith) (by linarith [le_max_right (1 : ℝ) (Real.logb 2 ((M : ℝ) / ε))])
  exact ⟨h0, h1, hle, hhalf, h2, hinv1, hinv2, hPL⟩

private lemma oracle_witness_zero_case (M : ℕ) (O : Fin M → HermitianMat (QubitVec 0) ℂ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    ∃ prot : AdaptiveBatchProtocol (QubitVec 0) (Fin M → ℝ) 0,
      (∀ τ : prot.Transcript, AdaptiveBatchProtocol.transcriptCopies τ = 0) ∧
      ∀ ρ : MState (QubitVec 0),
        1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε) := by
  let out₀ : Fin M → ℝ := fun i => ((O i).mat Fin.elim0 Fin.elim0).re
  refine ⟨.halt out₀, fun ⟨⟩ => rfl, fun ρ => ?_⟩
  have hρ1 : ρ.m Fin.elim0 Fin.elim0 = 1 := by
    have htr : ρ.m.trace = 1 := by
      have hre := ρ.tr
      have him : ρ.m.trace.im = 0 := by
        have hH := congrArg Matrix.trace ρ.M.H
        rw [Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_eq_iff_im] at hH
        exact hH
      exact Complex.ext hre him
    have htr_eq : ρ.m.trace = ρ.m Fin.elim0 Fin.elim0 := by
      rw [Matrix.trace, Finset.sum_eq_single Fin.elim0]
      · rfl
      · intro x _ hx; exact absurd (funext fun i => i.elim0) hx
      · intro h; exact absurd (Finset.mem_univ Fin.elim0) h
    rw [← htr_eq]; exact htr
  have hexp : ∀ i : Fin M, ρ.exp_val (O i) = out₀ i := fun i => by
    change (ρ.m * (O i).mat).trace.re = ((O i).mat Fin.elim0 Fin.elim0).re
    have hmul : (ρ.m * (O i).mat).trace = ρ.m Fin.elim0 Fin.elim0 * (O i).mat Fin.elim0 Fin.elim0 := by
      rw [Matrix.trace, Finset.sum_eq_single Fin.elim0]
      · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single Fin.elim0]
        · intro x _ hx; exact absurd (funext fun i => i.elim0) hx
        · intro h; exact absurd (Finset.mem_univ Fin.elim0) h
      · intro x _ hx; exact absurd (funext fun i => i.elim0) hx
      · intro h; exact absurd (Finset.mem_univ Fin.elim0) h
    rw [hmul, hρ1, one_mul]
  have hok : probEvent (AdaptiveBatchProtocol.transcriptLaw (.halt out₀ : AdaptiveBatchProtocol (QubitVec 0) (Fin M → ℝ) 0)
      (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε) = 1 := by
    rw [probEvent_eq_expect]; unfold probExpect
    have hall : ∀ i : Fin M, |out₀ i - ρ.exp_val (O i)| ≤ ε := fun i => by rw [hexp i, sub_self, abs_zero]; exact hε0.le
    change ∑ t : PUnit, (ProbDistribution.constant PUnit.unit t : ℝ) *
      (if ∀ i : Fin M, |out₀ i - ρ.exp_val (O i)| ≤ ε then (1 : ℝ) else 0) = 1
    rw [Fintype.sum_unique, probConst_unit_apply]
    simp [hall]
  rw [hok]; linarith

private lemma oracle_witness_comp {α : Type} [Fintype α] (μ : ProbDistribution α) {M : ℕ}
    (v : α → Fin M → ℝ) (b : Fin M → ℝ) {ε δ : ℝ}
    (hfail : probEvent μ (fun x => ∃ i : Fin M, ε < |v x i - b i|) ≤ δ) :
    1 - δ ≤ probEvent μ (fun x => ∀ i : Fin M, |v x i - b i| ≤ ε) := by
  have hsum : probEvent μ (fun x => ∀ i : Fin M, |v x i - b i| ≤ ε) +
      probEvent μ (fun x => ∃ i : Fin M, ε < |v x i - b i|) = 1 := by
    rw [probEvent_eq_expect, probEvent_eq_expect, ← probExpect_add]
    have h1 : ∀ x : α, (if ∀ i : Fin M, |v x i - b i| ≤ ε then (1 : ℝ) else 0) +
        (if ∃ i : Fin M, ε < |v x i - b i| then (1 : ℝ) else 0) = 1 := fun x => by
      by_cases h : ∀ i : Fin M, |v x i - b i| ≤ ε
      · have hne : ¬ ∃ i : Fin M, ε < |v x i - b i| := fun ⟨i, hi⟩ => not_lt.mpr (h i) hi
        simp [h, hne]
      · have hex : ∃ i : Fin M, ε < |v x i - b i| := by push Not at h; exact h
        simp [h, hex]
    simp_rw [h1]; exact probExpect_const μ 1
  linarith

private lemma gt_median_amp_b_runs_le {M : ℕ} {δ : ℝ}
    (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((2 * Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ)) + 1 : ℕ) : ℝ) ≤
      11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ) := by
  have hdummy : probEvent (ProbDistribution.constant (0 : Fin 1))
      (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) ≤ 1 / (5 * (M : ℝ) ^ 2) := by
    have h0 : probEvent (ProbDistribution.constant (0 : Fin 1))
        (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) = 0 := by
      unfold probEvent; refine Finset.sum_eq_zero fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨_, hi⟩; norm_num at hi
    rw [h0]; positivity
  exact (median_amp_runs_of_inv_sq (ε := 1) hM hδ0 hδ1 (ProbDistribution.constant (0 : Fin 1))
    (fun _ _ => 0) (fun _ => 0) hdummy).2

private lemma gt_transcriptCopies_medianAmpProto_real_le {n M J B : ℕ} (k_med : ℕ)
    (P_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B) {C : ℝ}
    (hC : ∀ tr : AdaptiveBatchProtocol.Transcript P_one, (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ C)
    (tr : AdaptiveBatchProtocol.Transcript (medianAmpProto k_med P_one)) :
    (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ ((2 * k_med + 1 : ℕ) : ℝ) * C :=
  transcriptCopies_protoMapOut_real_le _ _ (transcriptCopies_protoRepeatIndep_real_le (2 * k_med + 1) P_one hC) tr

private lemma gt_probEvent_map {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p : ProbDistribution α) (Q : β → Prop) [DecidablePred Q] :
    probEvent (probMap f p) Q = probEvent p (fun x => Q (f x)) := by
  rw [probEvent_eq_expect, probEvent_eq_expect, probExpect_map]

private lemma gt_probEvent_transcriptLaw_medianAmpProto_eq {n M J B : ℕ} (k_med : ℕ)
    (P_one : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B)
    (ρ : MState (QubitVec n)) (Pred : (Fin M → ℝ) → Prop) [DecidablePred Pred] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (medianAmpProto k_med P_one)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun tr => Pred (AdaptiveBatchProtocol.transcriptOut tr)) =
    probEvent (probProdPi (fun _ : Fin (2 * k_med + 1) => AdaptiveBatchProtocol.protocolLaw P_one ρ))
      (fun runs => Pred (fun i => realMedian (fun r => peelingMidAt J (runs r) i))) := by
  unfold medianAmpProto
  rw [probEvent_transcriptLaw_protoMapOut _ _ (AdaptiveBatchProtocol.iidSupply ρ) Pred]
  exact (gt_probEvent_map AdaptiveBatchProtocol.transcriptOut
    ((protoRepeatIndep (2 * k_med + 1) P_one).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
    (fun runs => Pred (fun i => realMedian (fun r => peelingMidAt J (runs r) i)))).symm.trans (by
      change probEvent ((protoRepeatIndep (2 * k_med + 1) P_one).protocolLaw ρ) _ = _
      unfold AdaptiveBatchProtocol.protocolLaw
      rw [outputLaw_protoRepeatIndep])

theorem thm_general_tomo_oracle_witness :
    -- (1) Unseeded Retained-Batch Branch
    (∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ)
      (_hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
      (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
      (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (B : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (∀ τ : prot.Transcript,
          (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
            generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) ∧
        (B : ℝ) ≤ generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)) ∧
    -- (2) Fresh Space-Optimal Branch
    (∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ)
      (_hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
      (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
      (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (B liveQubits : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (∀ τ : prot.Transcript,
          (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
            generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) ∧
        (B : ℝ) ≤ generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
        (liveQubits : ℝ) ≤ generalTomoOracleConst * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)) := by
  have hC_ret : (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) ≤ generalTomoOracleConst :=
    le_max_left _ _
  have hC_fresh : (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash ≤ generalTomoOracleConst :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_live : (2 : ℝ) ^ (44 : ℕ) * paperLog hashedCStar ≤ generalTomoOracleConst :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  constructor
  · -- (1) Unseeded Retained-Batch
    intro n M a S hM _hS O hO _U _hBE ε δ hε0 hε1 hδ0 hδ1
    have hPLM_nn : 0 ≤ paperLog (M : ℝ) := (paperLog_ge_one _).trans' zero_le_one
    have hPLMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_ge_one _).trans' zero_le_one
    by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨prot, hcp, hok⟩ := oracle_witness_zero_case M O hε0 hδ0
      exact ⟨0, prot, fun τ => by rw [hcp τ, Nat.cast_zero]; have := generalTomoOracleConst_pos; positivity,
        by rw [Nat.cast_zero]; have := generalTomoOracleConst_pos; positivity, hok⟩
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hM1 : 1 ≤ M := by omega
      let ε' : ℝ := min ε (1 / 2)
      obtain ⟨hε'0, hε'1, hε'le, _, hMeps'2, _, hinv2, _⟩ := eps_half_bounds hM1 hε0 hε1.le
      have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
      obtain ⟨B_r, S_r, P_r_one, hmeas_r, hBr_bd, hPr_c, _, hret_fail⟩ :=
        (prop_single_pass_peeling_ideal hn1 hM1 (le_max_left 1 S) hε'0 hε'1 hMeps'2 le_rfl h1_le_max O hO).2
      let C_one : ℝ := (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2
      let K_max : ℕ := ⌊C_one⌋₊
      have hcopy_nat : ∀ (u : Fin S_r → ℝ) (tr : AdaptiveBatchProtocol.Transcript (P_r_one u)),
          AdaptiveBatchProtocol.transcriptCopies tr ≤ K_max := fun u tr =>
        Nat.le_floor (hPr_c u tr)
      have hη_pos : (0 : ℝ) < 1 / (20 * (M : ℝ) ^ 2) := by positivity
      obtain ⟨N_c, _, u_pts, ν, hdisc_c, hdisc_tv⟩ :=
        discretize_seeded_protocol P_r_one hmeas_r hcopy_nat hη_pos
      let P_one_disc := protoBind (protoCoinFlip (d := QubitVec n) (B := B_r) ν) (fun r => P_r_one (u_pts r))
      let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
      let b_runs : ℕ := 2 * k_med + 1
      let P_final := medianAmpProto k_med P_one_disc
      have hb_runs_bd := gt_median_amp_b_runs_le hM1 hδ0 (by linarith)
      have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
      refine ⟨B_r, P_final, ?_, ?_, ?_⟩
      · intro tr
        have hdisc_r : ∀ t : AdaptiveBatchProtocol.Transcript P_one_disc,
            (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ C_one := fun t =>
          (by exact_mod_cast hdisc_c t : (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ (K_max : ℝ)).trans
            (Nat.floor_le (by positivity))
        have htr := gt_transcriptCopies_medianAmpProto_real_le k_med P_one_disc hdisc_r tr
        refine htr.trans ?_
        calc (b_runs : ℝ) * C_one
            ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) * C_one :=
              mul_le_mul_of_nonneg_right hb_runs_bd (by positivity)
          _ = ((11 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
              (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) * (1 / ε' ^ 2) := by
              dsimp only [C_one]; field_simp [hPLM_pos.ne', hε'0.ne']
          _ ≤ ((11 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
              (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) * (4 / ε ^ 2) :=
              mul_le_mul_of_nonneg_left hinv2 (by positivity)
          _ = (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
              ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by
              rw [inv_pow]; field_simp [hε0.ne']; ring
          _ ≤ generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by gcongr
      · refine hBr_bd.trans ?_
        calc (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2
            = ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (1 / ε' ^ 2) := by ring
          _ ≤ ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (4 / ε ^ 2) :=
              mul_le_mul_of_nonneg_left hinv2 (by positivity)
          _ = (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 := by
              rw [inv_pow]; field_simp [hε0.ne']
          _ ≤ generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 := by
              have h1 : (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤ generalTomoOracleConst :=
                (by norm_num : (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤
                  44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5).trans hC_ret
              gcongr
      · intro ρ
        refine oracle_witness_comp _ (fun τ => AdaptiveBatchProtocol.transcriptOut τ) (fun i => ρ.exp_val (O i)) ?_
        rw [gt_probEvent_transcriptLaw_medianAmpProto_eq k_med P_one_disc ρ
          (fun v => ∃ i : Fin M, ε < |v i - ρ.exp_val (O i)|)]
        have hcomp_run := (compiled_fail_le_of_tv (AdaptiveBatchProtocol.protocolLaw P_one_disc ρ)
          (avgOutputLaw P_r_one hmeas_r ρ)
          (fun traj => ∃ i : Fin M, ε' < |peelingMidAt (peelingLevels ε') traj i - ρ.exp_val (O i)|)
          (hret_fail ρ) (hdisc_tv ρ)).2
        have hmed := (median_amp_runs_of_inv_sq hM1 hδ0 (by linarith) (AdaptiveBatchProtocol.protocolLaw P_one_disc ρ)
          (peelingMidAt (peelingLevels ε')) (fun i => ρ.exp_val (O i)) hcomp_run).1
        exact (probEvent_mono _ fun runs ⟨i, hi⟩ => ⟨i, lt_of_le_of_lt hε'le hi⟩).trans hmed
  · -- (2) Fresh Space-Optimal Branch
    intro n M a S hM _hS O hO _U _hBE ε δ hε0 hε1 hδ0 hδ1
    have hPLM_nn : 0 ≤ paperLog (M : ℝ) := (paperLog_ge_one _).trans' zero_le_one
    have hPLMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_ge_one _).trans' zero_le_one
    by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨prot, hcp, hok⟩ := oracle_witness_zero_case M O hε0 hδ0
      exact ⟨0, 0, prot, fun τ => by rw [hcp τ, Nat.cast_zero]; have := generalTomoOracleConst_pos; positivity,
        by rw [Nat.cast_zero]; have := generalTomoOracleConst_pos; positivity,
        by rw [Nat.cast_zero]; have := generalTomoOracleConst_pos; positivity, hok⟩
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hM1 : 1 ≤ M := by omega
      let S' : ℕ := max 1 S
      obtain ⟨B_s, P_s, hs_b, hs_c, hs_live, hs_fail⟩ :=
        (thm_main_general_ideal hn1 hM1 (le_max_left 1 S) hε0 hε1.le hδ0 (by linarith) O hO).2.2
      let ε' : ℝ := min ε (1 / 2)
      let J := peelingLevels ε'
      let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
      let live_j : Fin J → ℕ := fun j =>
        let l := J - 1 - j.val
        let K_j := peelingK M 1 j.val l
        let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K_j +
          Nat.ceil (Real.logb 2 (hashedCStar * (2 : ℝ) * ((g_of l : ℝ) + 1))))
        n * K_j + 8 * k_bins_ub + ⌈75 * ((S' : ℝ) + 450 * paperLog ((M : ℝ) / ε'))⌉₊
      let liveQubits : ℕ := Finset.univ.sup live_j
      have h1_le : (1 : ℝ) ≤ (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
        have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hεinv2 : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hε0).mpr hε1.le)
        have hPL1 : 1 ≤ (paperLog (M : ℝ)) ^ 2 := one_le_pow₀ (paperLog_ge_one _)
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by gcongr
      have hS'_le : (S' : ℝ) ≤ (S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
        dsimp only [S']; push_cast; exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) S]) (by linarith)
      refine ⟨B_s, liveQubits, P_s, ?_, ?_, ?_, ?_⟩
      · intro tr
        refine (hs_c tr).trans ?_
        rw [hashedFeedbackRateSpec_of_feedbackInfo_C_hash]
        rw [inv_pow, div_eq_mul_inv]
        have hrew : (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash *
              (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) * (ε ^ 2)⁻¹ =
            ((4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash) *
              (ε ^ 2)⁻¹ * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by ring
        rw [hrew]; gcongr
      · refine hs_b.trans ?_
        rw [inv_pow, div_eq_mul_inv]
        have h1 : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) ≤ generalTomoOracleConst :=
          (by norm_num : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) ≤
            44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5).trans hC_ret
        have hrew : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 * (ε ^ 2)⁻¹ =
            (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (ε ^ 2)⁻¹ * (paperLog (M : ℝ)) ^ 2 := by ring
        rw [hrew]; gcongr
      · refine nat_sup_cast_le live_j (by have := generalTomoOracleConst_pos; positivity) fun j => ?_
        have hj := hs_live j
        rw [hashedFeedbackRateSpec_of_feedbackInfo_C_star] at hj
        have hceil : (⌈75 * ((S' : ℝ) + 450 * paperLog ((M : ℝ) / ε'))⌉₊ : ℝ) ≤
            75 * ((S' : ℝ) + 450 * paperLog ((M : ℝ) / ε')) + 1 :=
          (Nat.ceil_lt_add_one (by have := paperLog_ge_one ((M : ℝ) / ε'); positivity)).le
        have hcast : (live_j j : ℝ) ≤
            (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar * ((S' : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) + 1 := by
          dsimp only [live_j]; push_cast
          have hj' : ((n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ)) +
              8 * ((2 : ℝ) ^ Nat.clog 2 (n * peelingK M 1 j.val (J - 1 - j.val) +
                ⌈Real.logb 2 (hashedCStar * 2 * ((g_of (J - 1 - j.val) : ℝ) + 1))⌉₊)) +
              75 * ((S' : ℝ) + 450 * paperLog ((M : ℝ) / ε')) ≤
              (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar * ((S' : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
            simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hj
          linarith
        have hPLCs : 1 ≤ paperLog hashedCStar := paperLog_ge_one _
        have h1_le_big : (1 : ℝ) ≤ (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar *
            ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
          have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
          have hsum1 : (1 : ℝ) ≤ (S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by linarith
          calc (1 : ℝ) = 1 * 1 * 1 := by ring
            _ ≤ (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
                have h42 : (1 : ℝ) ≤ (2 : ℝ) ^ (42 : ℕ) := by norm_num
                gcongr
        calc (live_j j : ℝ)
            ≤ (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar *
                (((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) + 1 := by
              have hmid : (S' : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ≤
                  ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
                have hrew : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 = (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
                  rw [inv_pow, div_eq_mul_inv]; ring
                rw [hrew]; linarith
              have := mul_le_mul_of_nonneg_left hmid (show 0 ≤ (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar by positivity)
              linarith
          _ ≤ (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar *
                (2 * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2)) +
              (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
              have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
              have h1 : (S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ≤
                  2 * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by linarith
              have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar by positivity)
              linarith
          _ = 3 * ((2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar) * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by ring
          _ ≤ ((2 : ℝ) ^ (44 : ℕ) * paperLog hashedCStar) * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
              have h34 : 3 * ((2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar) ≤ (2 : ℝ) ^ (44 : ℕ) * paperLog hashedCStar := by
                have h244 : (2 : ℝ) ^ (44 : ℕ) = 4 * (2 : ℝ) ^ (42 : ℕ) := by norm_num
                rw [h244]; nlinarith
              gcongr
          _ ≤ generalTomoOracleConst * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by gcongr
      · intro ρ
        exact oracle_witness_comp _ (fun τ => AdaptiveBatchProtocol.transcriptOut τ) (fun i => ρ.exp_val (O i)) (hs_fail ρ)

/-- Universal polynomial time constant & exponent for `thm_general_tomo_compiled_oracle_witness`. -/
def generalTomoCompiledTimeConst (sk : SolovayKitaevSpec) : ℝ :=
  max 1 sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (245 : ℕ) * hashedCHash * (2 : ℝ) ^ (4 * (sk.polyDeg + 70) + 1)

def generalTomoCompiledPolyDeg (sk : SolovayKitaevSpec) : ℕ :=
  4 * (sk.polyDeg + 70) + 3

lemma generalTomoCompiledTimeConst_pos (sk : SolovayKitaevSpec) :
    0 < generalTomoCompiledTimeConst sk := by
  unfold generalTomoCompiledTimeConst
  have h1 : (0 : ℝ) < max 1 sk.constC := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCh := lt_of_lt_of_le zero_lt_one hashedCHash_ge1
  positivity

lemma generalTomoCompiledTimeConst_half_ge_one (sk : SolovayKitaevSpec) :
    1 ≤ generalTomoCompiledTimeConst sk / 2 := by
  unfold generalTomoCompiledTimeConst
  have h1 : (1 : ℝ) ≤ max 1 sk.constC := le_max_left _ _
  have h2 : (1 : ℝ) ≤ (33600 : ℝ) ^ sk.polyDeg := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ (245 : ℕ) := by norm_num
  have h4 : (1 : ℝ) ≤ hashedCHash := hashedCHash_ge1
  have h5 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * (sk.polyDeg + 70) + 1) := one_le_pow₀ (by norm_num)
  have hprod : (2 : ℝ) ≤ max 1 sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (245 : ℕ) * hashedCHash *
      (2 : ℝ) ^ (4 * (sk.polyDeg + 70) + 1) := by
    have ha : (1 : ℝ) ≤ max 1 sk.constC * (33600 : ℝ) ^ sk.polyDeg := by nlinarith
    have hb : (2 : ℝ) ≤ max 1 sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (245 : ℕ) := by nlinarith
    have hc : (2 : ℝ) ≤ max 1 sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (245 : ℕ) * hashedCHash := by nlinarith
    calc (2 : ℝ) ≤ max 1 sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (245 : ℕ) * hashedCHash * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by linarith)
  exact (by norm_num : (1 : ℝ) ≤ 2 / 2).trans (div_le_div_of_nonneg_right hprod (by norm_num))

private lemma oracle_witness_base_ge1 (n M S : ℕ) {ε δ : ℝ}
    (hM : 2 ≤ M) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2) :
    let Z : ℝ := (n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
    (2 : ℝ) ≤ Z ∧ paperLog ((M : ℝ) / δ) ≤ 2 * Z ∧
    ((n : ℝ) + 1) * (M : ℝ) * ((max 1 S : ℕ) : ℝ) / ε ≤ 2 * Z ^ 4 := by
  intro Z
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hZ2 : 2 ≤ Z := by
    dsimp only [Z]; have := paperLog_ge_one (1 / δ); have : 0 ≤ ε⁻¹ := by positivity
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
    linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hPL_le : paperLog ((M : ℝ) / δ) ≤ 2 * Z := by
    have hMd : (M : ℝ) / δ = (M : ℝ) * (1 / δ) := by ring
    have hlogM : Real.logb 2 (M : ℝ) ≤ (M : ℝ) := by
      have h1 : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
      have h2 := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h2
    have hlog_eq : Real.logb 2 ((M : ℝ) / δ) = Real.logb 2 (M : ℝ) + Real.logb 2 (1 / δ) := by
      rw [hMd, Real.logb_mul (by positivity) (by positivity)]
    unfold paperLog
    have hpld : Real.logb 2 (1 / δ) ≤ paperLog (1 / δ) := logb_two_le_paperLog (1 / δ)
    exact max_le (by linarith) (by
      rw [hlog_eq]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
      have : 0 ≤ ε⁻¹ := by positivity
      dsimp only [Z]; linarith)
  have hprod : ((n : ℝ) + 1) * (M : ℝ) * ((max 1 S : ℕ) : ℝ) / ε ≤ 2 * Z ^ 4 := by
    have hn1 : (n : ℝ) + 1 ≤ 2 * Z := by
      dsimp only [Z]; have := paperLog_ge_one (1 / δ); have : 0 ≤ ε⁻¹ := by positivity
      have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _; linarith
    have hMZ : (M : ℝ) ≤ Z := by
      dsimp only [Z]; have := paperLog_ge_one (1 / δ); have : 0 ≤ ε⁻¹ := by positivity
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
      linarith
    have hSZ : ((max 1 S : ℕ) : ℝ) ≤ Z := by
      push_cast; refine max_le hZ1 ?_
      dsimp only [Z]; have := paperLog_ge_one (1 / δ); have : 0 ≤ ε⁻¹ := by positivity
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; linarith
    have hεZ : ε⁻¹ ≤ Z := by
      dsimp only [Z]; have := paperLog_ge_one (1 / δ)
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
      linarith
    rw [div_eq_mul_inv]
    calc ((n : ℝ) + 1) * (M : ℝ) * ((max 1 S : ℕ) : ℝ) * ε⁻¹
        ≤ (2 * Z) * Z * Z * Z := by gcongr
      _ = 2 * Z ^ 4 := by ring
  exact ⟨hZ2, hPL_le, hprod⟩

section ZeroBlockHelper
open scoped Matrix.Norms.L2Operator
private lemma zeroBlock_eq_of_isBlockEncoding {a n : ℕ}
    {U : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ}
    {A : Matrix (QubitVec n) (QubitVec n) ℂ}
    (h : IsBlockEncoding U A 1 0) : zeroBlock U = A := by
  have h2 : ‖A - zeroBlock U‖ ≤ 0 := by
    simpa only [Complex.ofReal_one, one_smul] using h.2
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h2)).symm
end ZeroBlockHelper

private lemma thm_general_tomo_compiled_oracle_retained (sk : SolovayKitaevSpec) :
    ∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ)
      (_hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
      (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
      (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (B workOps : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (∀ τ : prot.Transcript,
          (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
            generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) ∧
        (B : ℝ) ≤ generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
        (workOps : ℝ) ≤ generalTomoCompiledTimeConst sk *
          ((n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ generalTomoCompiledPolyDeg sk ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε) := by
  have hC_ret : (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) ≤ generalTomoOracleConst :=
    le_max_left _ _
  intro n M a S hM hS O hO U hBE ε δ hε0 hε1 hδ0 hδ1
  have hPLM_nn : 0 ≤ paperLog (M : ℝ) := (paperLog_ge_one _).trans' zero_le_one
  have hPLMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_ge_one _).trans' zero_le_one
  have hPLd_nn : 0 ≤ paperLog (1 / δ) := (paperLog_ge_one _).trans' zero_le_one
  obtain ⟨hZ2, hPL_le, hprod_le⟩ := oracle_witness_base_ge1 n M S hM hε0 hε1 hδ0 hδ1
  let Z : ℝ := (n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨prot, hcp, hok⟩ := oracle_witness_zero_case M O hε0 hδ0
    exact ⟨0, 0, prot, fun τ => by rw [hcp τ, Nat.cast_zero]; have := generalTomoOracleConst_pos; positivity,
      by rw [Nat.cast_zero]; have := generalTomoOracleConst_pos; positivity,
      by rw [Nat.cast_zero]; have := generalTomoCompiledTimeConst_pos sk; positivity, hok⟩
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hM1 : 1 ≤ M := by omega
    let S' : ℕ := max 1 S
    have haS' : a ≤ S' := le_trans hS (le_max_right 1 S)
    have hU_unit : ∀ i, U i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ := fun i => (hBE i).1
    have hU_zb : ∀ i, zeroBlock (U i) = (O i).mat := fun i => zeroBlock_eq_of_isBlockEncoding (hBE i)
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let b_runs : ℕ := 2 * k_med + 1
    obtain ⟨hε'0, hε'1, hε'le, _, hMeps'2, _, hinv2, _⟩ := eps_half_bounds hM1 hε0 hε1.le
    have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
    obtain ⟨B_r, S_r, P_r_one, hmeas_r, hBr_bd, hPr_c, _, _, hret_fail⟩ :=
      (prop_single_pass_peeling hn1 hM1 haS' (le_max_left 1 S) hε'0 hε'1 hMeps'2 le_rfl h1_le_max
        O hO U hU_unit hU_zb sk).2
    obtain ⟨_, _, _, _, _, _, hr_gates, _⟩ :=
      (thm_main_general_compiled hn1 hM1 haS' (le_max_left 1 S) hε0 hε1.le hδ0 (by linarith)
        O hO U hU_unit hU_zb sk).1
    let C_one : ℝ := (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2
    let K_max : ℕ := ⌊C_one⌋₊
    obtain ⟨N_c, _, u_pts, ν, hdisc_c, hdisc_tv⟩ :=
      discretize_seeded_protocol P_r_one hmeas_r (fun u tr => Nat.le_floor (hPr_c u tr)) (by positivity : (0 : ℝ) < 1 / (20 * (M : ℝ) ^ 2))
    let P_one_disc := protoBind (protoCoinFlip (d := QubitVec n) (B := B_r) ν) (fun r => P_r_one (u_pts r))
    let P_final := medianAmpProto k_med P_one_disc
    let rawGates : ℝ := (b_runs : ℝ) * ∑ j : Fin J,
      (peelingStages M 1 (J - 1 - j.val) : ℝ) *
        ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ) ^ 3) *
        ((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
          (peelingAExp M (J - 1 - j.val)) a S' 0 sk).cliffordTGates : ℝ)
    let workOps : ℕ := ⌈rawGates⌉₊
    have hb_runs_bd := gt_median_amp_b_runs_le hM1 hδ0 (by linarith)
    have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
    refine ⟨B_r, workOps, P_final, ?_, ?_, ?_, ?_⟩
    · intro tr
      have hdisc_r : ∀ t : AdaptiveBatchProtocol.Transcript P_one_disc,
          (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ C_one := fun t =>
        (Nat.cast_le.mpr (hdisc_c t)).trans (Nat.floor_le (by positivity))
      have htr := gt_transcriptCopies_medianAmpProto_real_le k_med P_one_disc hdisc_r tr
      refine htr.trans ?_
      calc (b_runs : ℝ) * C_one
          ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) * C_one :=
            mul_le_mul_of_nonneg_right hb_runs_bd (by positivity)
        _ = ((11 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) * (1 / ε' ^ 2) := by
            dsimp only [C_one]; field_simp [hPLM_pos.ne', hε'0.ne']
        _ ≤ ((11 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) * (4 / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by
            rw [inv_pow]; field_simp [hε0.ne']; ring
        _ ≤ generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by gcongr
    · refine hBr_bd.trans ?_
      calc (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2
          = ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (1 / ε' ^ 2) := by ring
        _ ≤ ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (4 / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 := by
            rw [inv_pow]; field_simp [hε0.ne']
        _ ≤ generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 := by
            have h1 : (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤ generalTomoOracleConst :=
              (by norm_num : (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤
                44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5).trans hC_ret
            gcongr
    · -- Bound `workOps = ⌈rawGates⌉₊ ≤ generalTomoCompiledTimeConst sk * Z ^ generalTomoCompiledPolyDeg sk`
      have hraw_nn : 0 ≤ rawGates := Finset.sum_nonneg (fun _ _ => by positivity) |> mul_nonneg (Nat.cast_nonneg _)
      have hceil : (workOps : ℝ) ≤ rawGates + 1 := (Nat.ceil_lt_add_one hraw_nn).le
      have hL_le : paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S' : ℝ) / ε)) ≤ 2 * Z ^ 4 := by
        have harg : max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S' : ℝ) / ε) ≤ 2 * Z ^ 4 := by
          refine max_le (by have : 1 ≤ Z ^ 4 := one_le_pow₀ (by linarith); linarith) ?_
          have hrew : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S' : ℝ) / ε = ((n : ℝ) + 1) * (M : ℝ) * (S' : ℝ) / ε := by
            push_cast; ring
          rw [hrew]; exact hprod_le
        have hlog_le_id : ∀ x : ℝ, 1 ≤ x → paperLog x ≤ x := fun x hx => by
          unfold paperLog; refine max_le hx ?_
          have h2 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
          have hdiv : Real.log (x / 2) = Real.log x - Real.log 2 :=
            Real.log_div (by linarith) (by norm_num)
          have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have h := Real.log_two_gt_d9; linarith
          have hmul : (x - 1) * (1 / 2 : ℝ) ≤ (x - 1) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hln2 (by linarith)
          rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
          linarith
        exact (hlog_le_id _ (le_trans (by norm_num) (le_max_left _ _))).trans harg
      have hsum_Z : (M : ℝ) ^ 2 * (S' : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2 ≤ 2 * Z ^ 4 := by
        have hMZ : (M : ℝ) ≤ Z := by
          dsimp only [Z]; have := paperLog_ge_one (1 / δ); have : 0 ≤ ε⁻¹ := by positivity
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _; linarith
        have hSZ : (S' : ℝ) ≤ Z := by
          dsimp only [S', Z]; push_cast; refine max_le (by linarith) ?_
          have := paperLog_ge_one (1 / δ); have : 0 ≤ ε⁻¹ := by positivity
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; linarith
        have hnZ : (n : ℝ) ≤ Z := by
          dsimp only [Z]; have := paperLog_ge_one (1 / δ); have : 0 ≤ ε⁻¹ := by positivity
          have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _; linarith
        have hεZ : ε⁻¹ ≤ Z := by
          dsimp only [Z]; have := paperLog_ge_one (1 / δ)
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _; linarith
        have h1 : (M : ℝ) ^ 2 * (S' : ℝ) / ε ≤ Z ^ 4 := by
          rw [div_eq_mul_inv]; calc _ ≤ Z ^ 2 * Z * Z := by gcongr
            _ = Z ^ 4 := by ring
        have h2 : (M : ℝ) * (n : ℝ) / ε ^ 2 ≤ Z ^ 4 := by
          rw [div_eq_mul_inv, ← inv_pow]; calc _ ≤ Z * Z * Z ^ 2 := by gcongr
            _ = Z ^ 4 := by ring
        linarith
      have hbr_le : (b_runs : ℝ) ≤ 22 * Z := by
        have h1 : 11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) :=
          div_le_self (by have := paperLog_ge_one ((M : ℝ) / δ); positivity) (paperLog_ge_one _)
        linarith [hb_runs_bd, h1, hPL_le]
      have hsk_pos := sk.constC_pos
      have hCh_ge1 := hashedCHash_ge1
      have hZ1 : 1 ≤ Z := by linarith
      have h16800 : (16800 : ℝ) ^ sk.polyDeg ≤ (33600 : ℝ) ^ sk.polyDeg :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) sk.polyDeg
      have hLpow : (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S' : ℝ) / ε))) ^ (sk.polyDeg + 9) ≤
          (2 : ℝ) ^ (sk.polyDeg + 9) * Z ^ (4 * (sk.polyDeg + 9)) := by
        calc _ ≤ (2 * Z ^ 4) ^ (sk.polyDeg + 9) :=
              pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hL_le _
          _ = (2 : ℝ) ^ (sk.polyDeg + 9) * Z ^ (4 * (sk.polyDeg + 9)) := by rw [mul_pow, ← pow_mul]
      have hraw_bd : rawGates ≤ (generalTomoCompiledTimeConst sk / 2) * Z ^ generalTomoCompiledPolyDeg sk := by
        have h1 := mul_le_mul hbr_le hr_gates (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        refine h1.trans ?_
        have hZpow : Z * Z ^ 4 * Z ^ (4 * (sk.polyDeg + 9)) ≤ Z ^ generalTomoCompiledPolyDeg sk := by
          rw [← pow_succ', ← pow_add]
          exact pow_le_pow_right₀ hZ1 (by unfold generalTomoCompiledPolyDeg; omega)
        have h2pow : (2 : ℝ) ^ (sk.polyDeg + 9) ≤ (2 : ℝ) ^ (4 * (sk.polyDeg + 70)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hL_nn : 0 ≤ (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S' : ℝ) / ε))) ^ (sk.polyDeg + 9) :=
          pow_nonneg ((paperLog_ge_one _).trans' zero_le_one) _
        calc 22 * Z * (sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (171 : ℕ) *
              ((M : ℝ) ^ 2 * (S' : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
              (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S' : ℝ) / ε))) ^ (sk.polyDeg + 9))
            ≤ 22 * Z * (sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (171 : ℕ) *
                (2 * Z ^ 4) * ((2 : ℝ) ^ (sk.polyDeg + 9) * Z ^ (4 * (sk.polyDeg + 9)))) := by gcongr
          _ = sk.constC * (33600 : ℝ) ^ sk.polyDeg * (44 * (2 : ℝ) ^ (171 : ℕ)) * (2 : ℝ) ^ (sk.polyDeg + 9) *
                (Z * Z ^ 4 * Z ^ (4 * (sk.polyDeg + 9))) :=
              (by intro a b c d e f g; ring : ∀ a b c d e f g : ℝ,
                22 * a * (b * c * d * (2 * e) * (f * g)) = b * c * (44 * d) * f * (a * e * g))
                Z sk.constC ((33600 : ℝ) ^ sk.polyDeg) ((2 : ℝ) ^ (171 : ℕ)) (Z ^ 4)
                ((2 : ℝ) ^ (sk.polyDeg + 9)) (Z ^ (4 * (sk.polyDeg + 9)))
          _ ≤ max 1 sk.constC * (33600 : ℝ) ^ sk.polyDeg * ((2 : ℝ) ^ (245 : ℕ) * hashedCHash) *
                (2 : ℝ) ^ (4 * (sk.polyDeg + 70)) * Z ^ generalTomoCompiledPolyDeg sk := by
              have hsk_le : sk.constC ≤ max 1 sk.constC := le_max_right _ _
              have h44 : 44 * (2 : ℝ) ^ (171 : ℕ) ≤ (2 : ℝ) ^ (245 : ℕ) * hashedCHash := by
                have h1 : (44 : ℝ) * (2 : ℝ) ^ (171 : ℕ) ≤ (2 : ℝ) ^ (245 : ℕ) := by
                  calc (44 : ℝ) * (2 : ℝ) ^ (171 : ℕ) ≤ (2 : ℝ) ^ (74 : ℕ) * (2 : ℝ) ^ (171 : ℕ) :=
                        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
                    _ = (2 : ℝ) ^ (245 : ℕ) := by rw [← pow_add]
                exact h1.trans (le_mul_of_one_le_right (by positivity) hCh_ge1)
              gcongr
          _ = (generalTomoCompiledTimeConst sk / 2) * Z ^ generalTomoCompiledPolyDeg sk := by
              unfold generalTomoCompiledTimeConst; rw [pow_succ]
              exact (by intro a b c d e f; ring : ∀ a b c d e f : ℝ,
                a * b * (c * d) * e * f = (a * b * c * d * (e * 2) / 2) * f)
                (max 1 sk.constC) ((33600 : ℝ) ^ sk.polyDeg) ((2 : ℝ) ^ (245 : ℕ))
                hashedCHash ((2 : ℝ) ^ (4 * (sk.polyDeg + 70))) (Z ^ generalTomoCompiledPolyDeg sk)
      have hhalf_ge1 : (1 : ℝ) ≤ (generalTomoCompiledTimeConst sk / 2) * Z ^ generalTomoCompiledPolyDeg sk := by
        have hC2 := generalTomoCompiledTimeConst_half_ge_one sk
        have hZp : 1 ≤ Z ^ generalTomoCompiledPolyDeg sk := one_le_pow₀ hZ1
        calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
          _ ≤ (generalTomoCompiledTimeConst sk / 2) * Z ^ generalTomoCompiledPolyDeg sk :=
            mul_le_mul hC2 hZp zero_le_one (zero_le_one.trans hC2)
      calc (workOps : ℝ) ≤ rawGates + 1 := hceil
        _ ≤ (generalTomoCompiledTimeConst sk / 2) * Z ^ generalTomoCompiledPolyDeg sk +
            (generalTomoCompiledTimeConst sk / 2) * Z ^ generalTomoCompiledPolyDeg sk :=
          add_le_add hraw_bd hhalf_ge1
        _ = generalTomoCompiledTimeConst sk * Z ^ generalTomoCompiledPolyDeg sk :=
          (by intro a b; ring : ∀ a b : ℝ, (a / 2) * b + (a / 2) * b = a * b) _ _
    · intro ρ
      refine oracle_witness_comp _ (fun τ => AdaptiveBatchProtocol.transcriptOut τ) (fun i => ρ.exp_val (O i)) ?_
      rw [gt_probEvent_transcriptLaw_medianAmpProto_eq k_med P_one_disc ρ
        (fun v => ∃ i : Fin M, ε < |v i - ρ.exp_val (O i)|)]
      have hcomp_run := (compiled_fail_le_of_tv (AdaptiveBatchProtocol.protocolLaw P_one_disc ρ)
        (avgOutputLaw P_r_one hmeas_r ρ)
        (fun traj => ∃ i : Fin M, ε' < |peelingMidAt (peelingLevels ε') traj i - ρ.exp_val (O i)|)
        (hret_fail ρ) (hdisc_tv ρ)).2
      have hmed := (median_amp_runs_of_inv_sq hM1 hδ0 (by linarith) (AdaptiveBatchProtocol.protocolLaw P_one_disc ρ)
        (peelingMidAt (peelingLevels ε')) (fun i => ρ.exp_val (O i)) hcomp_run).1
      exact (probEvent_mono _ fun runs ⟨i, hi⟩ => ⟨i, lt_of_le_of_lt hε'le hi⟩).trans hmed

private lemma thm_general_tomo_compiled_oracle_fresh (sk : SolovayKitaevSpec) :
    ∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ)
      (_hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
      (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
      (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (B liveQubits workOps : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (∀ τ : prot.Transcript,
          (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
            generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) ∧
        (B : ℝ) ≤ generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
        (liveQubits : ℝ) ≤ generalTomoOracleConst * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
        (workOps : ℝ) ≤ generalTomoCompiledTimeConst sk *
          ((n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ generalTomoCompiledPolyDeg sk ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε) := by
  have hC_ret : (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) ≤ generalTomoOracleConst :=
    le_max_left _ _
  have hC_fresh : (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash ≤ generalTomoOracleConst :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_live : (2 : ℝ) ^ (44 : ℕ) * paperLog hashedCStar ≤ generalTomoOracleConst :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  intro n M a S hM hS O hO U hBE ε δ hε0 hε1 hδ0 hδ1
  have hPLM_nn : 0 ≤ paperLog (M : ℝ) := (paperLog_ge_one _).trans' zero_le_one
  have hPLMd_nn : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_ge_one _).trans' zero_le_one
  have hPLd_nn : 0 ≤ paperLog (1 / δ) := (paperLog_ge_one _).trans' zero_le_one
  obtain ⟨hZ2, hPL_le, hprod_le⟩ := oracle_witness_base_ge1 n M S hM hε0 hε1 hδ0 hδ1
  let Z : ℝ := (n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨prot, hcp, hok⟩ := oracle_witness_zero_case M O hε0 hδ0
    exact ⟨0, 0, 0, prot, fun τ => by rw [hcp τ, Nat.cast_zero]; have := generalTomoOracleConst_pos; positivity,
      by rw [Nat.cast_zero]; have := generalTomoOracleConst_pos; positivity,
      by rw [Nat.cast_zero]; have := generalTomoOracleConst_pos; positivity,
      by rw [Nat.cast_zero]; have := generalTomoCompiledTimeConst_pos sk; positivity, hok⟩
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hM1 : 1 ≤ M := by omega
    let S' : ℕ := max 1 S
    have haS' : a ≤ S' := le_trans hS (le_max_right 1 S)
    have hU_unit : ∀ i, U i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ := fun i => (hBE i).1
    have hU_zb : ∀ i, zeroBlock (U i) = (O i).mat := fun i => zeroBlock_eq_of_isBlockEncoding (hBE i)
    obtain ⟨B_s, P_s_one, hs_b, hs_c, hs_live, hs_time, hs_all⟩ :=
      (thm_main_general_compiled hn1 hM1 haS' (le_max_left 1 S) hε0 hε1.le hδ0 (by linarith)
        O hO U hU_unit hU_zb sk).2.2
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let b_runs : ℕ := 2 * k_med + 1
    let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
    let spaceStageBatches : ℕ → ℝ := fun l =>
      (4096 * 2 : ℝ) + hashedCHash * (2 : ℝ) ^ 2 * ((g_of l : ℝ) + 1) ^ 3
    let live_j : Fin J → ℕ := fun j =>
      let l := J - 1 - j.val
      let K_j := peelingK M 1 j.val l
      let res := projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S' 0 sk
      let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K_j +
        Nat.ceil (Real.logb 2 (hashedCStar * (2 : ℝ) * ((g_of l : ℝ) + 1))))
      n * K_j + 8 * k_bins_ub + res.auxQubits
    let liveQubits : ℕ := Finset.univ.sup live_j
    let rawTime : ℝ := (b_runs : ℝ) * ∑ j : Fin J,
      (peelingStages M 1 (J - 1 - j.val) : ℝ) * spaceStageBatches (J - 1 - j.val) *
      (2 * (peelingX M (J - 1 - j.val) : ℝ)) *
      ((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
        (peelingAExp M (J - 1 - j.val)) a S' 0 sk).cliffordTGates : ℝ)
    let workOps : ℕ := ⌈rawTime⌉₊
    have hS'_le : (S' : ℝ) ≤ (S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
      have h1_le : (1 : ℝ) ≤ (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
        have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hεinv2 : 1 ≤ ε⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hε0).mpr hε1.le)
        have hPL1 : 1 ≤ (paperLog (M : ℝ)) ^ 2 := one_le_pow₀ (paperLog_ge_one _)
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by gcongr
      dsimp only [S']; push_cast; exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) S]) (by linarith)
    refine ⟨B_s, liveQubits, workOps, medianAmpProto k_med P_s_one, ?_, ?_, ?_, ?_, ?_⟩
    · intro tr
      refine (hs_c tr).trans ?_
      rw [hashedFeedbackRateSpec_of_feedbackInfo_C_hash]
      rw [inv_pow, div_eq_mul_inv]
      have hrew : (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) * (ε ^ 2)⁻¹ =
          ((4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash) *
            (ε ^ 2)⁻¹ * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by ring
      rw [hrew]; gcongr
    · refine hs_b.trans ?_
      rw [inv_pow, div_eq_mul_inv]
      have h1 : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) ≤ generalTomoOracleConst :=
        (by norm_num : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) ≤
          44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5).trans hC_ret
      have hrew : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 * (ε ^ 2)⁻¹ =
          (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (ε ^ 2)⁻¹ * (paperLog (M : ℝ)) ^ 2 := by ring
      rw [hrew]; gcongr
    · refine nat_sup_cast_le live_j (by have := generalTomoOracleConst_pos; positivity) fun j => ?_
      have hj := hs_live j
      rw [hashedFeedbackRateSpec_of_feedbackInfo_C_star] at hj
      have hcast : (live_j j : ℝ) ≤
          (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar * ((S' : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
        dsimp only [live_j]; push_cast
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hj
      have hPLCs : 1 ≤ paperLog hashedCStar := paperLog_ge_one _
      calc (live_j j : ℝ)
          ≤ (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar *
              (((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
            have hmid : (S' : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ≤
                ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
              have hrew : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 = (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
                rw [inv_pow, div_eq_mul_inv]; ring
              rw [hrew]; linarith
            exact hcast.trans (mul_le_mul_of_nonneg_left hmid (show 0 ≤ (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar by positivity))
        _ ≤ (2 : ℝ) ^ (42 : ℕ) * paperLog hashedCStar *
              (2 * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2)) := by
            have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
            have h1 : (S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ≤
                2 * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by linarith
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ ((2 : ℝ) ^ (44 : ℕ) * paperLog hashedCStar) * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
            have h244 : (2 : ℝ) ^ (44 : ℕ) = 4 * (2 : ℝ) ^ (42 : ℕ) := by norm_num
            have hnn : 0 ≤ (S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by positivity
            nlinarith
        _ ≤ generalTomoOracleConst * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by gcongr
    · -- Bound `workOps = ⌈rawTime⌉₊`
      have hraw_nn : 0 ≤ rawTime :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => by dsimp only [spaceStageBatches]; have := hashedCHash_ge1; positivity)
      have hceil : (workOps : ℝ) ≤ rawTime + 1 := (Nat.ceil_lt_add_one hraw_nn).le
      have hZ1 : 1 ≤ Z := by linarith
      have hraw_bd : rawTime ≤ (generalTomoCompiledTimeConst sk / 2) * Z ^ generalTomoCompiledPolyDeg sk := by
        rw [hashedFeedbackRateSpec_of_feedbackInfo_C_hash] at hs_time
        refine hs_time.trans ?_
        have hPpow : (((n : ℝ) + 1) * (M : ℝ) * (S' : ℝ) / ε) ^ (sk.polyDeg + 70) ≤
            (2 : ℝ) ^ (sk.polyDeg + 70) * Z ^ (4 * (sk.polyDeg + 70)) := by
          calc _ ≤ (2 * Z ^ 4) ^ (sk.polyDeg + 70) := pow_le_pow_left₀ (by positivity) hprod_le _
            _ = (2 : ℝ) ^ (sk.polyDeg + 70) * Z ^ (4 * (sk.polyDeg + 70)) := by rw [mul_pow, ← pow_mul]
        have hsk_pos := sk.constC_pos
        have hCh_pos : 0 < hashedCHash := lt_of_lt_of_le zero_lt_one hashedCHash_ge1
        have hZpow : Z * Z ^ (4 * (sk.polyDeg + 70)) ≤ Z ^ generalTomoCompiledPolyDeg sk := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hZ1 (by unfold generalTomoCompiledPolyDeg; omega)
        have h2pow : (2 : ℝ) ^ (sk.polyDeg + 70) ≤ (2 : ℝ) ^ (4 * (sk.polyDeg + 70)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (240 : ℕ) * hashedCHash *
              paperLog ((M : ℝ) / δ) * (((n : ℝ) + 1) * (M : ℝ) * (S' : ℝ) / ε) ^ (sk.polyDeg + 70)
            ≤ sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (240 : ℕ) * hashedCHash *
              (2 * Z) * ((2 : ℝ) ^ (sk.polyDeg + 70) * Z ^ (4 * (sk.polyDeg + 70))) := by gcongr
          _ = sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 * (2 : ℝ) ^ (240 : ℕ)) * hashedCHash *
              (2 : ℝ) ^ (sk.polyDeg + 70) * (Z * Z ^ (4 * (sk.polyDeg + 70))) :=
              (by intro a b c d e f g; ring : ∀ a b c d e f g : ℝ,
                a * b * c * d * (2 * e) * (f * g) = a * b * (2 * c) * d * f * (e * g))
                sk.constC ((33600 : ℝ) ^ sk.polyDeg) ((2 : ℝ) ^ (240 : ℕ)) hashedCHash Z
                ((2 : ℝ) ^ (sk.polyDeg + 70)) (Z ^ (4 * (sk.polyDeg + 70)))
          _ ≤ max 1 sk.constC * (33600 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (245 : ℕ) * hashedCHash *
              (2 : ℝ) ^ (4 * (sk.polyDeg + 70)) * Z ^ generalTomoCompiledPolyDeg sk := by
              have hsk_le : sk.constC ≤ max 1 sk.constC := le_max_right _ _
              have h240 : 2 * (2 : ℝ) ^ (240 : ℕ) ≤ (2 : ℝ) ^ (245 : ℕ) := by
                rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
              gcongr
          _ = (generalTomoCompiledTimeConst sk / 2) * Z ^ generalTomoCompiledPolyDeg sk := by
              unfold generalTomoCompiledTimeConst; rw [pow_succ]
              exact (by intro a b c d e f; ring : ∀ a b c d e f : ℝ,
                a * b * c * d * e * f = (a * b * c * d * (e * 2) / 2) * f)
                (max 1 sk.constC) ((33600 : ℝ) ^ sk.polyDeg) ((2 : ℝ) ^ (245 : ℕ))
                hashedCHash ((2 : ℝ) ^ (4 * (sk.polyDeg + 70))) (Z ^ generalTomoCompiledPolyDeg sk)
      have hhalf_ge1 : (1 : ℝ) ≤ (generalTomoCompiledTimeConst sk / 2) * Z ^ generalTomoCompiledPolyDeg sk := by
        have hC2 := generalTomoCompiledTimeConst_half_ge_one sk
        have hZp : 1 ≤ Z ^ generalTomoCompiledPolyDeg sk := one_le_pow₀ hZ1
        calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
          _ ≤ (generalTomoCompiledTimeConst sk / 2) * Z ^ generalTomoCompiledPolyDeg sk :=
            mul_le_mul hC2 hZp zero_le_one (zero_le_one.trans hC2)
      calc (workOps : ℝ) ≤ rawTime + 1 := hceil
        _ ≤ (generalTomoCompiledTimeConst sk / 2) * Z ^ generalTomoCompiledPolyDeg sk +
            (generalTomoCompiledTimeConst sk / 2) * Z ^ generalTomoCompiledPolyDeg sk :=
          add_le_add hraw_bd hhalf_ge1
        _ = generalTomoCompiledTimeConst sk * Z ^ generalTomoCompiledPolyDeg sk :=
          (by intro a b; ring : ∀ a b : ℝ, (a / 2) * b + (a / 2) * b = a * b) _ _
    · intro ρ
      exact oracle_witness_comp _ (fun τ => AdaptiveBatchProtocol.transcriptOut τ) (fun i => ρ.exp_val (O i)) (hs_all ρ).1

/-- **Exact Compiled Witness for `GeneralTomoCompiledOracle` (`WUP.ADAPTGradients.Extensions`):**
    Provides `estimateRetainedCompiled` and `estimateFreshCompiled` with explicit polynomial
    `workOps` bounds directly from `thm_main_general_compiled` + `discretize_seeded_protocol`! -/
theorem thm_general_tomo_compiled_oracle_witness (sk : SolovayKitaevSpec) :
    -- (1) Compiled Retained-Batch Branch
    (∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ)
      (_hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
      (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
      (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (B workOps : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (∀ τ : prot.Transcript,
          (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
            generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) ∧
        (B : ℝ) ≤ generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
        (workOps : ℝ) ≤ generalTomoCompiledTimeConst sk *
          ((n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ generalTomoCompiledPolyDeg sk ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)) ∧
    -- (2) Compiled Fresh Space-Optimal Branch
    (∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ)
      (_hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
      (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
      (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (B liveQubits workOps : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (∀ τ : prot.Transcript,
          (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
            generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) ∧
        (B : ℝ) ≤ generalTomoOracleConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
        (liveQubits : ℝ) ≤ generalTomoOracleConst * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
        (workOps : ℝ) ≤ generalTomoCompiledTimeConst sk *
          ((n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ generalTomoCompiledPolyDeg sk ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)) :=
  ⟨thm_general_tomo_compiled_oracle_retained sk, thm_general_tomo_compiled_oracle_fresh sk⟩

end UnseededRetainedDiscretization

end

end WUP.GeneralTomography

