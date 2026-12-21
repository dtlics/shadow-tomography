import WUP.Foundations
import WUP.WeakMeasurement.Core
import WUP.WeakMeasurement.CountSketch
import WUP.FeedbackInfo
import WUP.GeneralTomography.GatesCore
import WUP.PauliTomography.Core
import WUP.PauliTomography.PauliOrder
import WUP.PauliTomography.PairAndCompile
import QuantumInfo.Entropy.SSA

/-!
# Pauli Shadow Tomography — Main Theorem 1 (`WUP.PauliTomography`)

Unconditional, zero-oracle formalization of Main Theorem 1 (`thm:main-pauli`, `sec_intro.tex:97`),
Propositions E.1–E.4 (`sec_pauli_core.tex`, `app_full_pair.tex`), Lemma E.2 (`lem:retry-tree`),
and Appendix G.2 compiled Clifford+T Pauli shadow tomography (`app_pauli_gates.tex:39–78`) on
genuine `AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B` quantum protocols with strict
state-independent quantifier order `∃ B P, ... ∧ ∀ ρ`.

## Structure
- **Section 0 (`ProtocolCombinators`):** Compositional `AdaptiveBatchProtocol` combinators
  (`protoBind`, `protoMap`, `protoRepeat`, `protoSeq`, `protoConstRand`), concrete physical POVMs
  (`pullbackPOVM_equiv`, `ancillaPOVM`, `multiSlotPOVM`, `bellCompareChannelPOVM`), unified
  `PauliSavedCircuit` abstraction, and adaptive total-variation telescoping (`adaptive_proto_tv_le`).
- **Section 1 (`CentralPauliMixedHolevo`):** `unitaryEvol_mem_pauliAlg`, mixed-unitary
  central-Pauli dephasing Holevo bounds for `slotReplayState` (`≤ 2 d ln 2`) and two-register
  `replayState` (`≤ 4 d ln 2`).
- **Section 2 (`OneTransition`):** Unconditional **Proposition E.1** (`prop_one_transition`)
  wiring `WUP.FeedbackInfo.prop_feedback_rates_general` with CountSketch probes (`multiSlotPOVM`),
  `hashed_dimension_holevo_bound` (doublings), and `slotReplayState_pauli_dephase_holevo` (jumps).
- **Section 3 (`RetryTreeAndRun`):** Unconditional **Lemma E.2** (`lem_retry_tree`) and
  **Proposition E.3** (`prop_pauli_run`) constructing the recursive 4-quarter retry-tree
  `AdaptiveBatchProtocol` and `T`-round weighted-voting run protocol.
- **Section 4 (`PairNoCap`):** Unconditional **Proposition E.4** (`prop_pair_nocap`) constructing
  the two-copy empirical-square (`pairTestOp` + `singleTestOp`) `AdaptiveBatchProtocol`.
- **Section 5 (`MainTheorem1`):** Unconditional **`thm_main_pauli_ideal`**, compiled
  **`thm_main_pauli_compiled`** (under `SolovayKitaevSpec` only, `≤ 2 n` live qubits and
  `poly(n, M, 1/ε, log(1/δ))` gates & bit ops), and exact `PauliTomoOracle` /
  `PauliTomoCompiledOracle`-compatible exports.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 0: `AdaptiveBatchProtocol` Combinators & Concrete Physical POVMs -/

section ProtocolCombinators

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Sequential composition (`bind`) of adaptive batch protocols. -/
def protoBind {α β : Type} {B : ℕ} :
    AdaptiveBatchProtocol d α B → (α → AdaptiveBatchProtocol d β B) →
      AdaptiveBatchProtocol d β B
  | .halt a, f => f a
  | .step k hk m hm Λ next, f => .step k hk m hm Λ (fun y => protoBind (next y) f)

/-- Classical post-processing (`map`) of a protocol's output. -/
def protoMap {α β : Type} {B : ℕ} (g : α → β) (P : AdaptiveBatchProtocol d α B) :
    AdaptiveBatchProtocol d β B :=
  protoBind P (fun a => .halt (g a))

/-- Equivalence between transcripts of `protoBind P f` and dependent pairs of transcripts. -/
def protoBindTranscriptEquiv {α β : Type} {B : ℕ} :
    (P : AdaptiveBatchProtocol d α B) → (f : α → AdaptiveBatchProtocol d β B) →
      AdaptiveBatchProtocol.Transcript (protoBind P f) ≃
        Σ τ₁ : AdaptiveBatchProtocol.Transcript P,
          AdaptiveBatchProtocol.Transcript (f (AdaptiveBatchProtocol.transcriptOut τ₁))
  | .halt a, f =>
      { toFun := fun τ₂ => ⟨PUnit.unit, τ₂⟩
        invFun := fun p => p.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨⟩, _⟩ => rfl }
  | .step _ _ _ _ _ next, f =>
      { toFun := fun ⟨y, t⟩ =>
          let p := protoBindTranscriptEquiv (next y) f t
          ⟨⟨y, p.1⟩, p.2⟩
        invFun := fun ⟨⟨y, t₁⟩, t₂⟩ =>
          ⟨y, (protoBindTranscriptEquiv (next y) f).symm ⟨t₁, t₂⟩⟩
        left_inv := fun ⟨y, t⟩ => by
          dsimp only
          congr 1
          exact (protoBindTranscriptEquiv (next y) f).symm_apply_apply t
        right_inv := fun ⟨⟨y, t₁⟩, t₂⟩ => by
          dsimp only
          have h := (protoBindTranscriptEquiv (next y) f).apply_symm_apply ⟨t₁, t₂⟩
          cases h1 : (protoBindTranscriptEquiv (next y) f) ((protoBindTranscriptEquiv (next y) f).symm ⟨t₁, t₂⟩) with
          | mk a b =>
            rw [h1] at h
            cases h
            rfl }

lemma protoBind_transcriptOut {α β : Type} {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
      (τ : AdaptiveBatchProtocol.Transcript (protoBind P f)),
      AdaptiveBatchProtocol.transcriptOut τ =
        AdaptiveBatchProtocol.transcriptOut (protoBindTranscriptEquiv P f τ).2
  | .halt _, _, _ => rfl
  | .step _ _ _ _ _ next, f, ⟨y, t⟩ => protoBind_transcriptOut (next y) f t

lemma protoBind_transcriptCopies {α β : Type} {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
      (τ : AdaptiveBatchProtocol.Transcript (protoBind P f)),
      AdaptiveBatchProtocol.transcriptCopies τ =
        AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv P f τ).1 +
        AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv P f τ).2
  | .halt _, _, _ => (Nat.zero_add _).symm
  | .step k _ _ _ _ next, f, ⟨y, t⟩ => by
      change k + AdaptiveBatchProtocol.transcriptCopies t =
        (k + AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv (next y) f t).1) +
        AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv (next y) f t).2
      rw [protoBind_transcriptCopies (next y) f t, Nat.add_assoc]

lemma protoBind_transcriptCopies_le {α β : Type} {B C₁ C₂ : ℕ}
    (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (h₁ : ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := P) τ ≤ C₁)
    (h₂ : ∀ a τ, AdaptiveBatchProtocol.transcriptCopies (P := f a) τ ≤ C₂)
    (τ : AdaptiveBatchProtocol.Transcript (protoBind P f)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ C₁ + C₂ := by
  rw [protoBind_transcriptCopies]
  exact Nat.add_le_add (h₁ _) (h₂ _ _)

lemma probExpect_mul_const {α : Type*} [Fintype α] (p : ProbDistribution α) (f : α → ℝ) (c : ℝ) :
    probExpect p (fun x => f x * c) = probExpect p f * c := by
  unfold probExpect
  simp_rw [← mul_assoc, ← Finset.sum_mul]

lemma probConst_self {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (ProbDistribution.constant a a : ℝ) = 1 := by
  simp [ProbDistribution.constant]

lemma probConst_apply_eq {α : Type*} [Fintype α] (a b : α) (h : a = b) :
    (ProbDistribution.constant a b : ℝ) = 1 := by
  subst h; simp [ProbDistribution.constant]

lemma probConst_apply_ne {α : Type*} [Fintype α] (a b : α) (h : a ≠ b) :
    (ProbDistribution.constant a b : ℝ) = 0 := by
  simp [ProbDistribution.constant, h]

lemma mstate_exp_val_sub {d : Type} [Fintype d] [DecidableEq d]
    (τ : MState d) (A B : HermitianMat d ℂ) :
    τ.exp_val (A - B) = τ.exp_val A - τ.exp_val B :=
  inner_sub_right _ _ _

lemma mixMState_mat {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
    (w : ProbDistribution ι) (σs : ι → MState d) :
    (mixMState w σs).m = ∑ j : ι, ((w j : ℝ) : ℂ) • (σs j).m :=
  rfl

lemma protoBind_transcriptLaw_apply {α β : Type} {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
      (sup : AdaptiveBatchProtocol.BatchSupply d B)
      (τ : AdaptiveBatchProtocol.Transcript (protoBind P f)),
      (AdaptiveBatchProtocol.transcriptLaw (protoBind P f) sup τ : ℝ) =
        (AdaptiveBatchProtocol.transcriptLaw P sup (protoBindTranscriptEquiv P f τ).1 : ℝ) *
        (AdaptiveBatchProtocol.transcriptLaw (f (AdaptiveBatchProtocol.transcriptOut
          (protoBindTranscriptEquiv P f τ).1)) sup (protoBindTranscriptEquiv P f τ).2 : ℝ)
  | .halt out, f, sup, τ => by
      change (AdaptiveBatchProtocol.transcriptLaw (f out) sup τ : ℝ) =
        (ProbDistribution.constant PUnit.unit PUnit.unit : ℝ) *
        (AdaptiveBatchProtocol.transcriptLaw (f out) sup τ : ℝ)
      rw [probConst_self, one_mul]
  | .step _ _ _ _ _ next, f, sup, ⟨y, t⟩ => by
      change (_ : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (protoBind (next y) f) sup t : ℝ) =
        ((_ : ℝ) * _) * _
      rw [protoBind_transcriptLaw_apply (next y) f sup t, mul_assoc]
      rfl

lemma protoBind_probExpect {α β : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (g : AdaptiveBatchProtocol.Transcript (protoBind P f) → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (protoBind P f) sup) g =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P sup) (fun τ₁ =>
        probExpect (AdaptiveBatchProtocol.transcriptLaw (f (AdaptiveBatchProtocol.transcriptOut τ₁)) sup)
          (fun τ₂ => g ((protoBindTranscriptEquiv P f).symm ⟨τ₁, τ₂⟩))) := by
  unfold probExpect
  rw [← Equiv.sum_comp (protoBindTranscriptEquiv P f).symm]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ₂ _ => ?_
  have hlaw := protoBind_transcriptLaw_apply P f sup ((protoBindTranscriptEquiv P f).symm ⟨τ₁, τ₂⟩)
  rw [Equiv.apply_symm_apply] at hlaw
  rw [hlaw, mul_assoc]

lemma protoBind_probExpect_out {α β : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (g : β → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (protoBind P f) sup)
      (fun τ => g (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P sup) (fun τ₁ =>
        probExpect (AdaptiveBatchProtocol.transcriptLaw (f (AdaptiveBatchProtocol.transcriptOut τ₁)) sup)
          (fun τ₂ => g (AdaptiveBatchProtocol.transcriptOut τ₂))) := by
  rw [protoBind_probExpect]
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun τ₂ _ => ?_
  congr 2
  dsimp only
  rw [protoBind_transcriptOut, Equiv.apply_symm_apply]

lemma protoBind_probEvent_out {α β : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (E : β → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protoBind P f) sup)
      (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P sup) (fun τ₁ =>
        probEvent (AdaptiveBatchProtocol.transcriptLaw (f (AdaptiveBatchProtocol.transcriptOut τ₁)) sup)
          (fun τ₂ => E (AdaptiveBatchProtocol.transcriptOut τ₂))) := by
  rw [probEvent_eq_expect, protoBind_probExpect_out (g := fun b => if E b then (1 : ℝ) else 0)]
  congr 1; funext τ₁
  exact (probEvent_eq_expect _ _).symm

lemma protoMap_transcriptCopies {α β : Type} {B : ℕ} (g : α → β)
    (P : AdaptiveBatchProtocol d α B)
    (τ : AdaptiveBatchProtocol.Transcript (protoMap g P)) :
    AdaptiveBatchProtocol.transcriptCopies τ =
      AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv P (fun a => .halt (g a)) τ).1 := by
  unfold protoMap at τ ⊢
  rw [protoBind_transcriptCopies]
  have h0 : AdaptiveBatchProtocol.transcriptCopies
      (protoBindTranscriptEquiv P (fun a => .halt (g a)) τ).2 = 0 := rfl
  omega

lemma protoMap_probExpect_out {α β : Type} {B : ℕ} (g : α → β)
    (P : AdaptiveBatchProtocol d α B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (h : β → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (protoMap g P) sup)
      (fun τ => h (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P sup)
        (fun τ => h (g (AdaptiveBatchProtocol.transcriptOut τ))) := by
  unfold protoMap
  rw [protoBind_probExpect_out]
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  congr 1
  dsimp only
  unfold probExpect
  change ∑ τ₂ : PUnit, (ProbDistribution.constant PUnit.unit τ₂ : ℝ) * h (g (AdaptiveBatchProtocol.transcriptOut τ₁)) = _
  rw [Fintype.sum_unique, probConst_self, one_mul]

lemma protoMap_probEvent_out {α β : Type} {B : ℕ} (g : α → β)
    (P : AdaptiveBatchProtocol d α B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (E : β → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (protoMap g P) sup)
      (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P sup)
        (fun τ => E (g (AdaptiveBatchProtocol.transcriptOut τ))) := by
  rw [probEvent_eq_expect, protoMap_probExpect_out (h := fun b => if E b then (1 : ℝ) else 0),
    ← probEvent_eq_expect]

lemma protoBind_transcriptOut_exists {α β : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (τ : AdaptiveBatchProtocol.Transcript (protoBind P f)) :
    ∃ (τ₁ : AdaptiveBatchProtocol.Transcript P)
      (τ₂ : AdaptiveBatchProtocol.Transcript (f (AdaptiveBatchProtocol.transcriptOut τ₁))),
      AdaptiveBatchProtocol.transcriptOut τ = AdaptiveBatchProtocol.transcriptOut τ₂ :=
  ⟨(protoBindTranscriptEquiv P f τ).1, (protoBindTranscriptEquiv P f τ).2, protoBind_transcriptOut P f τ⟩

/-- Sequential execution of `N` independent protocols, collecting all `N` outputs. -/
def protoSeq {α : Type} {B : ℕ} :
    (N : ℕ) → (Fin N → AdaptiveBatchProtocol d α B) → AdaptiveBatchProtocol d (Fin N → α) B
  | 0, _ => .halt Fin.elim0
  | N + 1, Ps =>
      protoBind (protoSeq N (fun i => Ps i.castSucc)) fun pref =>
        protoMap (fun last => Fin.snoc pref last) (Ps (Fin.last N))

/-- Repeat one protocol `N` times independently. -/
def protoRepeat {α : Type} {B : ℕ} (N : ℕ) (P : AdaptiveBatchProtocol d α B) :
    AdaptiveBatchProtocol d (Fin N → α) B :=
  protoSeq N (fun _ => P)

lemma protoSeq_copies_le {α : Type} {B : ℕ} :
    ∀ (N : ℕ) (Ps : Fin N → AdaptiveBatchProtocol d α B) (Cs : Fin N → ℕ),
      (∀ i τ, AdaptiveBatchProtocol.transcriptCopies (P := Ps i) τ ≤ Cs i) →
      ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := protoSeq N Ps) τ ≤ ∑ i : Fin N, Cs i
  | 0, _, _, _, _ => by simp [protoSeq, AdaptiveBatchProtocol.transcriptCopies]
  | N + 1, Ps, Cs, hC, τ => by
      dsimp only [protoSeq] at τ ⊢
      rw [Fin.sum_univ_castSucc]
      refine protoBind_transcriptCopies_le _ _ (protoSeq_copies_le N (fun i => Ps i.castSucc)
        (fun i => Cs i.castSucc) (fun i => hC i.castSucc)) (fun pref τ' => ?_) τ
      rw [protoMap_transcriptCopies]
      exact hC (Fin.last N) _

lemma protoRepeat_copies_le {α : Type} {B C : ℕ} (N : ℕ) (P : AdaptiveBatchProtocol d α B)
    (hC : ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := P) τ ≤ C)
    (τ : AdaptiveBatchProtocol.Transcript (protoRepeat N P)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ N * C := by
  have h := protoSeq_copies_le N (fun _ => P) (fun _ => C) (fun _ => hC) τ
  simpa [protoRepeat] using h

lemma protoSeq_outputLaw {α : Type} [Fintype α] [DecidableEq α] {B : ℕ} :
    ∀ (N : ℕ) (Ps : Fin N → AdaptiveBatchProtocol d α B)
      (sup : AdaptiveBatchProtocol.BatchSupply d B),
      AdaptiveBatchProtocol.outputLaw (protoSeq N Ps) sup =
        probProdPi (fun i : Fin N => AdaptiveBatchProtocol.outputLaw (Ps i) sup)
  | 0, _, sup => by
      ext x
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hx
      rw [AdaptiveBatchProtocol.outputLaw, probMap_apply, probProdPi_apply, Fin.prod_univ_zero]
      change ∑ τ ∈ Finset.univ.filter (fun _ : PUnit => (Fin.elim0 : Fin 0 → α) = Fin.elim0),
        (ProbDistribution.constant PUnit.unit τ : ℝ) = 1
      rw [Finset.filter_true_of_mem (fun _ _ => rfl), Fintype.sum_unique, probConst_self]
  | N + 1, Ps, sup => by
      ext x
      have h1 : (AdaptiveBatchProtocol.outputLaw (protoSeq (N + 1) Ps) sup x : ℝ) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw (protoSeq (N + 1) Ps) sup)
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = x) := by
        classical
        simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent]
      rw [h1, protoSeq, protoBind_probEvent_out (E := fun y => y = x)]
      have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (protoSeq N (fun i => Ps i.castSucc)),
          probEvent (AdaptiveBatchProtocol.transcriptLaw
              (protoMap (fun last => Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁) last) (Ps (Fin.last N))) sup)
            (fun τ₂ => AdaptiveBatchProtocol.transcriptOut τ₂ = x) =
          (if AdaptiveBatchProtocol.transcriptOut τ₁ = Fin.init x then (1 : ℝ) else 0) *
            (AdaptiveBatchProtocol.outputLaw (Ps (Fin.last N)) sup (x (Fin.last N)) : ℝ) := by
        intro τ₁
        rw [protoMap_probEvent_out (E := fun y => y = x)]
        by_cases hpre : AdaptiveBatchProtocol.transcriptOut τ₁ = Fin.init x
        · simp only [hpre, ↓reduceIte, one_mul]
          have hiff : ∀ last : α, Fin.snoc (Fin.init x) last = x ↔ last = x (Fin.last N) := fun last => by
            constructor
            · intro h; have := congrFun h (Fin.last N); simpa [Fin.snoc] using this
            · rintro rfl; exact Fin.snoc_init_self x
          classical
          simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent, hiff]
        · simp only [hpre, ↓reduceIte, zero_mul]
          have hne : ∀ last : α, Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁) last ≠ x := fun last heq =>
            hpre (by funext i; have := congrFun heq i.castSucc; simpa [Fin.snoc, Fin.init] using this)
          classical
          simp [probEvent, hne]
      simp_rw [hinner]
      rw [probExpect_mul_const]
      have hpref : probExpect (AdaptiveBatchProtocol.transcriptLaw (protoSeq N (fun i => Ps i.castSucc)) sup)
          (fun τ₁ => if AdaptiveBatchProtocol.transcriptOut τ₁ = Fin.init x then (1 : ℝ) else 0) =
          (AdaptiveBatchProtocol.outputLaw (protoSeq N (fun i => Ps i.castSucc)) sup (Fin.init x) : ℝ) := by
        classical
        rw [← probEvent_eq_expect]
        simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent]
      rw [hpref, protoSeq_outputLaw N (fun i => Ps i.castSucc) sup]
      simp only [probProdPi_apply, Fin.prod_univ_castSucc, Fin.init]

lemma protoRepeat_outputLaw {α : Type} [Fintype α] [DecidableEq α] {B : ℕ}
    (N : ℕ) (P : AdaptiveBatchProtocol d α B) (sup : AdaptiveBatchProtocol.BatchSupply d B) :
    AdaptiveBatchProtocol.outputLaw (protoRepeat N P) sup =
      probProdPi (fun _ : Fin N => AdaptiveBatchProtocol.outputLaw P sup) :=
  protoSeq_outputLaw N (fun _ => P) sup

/-- Sequential execution of `N` independent protocols with dependent output types `α : Fin N → Type`. -/
def protoDepSeq {B : ℕ} :
    (N : ℕ) → {α : Fin N → Type} → (∀ i : Fin N, AdaptiveBatchProtocol d (α i) B) →
      AdaptiveBatchProtocol d (∀ i : Fin N, α i) B
  | 0, _, _ => .halt (fun i => Fin.elim0 i)
  | N + 1, _, Ps =>
      protoBind (protoDepSeq N (fun i => Ps i.castSucc)) fun pref =>
        protoMap (fun last => Fin.snoc pref last) (Ps (Fin.last N))

lemma protoDepSeq_copies_le {B : ℕ} :
    ∀ (N : ℕ) {α : Fin N → Type} (Ps : ∀ i : Fin N, AdaptiveBatchProtocol d (α i) B) (Cs : Fin N → ℕ),
      (∀ i τ, AdaptiveBatchProtocol.transcriptCopies (P := Ps i) τ ≤ Cs i) →
      ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := protoDepSeq N Ps) τ ≤ ∑ i : Fin N, Cs i
  | 0, _, _, _, _, _ => by simp [protoDepSeq, AdaptiveBatchProtocol.transcriptCopies]
  | N + 1, _, Ps, Cs, hC, τ => by
      dsimp only [protoDepSeq] at τ ⊢
      rw [Fin.sum_univ_castSucc]
      refine protoBind_transcriptCopies_le _ _ (protoDepSeq_copies_le N (fun i => Ps i.castSucc)
        (fun i => Cs i.castSucc) (fun i => hC i.castSucc)) (fun pref τ' => ?_) τ
      rw [protoMap_transcriptCopies]
      exact hC (Fin.last N) _

lemma protoDepSeq_outputLaw {B : ℕ} :
    ∀ (N : ℕ) {α : Fin N → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (Ps : ∀ i : Fin N, AdaptiveBatchProtocol d (α i) B)
      (sup : AdaptiveBatchProtocol.BatchSupply d B),
      AdaptiveBatchProtocol.outputLaw (protoDepSeq N Ps) sup =
        probProdPi (fun i : Fin N => AdaptiveBatchProtocol.outputLaw (Ps i) sup)
  | 0, α, _, _, _, sup => by
      ext x
      have hx : x = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
      subst hx
      rw [AdaptiveBatchProtocol.outputLaw, probMap_apply, probProdPi_apply, Fin.prod_univ_zero]
      simp only [Finset.sum_filter]
      change ∑ τ : PUnit, (if (fun i : Fin 0 => Fin.elim0 i) = (fun i => Fin.elim0 i) then
        (ProbDistribution.constant PUnit.unit τ : ℝ) else 0) = 1
      simp only [↓reduceIte, Fintype.sum_unique, probConst_self]
  | N + 1, α, _, _, Ps, sup => by
      classical
      ext x
      have h1 : (AdaptiveBatchProtocol.outputLaw (protoDepSeq (N + 1) Ps) sup x : ℝ) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw (protoDepSeq (N + 1) Ps) sup)
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = x) := by
        simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent]
      rw [h1, protoDepSeq, protoBind_probEvent_out (E := fun y => y = x)]
      let xInit : ∀ i : Fin N, α i.castSucc := fun i => x i.castSucc
      have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (protoDepSeq N (fun i => Ps i.castSucc)),
          probEvent (AdaptiveBatchProtocol.transcriptLaw
              (protoMap (fun last => Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁) last) (Ps (Fin.last N))) sup)
            (fun τ₂ => AdaptiveBatchProtocol.transcriptOut τ₂ = x) =
          (if AdaptiveBatchProtocol.transcriptOut τ₁ = xInit then (1 : ℝ) else 0) *
            (AdaptiveBatchProtocol.outputLaw (Ps (Fin.last N)) sup (x (Fin.last N)) : ℝ) := by
        intro τ₁
        rw [protoMap_probEvent_out (E := fun y => y = x)]
        by_cases hpre : AdaptiveBatchProtocol.transcriptOut τ₁ = xInit
        · simp only [hpre, ↓reduceIte, one_mul]
          have hiff : ∀ last : α (Fin.last N), Fin.snoc xInit last = x ↔ last = x (Fin.last N) := fun last => by
            constructor
            · intro h; have := congrFun h (Fin.last N); simpa [Fin.snoc] using this
            · rintro rfl; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc, xInit]
          simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent, hiff]
        · simp only [hpre, ↓reduceIte, zero_mul]
          have hne : ∀ last : α (Fin.last N), Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁) last ≠ x := fun last heq =>
            hpre (funext fun i => by have := congrFun heq i.castSucc; simpa [Fin.snoc, xInit] using this)
          simp [probEvent, hne]
      simp_rw [hinner]
      rw [probExpect_mul_const]
      have hpref : probExpect (AdaptiveBatchProtocol.transcriptLaw (protoDepSeq N (fun i => Ps i.castSucc)) sup)
          (fun τ₁ => if AdaptiveBatchProtocol.transcriptOut τ₁ = xInit then (1 : ℝ) else 0) =
          (AdaptiveBatchProtocol.outputLaw (protoDepSeq N (fun i => Ps i.castSucc)) sup xInit : ℝ) := by
        rw [← probEvent_eq_expect]
        simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent]
      rw [hpref, protoDepSeq_outputLaw N (fun i => Ps i.castSucc) sup]
      simp only [probProdPi_apply, Fin.prod_univ_castSucc, xInit]

/-- Zero-copy classical randomness step (`k = 0 ≤ B`) drawing from any finite `ProbDistribution (Fin m)`. -/
def constPOVM {m : ℕ} (dist : ProbDistribution (Fin m)) : POVM (Fin m) (Fin 0 → d) where
  mats := fun y => (dist y : ℝ) • (1 : HermitianMat (Fin 0 → d) ℂ)
  nonneg := fun y => by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul, HermitianMat.mat_one]
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (prob_nonneg dist y)
  normalized := by
    rw [← Finset.sum_smul, dist.normalized, one_smul]

lemma constPOVM_measure {m : ℕ} (dist : ProbDistribution (Fin m)) (σ : MState (Fin 0 → d)) :
    (constPOVM (d := d) dist).measure σ = dist := by
  ext y
  change ⟪(dist y : ℝ) • (1 : HermitianMat (Fin 0 → d) ℂ), σ.M⟫ = (dist y : ℝ)
  rw [real_inner_comm]
  change σ.exp_val ((dist y : ℝ) • (1 : HermitianMat (Fin 0 → d) ℂ)) = (dist y : ℝ)
  rw [σ.exp_val_smul, σ.exp_val_one, mul_one]

/-- Zero-copy classical random draw inside an `AdaptiveBatchProtocol`. -/
def protoConstRand {B m : ℕ} (hm : 0 < m) (dist : ProbDistribution (Fin m)) :
    AdaptiveBatchProtocol d (Fin m) B :=
  .step 0 (Nat.zero_le B) m hm (constPOVM dist) (fun y => .halt y)

lemma protoConstRand_copies {B m : ℕ} (hm : 0 < m) (dist : ProbDistribution (Fin m))
    (τ : AdaptiveBatchProtocol.Transcript (protoConstRand (d := d) (B := B) hm dist)) :
    AdaptiveBatchProtocol.transcriptCopies τ = 0 := by
  rcases τ with ⟨y, ⟨⟩⟩; rfl

lemma protoConstRand_outputLaw {B m : ℕ} (hm : 0 < m) (dist : ProbDistribution (Fin m))
    (sup : AdaptiveBatchProtocol.BatchSupply d B) :
    AdaptiveBatchProtocol.outputLaw (protoConstRand (d := d) (B := B) hm dist) sup = dist := by
  ext y
  rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
  change ∑ x ∈ Finset.univ.filter (fun τ : Σ y' : Fin m, PUnit => τ.1 = y),
      (((constPOVM (d := d) dist).measure (sup 0 (Nat.zero_le B)) x.1 : ℝ) *
        (ProbDistribution.constant PUnit.unit x.2 : ℝ)) = (dist y : ℝ)
  rw [constPOVM_measure, Finset.sum_filter, Fintype.sum_sigma]
  simp [ProbDistribution.constant]

/-- Pullback of a POVM across a basis equivalence `e : d₁ ≃ d₂`. -/
def pullbackPOVM_equiv {ι d₁ d₂ : Type} [Fintype ι] [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₁ ≃ d₂) (Λ : POVM ι d₂) : POVM ι d₁ :=
  let M_of : ι → HermitianMat d₁ ℂ := fun m =>
    ⟨Matrix.of fun x y => (Λ.mats m).mat (e x) (e y), by
      show (Matrix.of fun x y => (Λ.mats m).mat (e x) (e y))ᴴ =
        Matrix.of fun x y => (Λ.mats m).mat (e x) (e y)
      ext x y; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      exact congrFun₂ (Λ.mats m).H (e x) (e y)⟩
  { mats := M_of
    nonneg := fun m => by
      rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(M_of m).H, fun v => ?_⟩
      have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (HermitianMat.zero_le_iff.mp (Λ.nonneg m))).2 (v ∘ e.symm)
      have heq : star v ⬝ᵥ ((M_of m).mat *ᵥ v) =
          star (v ∘ e.symm) ⬝ᵥ ((Λ.mats m).mat *ᵥ (v ∘ e.symm)) := by
        simp only [M_of, dotProduct, Matrix.mulVec, Pi.star_apply, Function.comp_apply]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Equiv.symm_apply_apply]; congr 1
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun y _ => by rw [Equiv.symm_apply_apply]; rfl
      rw [heq]; exact hpsd
    normalized := by
      change (∑ m : ι, M_of m) = 1
      apply Subtype.ext
      change (∑ m : ι, M_of m).mat = (1 : HermitianMat d₁ ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      ext x y
      rw [Matrix.sum_apply, Matrix.one_apply]
      have hnorm := congrFun₂ (congrArg HermitianMat.mat Λ.normalized) (e x) (e y)
      rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.mat_one, Matrix.one_apply] at hnorm
      change (∑ m : ι, (Λ.mats m).mat (e x) (e y)) = _
      rw [hnorm]; simp [e.injective.eq_iff] }

lemma pullbackPOVM_equiv_measure {ι d₁ d₂ : Type} [Fintype ι] [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (e : d₁ ≃ d₂) (Λ : POVM ι d₂)
    (ρ₁ : MState d₁) (ρ₂ : MState d₂)
    (hρ : ∀ x y, ρ₁.m x y = ρ₂.m (e x) (e y)) :
    (pullbackPOVM_equiv e Λ).measure ρ₁ = Λ.measure ρ₂ := by
  ext m
  change Complex.re ((Matrix.of fun x y => (Λ.mats m).mat (e x) (e y)) * ρ₁.m).trace =
    Complex.re ((Λ.mats m).mat * ρ₂.m).trace
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => by rw [hρ y x]

/-- Relabel the outcome alphabet of a POVM across an equivalence `e : ι₁ ≃ ι₂`. -/
def reindexPOVM {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) (Λ : POVM ι₂ d) :
    POVM ι₁ d where
  mats := fun i => Λ.mats (e i)
  nonneg := fun i => Λ.nonneg (e i)
  normalized := by rw [Equiv.sum_comp e]; exact Λ.normalized

lemma reindexPOVM_measure {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (e : ι₁ ≃ ι₂) (Λ : POVM ι₂ d) (ρ : MState d) :
    (reindexPOVM e Λ).measure ρ = probMap e.symm (Λ.measure ρ) := by
  ext i
  rw [probMap_apply, Finset.sum_filter, Finset.sum_eq_single (e i)]
  · simp [reindexPOVM]; rfl
  · intro j _ hj; simp [show e.symm j ≠ i from fun h => hj (by rw [← h, Equiv.apply_symm_apply])]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Canonical equivalences `(Fin 1 → d) ≃ d` and `(Fin 2 → d) ≃ d × d`. -/
def fin1Equiv (d : Type) : (Fin 1 → d) ≃ d where
  toFun := fun f => f 0
  invFun := fun x _ => x
  left_inv := fun f => funext fun i => by fin_cases i; rfl
  right_inv := fun _ => rfl

def fin2Equiv (d : Type) : (Fin 2 → d) ≃ d × d where
  toFun := fun f => (f 0, f 1)
  invFun := fun p i => if i.val = 0 then p.1 else p.2
  left_inv := fun f => funext fun i => by fin_cases i <;> rfl
  right_inv := fun ⟨_, _⟩ => rfl

lemma iidSupply_one_entry (ρ : MState d) (x y : Fin 1 → d) :
    (AdaptiveBatchProtocol.iidSupply (B := 2) ρ 1 (by omega)).m x y =
      ρ.m (fin1Equiv d x) (fin1Equiv d y) := by
  change (∏ t : Fin 1, ρ.m (x t) (y t)) = ρ.m (x 0) (y 0)
  simp

lemma iidSupply_two_entry (ρ : MState d) (x y : Fin 2 → d) :
    (AdaptiveBatchProtocol.iidSupply (B := 2) ρ 2 (by omega)).m x y =
      (ρ ⊗ᴹ ρ).m (fin2Equiv d x) (fin2Equiv d y) := by
  change (∏ t : Fin 2, ρ.m (x t) (y t)) = ρ.m (x 0) (y 0) * ρ.m (x 1) (y 1)
  exact Fin.prod_univ_two _

/-- Lift any single-copy `POVM Out d` (`Nonempty Out`) into a 1-copy step of `AdaptiveBatchProtocol d Out 2`. -/
def singleCopyStep {Out : Type} [Fintype Out] [Nonempty Out] (Λ : POVM Out d) :
    AdaptiveBatchProtocol d Out 2 :=
  let eOut : Fin (Fintype.card Out) ≃ Out := (Fintype.equivFin Out).symm
  .step 1 (by omega) (Fintype.card Out) Fintype.card_pos
    (reindexPOVM eOut (pullbackPOVM_equiv (fin1Equiv d) Λ))
    (fun y => .halt (eOut y))

lemma singleCopyStep_copies {Out : Type} [Fintype Out] [Nonempty Out] (Λ : POVM Out d)
    (τ : AdaptiveBatchProtocol.Transcript (singleCopyStep Λ)) :
    AdaptiveBatchProtocol.transcriptCopies τ = 1 := by
  rcases τ with ⟨_, ⟨⟩⟩; rfl

lemma singleCopyStep_outputLaw {Out : Type} [Fintype Out] [DecidableEq Out] [Nonempty Out]
    (Λ : POVM Out d) (ρ : MState d) :
    AdaptiveBatchProtocol.outputLaw (singleCopyStep Λ) (AdaptiveBatchProtocol.iidSupply ρ) =
      Λ.measure ρ := by
  let eOut : Fin (Fintype.card Out) ≃ Out := (Fintype.equivFin Out).symm
  ext o
  have hmeas : (reindexPOVM eOut (pullbackPOVM_equiv (fin1Equiv d) Λ)).measure
      (AdaptiveBatchProtocol.iidSupply (B := 2) ρ 1 (by omega)) =
      probMap eOut.symm (Λ.measure ρ) := by
    rw [reindexPOVM_measure, pullbackPOVM_equiv_measure (fin1Equiv d) Λ _ ρ (iidSupply_one_entry ρ)]
  rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
  change ∑ x ∈ Finset.univ.filter (fun τ : Σ y : Fin (Fintype.card Out), PUnit => eOut τ.1 = o),
      (((reindexPOVM eOut (pullbackPOVM_equiv (fin1Equiv d) Λ)).measure
          (AdaptiveBatchProtocol.iidSupply (B := 2) ρ 1 (by omega)) x.1 : ℝ) *
        (ProbDistribution.constant PUnit.unit x.2 : ℝ)) = (Λ.measure ρ o : ℝ)
  rw [hmeas, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single (eOut.symm o)]
  · simp [probMap_apply, ProbDistribution.constant]
    rw [Finset.sum_filter]; simp
  · intro y _ hy
    have hne : eOut y ≠ o := fun h => hy (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Lift any two-copy `POVM Out (d × d)` (`Nonempty Out`) into a 2-copy step of `AdaptiveBatchProtocol d Out 2`. -/
def twoCopyStep {Out : Type} [Fintype Out] [Nonempty Out] (Λ : POVM Out (d × d)) :
    AdaptiveBatchProtocol d Out 2 :=
  let eOut : Fin (Fintype.card Out) ≃ Out := (Fintype.equivFin Out).symm
  .step 2 (by omega) (Fintype.card Out) Fintype.card_pos
    (reindexPOVM eOut (pullbackPOVM_equiv (fin2Equiv d) Λ))
    (fun y => .halt (eOut y))

lemma twoCopyStep_copies {Out : Type} [Fintype Out] [Nonempty Out] (Λ : POVM Out (d × d))
    (τ : AdaptiveBatchProtocol.Transcript (twoCopyStep Λ)) :
    AdaptiveBatchProtocol.transcriptCopies τ = 2 := by
  rcases τ with ⟨_, ⟨⟩⟩; rfl

lemma twoCopyStep_outputLaw {Out : Type} [Fintype Out] [DecidableEq Out] [Nonempty Out]
    (Λ : POVM Out (d × d)) (ρ : MState d) :
    AdaptiveBatchProtocol.outputLaw (twoCopyStep Λ) (AdaptiveBatchProtocol.iidSupply ρ) =
      Λ.measure (ρ ⊗ᴹ ρ) := by
  let eOut : Fin (Fintype.card Out) ≃ Out := (Fintype.equivFin Out).symm
  ext o
  have hmeas : (reindexPOVM eOut (pullbackPOVM_equiv (fin2Equiv d) Λ)).measure
      (AdaptiveBatchProtocol.iidSupply (B := 2) ρ 2 (by omega)) =
      probMap eOut.symm (Λ.measure (ρ ⊗ᴹ ρ)) := by
    rw [reindexPOVM_measure, pullbackPOVM_equiv_measure (fin2Equiv d) Λ _ (ρ ⊗ᴹ ρ) (iidSupply_two_entry ρ)]
  rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
  change ∑ x ∈ Finset.univ.filter (fun τ : Σ y : Fin (Fintype.card Out), PUnit => eOut τ.1 = o),
      (((reindexPOVM eOut (pullbackPOVM_equiv (fin2Equiv d) Λ)).measure
          (AdaptiveBatchProtocol.iidSupply (B := 2) ρ 2 (by omega)) x.1 : ℝ) *
        (ProbDistribution.constant PUnit.unit x.2 : ℝ)) = (Λ.measure (ρ ⊗ᴹ ρ) o : ℝ)
  rw [hmeas, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single (eOut.symm o)]
  · simp [probMap_apply, ProbDistribution.constant]
    rw [Finset.sum_filter]; simp
  · intro y _ hy
    have hne : eOut y ≠ o := fun h => hy (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Single-copy direct Pauli measurement step (`k = 1 ≤ 2`). -/
def pauliDirectStep {n : ℕ} (P : PauliString n) : AdaptiveBatchProtocol (QubitVec n) Qubit 2 :=
  singleCopyStep (pauliPOVM P)

/-- Two-copy Bell pilot measurement step (`k = 2 ≤ 2`). -/
def bellPilotStep (n : ℕ) : AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  twoCopyStep (bellPOVM n)

/-- **Ancilla-assisted physical POVM (`ancillaPOVM`):**
    Prepares ancilla `|φ⟩` on `d_p`, evolves `|φ⟩⟨φ| ⊗ ω` by unitary `U`, and measures `M_p`.
    Produces an exact `POVM Y d` whose Born-rule law equals `M_p.measure (mstateConj U hU (|φ⟩⟨φ| ⊗ ω))`. -/
def ancillaPOVM {Y d_p : Type} [Fintype Y] [Fintype d_p] [DecidableEq d_p]
    (φ : Ket d_p) (U : Matrix (d_p × d) (d_p × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (d_p × d) ℂ)
    (M_p : POVM Y (d_p × d)) : POVM Y d :=
  let eff : Y → HermitianMat d ℂ := fun y =>
    let A := Uᴴ * (M_p.mats y).mat * U
    ⟨Matrix.of fun x₁ x₂ => ∑ a₁ : d_p, ∑ a₂ : d_p, star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂, by
      have hA_H : A.IsHermitian := by
        change (Uᴴ * (M_p.mats y).mat * U)ᴴ = Uᴴ * (M_p.mats y).mat * U
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (M_p.mats y).H, Matrix.mul_assoc]
      show (Matrix.of fun x₁ x₂ => ∑ a₁ : d_p, ∑ a₂ : d_p, star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂)ᴴ =
        Matrix.of fun x₁ x₂ => ∑ a₁ : d_p, ∑ a₂ : d_p, star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂
      ext x₁ x₂
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      have hAe : star (A (a₂, x₂) (a₁, x₁)) = A (a₁, x₁) (a₂, x₂) := congrFun₂ hA_H (a₁, x₁) (a₂, x₂)
      rw [hAe]; ring⟩
  { mats := eff
    nonneg := fun y => by
      rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(eff y).H, fun v => ?_⟩
      let w : d_p × d → ℂ := fun ax => φ.vec ax.1 * v ax.2
      have hpsdM := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (HermitianMat.zero_le_iff.mp (M_p.nonneg y))).2 (U *ᵥ w)
      have hU_eq : star (U *ᵥ w) ⬝ᵥ ((M_p.mats y).mat *ᵥ (U *ᵥ w)) =
          star w ⬝ᵥ ((Uᴴ * (M_p.mats y).mat * U) *ᵥ w) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have heq : star v ⬝ᵥ ((eff y).mat *ᵥ v) =
          star w ⬝ᵥ ((Uᴴ * (M_p.mats y).mat * U) *ᵥ w) := by
        set A := Uᴴ * (M_p.mats y).mat * U
        change ∑ x₁ : d, star (v x₁) * ∑ x₂ : d, (∑ a₁ : d_p, ∑ a₂ : d_p, star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂) * v x₂ =
          ∑ p₁ : d_p × d, star (φ.vec p₁.1 * v p₁.2) * ∑ p₂ : d_p × d, A p₁ p₂ * (φ.vec p₂.1 * v p₂.2)
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, star_mul', Finset.sum_mul, Finset.mul_sum]
        calc ∑ x₁ : d, ∑ x₂ : d, ∑ a₁ : d_p, ∑ a₂ : d_p,
              star (v x₁) * (star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂ * v x₂)
            = ∑ x₁ : d, ∑ a₁ : d_p, ∑ x₂ : d, ∑ a₂ : d_p,
                star (v x₁) * (star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂ * v x₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a₁ : d_p, ∑ x₁ : d, ∑ x₂ : d, ∑ a₂ : d_p,
                star (v x₁) * (star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂ * v x₂) :=
              Finset.sum_comm
          _ = ∑ a₁ : d_p, ∑ x₁ : d, ∑ a₂ : d_p, ∑ x₂ : d,
                star (v x₁) * (star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂ * v x₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, ← hU_eq]; exact hpsdM
    normalized := by
      apply Subtype.ext
      change (∑ y : Y, eff y).mat = (1 : HermitianMat d ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      have hsumM : ∑ y : Y, (M_p.mats y).mat = 1 := by
        have := congrArg HermitianMat.mat M_p.normalized
        rwa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at this
      have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
      have hsumA : ∑ y : Y, Uᴴ * (M_p.mats y).mat * U = 1 := by
        calc ∑ y : Y, Uᴴ * (M_p.mats y).mat * U
            = (∑ y : Y, Uᴴ * (M_p.mats y).mat) * U := (Finset.sum_mul _ _ _).symm
          _ = (Uᴴ * ∑ y : Y, (M_p.mats y).mat) * U := by rw [Finset.mul_sum]
          _ = 1 := by rw [hsumM, Matrix.mul_one, hUU]
      ext x₁ x₂
      rw [Matrix.sum_apply, Matrix.one_apply]
      change ∑ y : Y, ∑ a₁ : d_p, ∑ a₂ : d_p,
        star (φ.vec a₁) * (Uᴴ * (M_p.mats y).mat * U) (a₁, x₁) (a₂, x₂) * φ.vec a₂ = _
      have hswap : (∑ y : Y, ∑ a₁ : d_p, ∑ a₂ : d_p,
          star (φ.vec a₁) * (Uᴴ * (M_p.mats y).mat * U) (a₁, x₁) (a₂, x₂) * φ.vec a₂) =
          ∑ a₁ : d_p, ∑ a₂ : d_p,
            star (φ.vec a₁) * (∑ y : Y, Uᴴ * (M_p.mats y).mat * U) (a₁, x₁) (a₂, x₂) * φ.vec a₂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      rw [hswap, hsumA]
      have hnorm : ∑ a : d_p, star (φ.vec a) * φ.vec a = (1 : ℂ) := by
        have h1 : ∑ a : d_p, Complex.normSq (φ.vec a) = 1 := φ.normalized
        have h3 : ∑ a : d_p, star (φ.vec a) * φ.vec a = ((∑ a : d_p, Complex.normSq (φ.vec a) : ℝ) : ℂ) := by
          push_cast; refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        rw [h3, h1, Complex.ofReal_one]
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, and_true]
        have hdiag : ∀ a₁ : d_p, (∑ a₂ : d_p, star (φ.vec a₁) * (if a₁ = a₂ then (1 : ℂ) else 0) * φ.vec a₂) =
            star (φ.vec a₁) * φ.vec a₁ := fun a₁ => by
          rw [Finset.sum_eq_single a₁]
          · simp
          · intro a₂ _ hne; simp [Ne.symm hne]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        simp_rw [hdiag]; exact hnorm
      · simp only [hx, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, and_false, mul_zero, zero_mul,
          Finset.sum_const_zero] }

lemma ancillaPOVM_measure {Y d_p : Type} [Fintype Y] [Fintype d_p] [DecidableEq d_p]
    (φ : Ket d_p) (U : Matrix (d_p × d) (d_p × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (d_p × d) ℂ)
    (M_p : POVM Y (d_p × d)) (ω : MState d) :
    (ancillaPOVM φ U hU M_p).measure ω =
      M_p.measure (mstateConj U hU (MState.pure φ ⊗ᴹ ω)) := by
  ext y
  change Complex.re (((ancillaPOVM φ U hU M_p).mats y).mat * ω.m).trace =
    Complex.re ((M_p.mats y).mat * (U * (MState.pure φ ⊗ᴹ ω).m * Uᴴ)).trace
  congr 1
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [← Matrix.mul_assoc]
  set A := Uᴴ * (M_p.mats y).mat * U
  change ∑ x₁ : d, ∑ x₂ : d, (∑ a₁ : d_p, ∑ a₂ : d_p, star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂) * ω.m x₂ x₁ =
    ∑ p₁ : d_p × d, ∑ p₂ : d_p × d, A p₁ p₂ * (MState.pure φ ⊗ᴹ ω).m p₂ p₁
  have hpure : ∀ (a₂ a₁ : d_p) (x₂ x₁ : d),
      (MState.pure φ ⊗ᴹ ω).m (a₂, x₂) (a₁, x₁) = φ.vec a₂ * star (φ.vec a₁) * ω.m x₂ x₁ := fun _ _ _ _ => rfl
  simp_rw [Fintype.sum_prod_type, hpure, Finset.sum_mul]
  calc ∑ x₁ : d, ∑ x₂ : d, ∑ a₁ : d_p, ∑ a₂ : d_p,
        star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂ * ω.m x₂ x₁
      = ∑ x₁ : d, ∑ a₁ : d_p, ∑ x₂ : d, ∑ a₂ : d_p,
          star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂ * ω.m x₂ x₁ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a₁ : d_p, ∑ x₁ : d, ∑ x₂ : d, ∑ a₂ : d_p,
          star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂ * ω.m x₂ x₁ :=
        Finset.sum_comm
    _ = ∑ a₁ : d_p, ∑ x₁ : d, ∑ a₂ : d_p, ∑ x₂ : d,
          star (φ.vec a₁) * A (a₁, x₁) (a₂, x₂) * φ.vec a₂ * ω.m x₂ x₁ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Exact 1-copy physical CountSketch `L`-slot POVM (`multiSlotPOVM`):**
    Uses `trajKraus` and `trajWeight` from `WUP.WeakMeasurement.CountSketch`; its Born-rule
    measurement law on every state `ω` equals `multiSlotLaw F R lam hk L ω` identically! -/
def multiSlotPOVM {M k : ℕ} (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (hk : 1 ≤ k) (L : ℕ) : POVM (Fin L → SlotOutcome M k) d :=
  let eff : (Fin L → SlotOutcome M k) → HermitianMat d ℂ := fun traj =>
    ⟨(trajWeight traj : ℂ) • ((trajKraus F R lam L traj)ᴴ * trajKraus F R lam L traj), by
      show ((trajWeight traj : ℂ) • ((trajKraus F R lam L traj)ᴴ * trajKraus F R lam L traj))ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]⟩
  { mats := eff
    nonneg := fun traj => by
      have hw : 0 ≤ trajWeight traj := by
        unfold trajWeight
        refine Finset.prod_nonneg fun t _ => ?_
        have hec : 0 ≤ extraCoinProb k (traj t).1 (traj t).2.2.1 (traj t).2.2.2 := by
          unfold extraCoinProb
          exact Finset.prod_nonneg fun i _ => extraCoinProb1_nonneg k _ _ _
        positivity
      rw [HermitianMat.zero_le_iff]
      have hK : ((trajKraus F R lam L traj)ᴴ * trajKraus F R lam L traj).PosSemidef :=
        Matrix.posSemidef_conjTranspose_mul_self _
      simpa [eff, Complex.real_smul] using hK.smul hw
    normalized := by
      apply Subtype.ext
      change (∑ traj, eff traj).mat = (1 : HermitianMat d ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      exact sum_trajKraus_complete F R lam hk L }

lemma multiSlotPOVM_measure {M k : ℕ} (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (hk : 1 ≤ k) (L : ℕ) (ω : MState d) :
    (multiSlotPOVM F R lam hk L).measure ω = multiSlotLaw F R lam hk L ω := by
  ext traj
  rw [multiSlotLaw_apply]
  change Complex.re (((trajWeight traj : ℂ) • ((trajKraus F R lam L traj)ᴴ * trajKraus F R lam L traj)) * ω.m).trace =
    trajWeight traj * (trajKraus F R lam L traj * ω.m * (trajKraus F R lam L traj)ᴴ).trace.re
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- Exact single-copy/two-copy ordinary multi-probe weak measurement POVM (`weakMeasPOVM`). -/
def weakMeasPOVM {M : ℕ} (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) :
    POVM (QubitVec M) d :=
  ancillaPOVM (ketPlusAll M) (unitaryEvol (weakMeasH F R u) 1) (unitaryEvol_unitary _ 1) (probeYPOVM M d)

lemma weakMeasPOVM_measure {M : ℕ} (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) :
    (weakMeasPOVM F R u).measure ω = (probeYPOVM M d).measure (weakMeasState F R u ω 1) :=
  ancillaPOVM_measure _ _ _ _ ω

/-- Convex mixture of a finite family of POVMs. -/
def convexMixPOVM {ι Y : Type} [Fintype ι] [Fintype Y]
    (q : ProbDistribution ι) (Λ : ι → POVM Y d) : POVM Y d where
  mats := fun y => ∑ x : ι, (q x : ℝ) • (Λ x).mats y
  nonneg := fun y => by
    have hsum : (0 : HermitianMat d ℂ) ≤ ∑ x : ι, (q x : ℝ) • (Λ x).mats y := by
      have h0 : (0 : HermitianMat d ℂ) = ∑ _x : ι, (0 : HermitianMat d ℂ) := by simp
      rw [h0]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
      exact (HermitianMat.zero_le_iff.mp ((Λ x).nonneg y)).smul (prob_nonneg q x)
    exact hsum
  normalized := by
    rw [Finset.sum_comm]
    have hterm : ∀ x : ι, ∑ y : Y, (q x : ℝ) • (Λ x).mats y = (q x : ℝ) • (1 : HermitianMat d ℂ) := fun x => by
      rw [← Finset.smul_sum, (Λ x).normalized]
    simp_rw [hterm, ← Finset.sum_smul, q.normalized, one_smul]

lemma convexMixPOVM_measure {ι Y : Type} [Fintype ι] [Fintype Y]
    (q : ProbDistribution ι) (Λ : ι → POVM Y d) (ω : MState d) (y : Y) :
    ((convexMixPOVM q Λ).measure ω y : ℝ) = ∑ x : ι, (q x : ℝ) * ((Λ x).measure ω y : ℝ) := by
  change ⟪∑ x : ι, (q x : ℝ) • (Λ x).mats y, ω.M⟫ = _
  rw [sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [real_inner_smul_left]; rfl

/-- Unitary pullback `U† M U` of a POVM `Λ` on `d`. -/
def unitaryPullbackPOVM {Y : Type} [Fintype Y]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (Λ : POVM Y d) : POVM Y d :=
  let eff : Y → HermitianMat d ℂ := fun y =>
    ⟨Uᴴ * (Λ.mats y).mat * U, by
      change (Uᴴ * (Λ.mats y).mat * U)ᴴ = Uᴴ * (Λ.mats y).mat * U
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (Λ.mats y).H, Matrix.mul_assoc]⟩
  { mats := eff
    nonneg := fun y => by
      rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(eff y).H, fun v => ?_⟩
      have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (HermitianMat.zero_le_iff.mp (Λ.nonneg y))).2 (U *ᵥ v)
      have heq : star (U *ᵥ v) ⬝ᵥ ((Λ.mats y).mat *ᵥ (U *ᵥ v)) = star v ⬝ᵥ ((eff y).mat *ᵥ v) := by
        change _ = star v ⬝ᵥ ((Uᴴ * (Λ.mats y).mat * U) *ᵥ v)
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rwa [heq] at hpsd
    normalized := by
      apply Subtype.ext
      change (∑ y : Y, eff y).mat = (1 : HermitianMat d ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      have hsum : ∑ y : Y, (Λ.mats y).mat = 1 := by
        have := congrArg HermitianMat.mat Λ.normalized
        rwa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at this
      have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
      calc ∑ y : Y, Uᴴ * (Λ.mats y).mat * U
          = (∑ y : Y, Uᴴ * (Λ.mats y).mat) * U := (Finset.sum_mul _ _ _).symm
        _ = (Uᴴ * ∑ y : Y, (Λ.mats y).mat) * U := by rw [Finset.mul_sum]
        _ = 1 := by rw [hsum, Matrix.mul_one, hUU] }

lemma unitaryPullbackPOVM_measure {Y : Type} [Fintype Y]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (Λ : POVM Y d) (ω : MState d) :
    (unitaryPullbackPOVM U hU Λ).measure ω = Λ.measure (mstateConj U hU ω) := by
  ext y
  change Complex.re ((Uᴴ * (Λ.mats y).mat * U) * ω.m).trace =
    Complex.re ((Λ.mats y).mat * (U * ω.m * Uᴴ)).trace
  congr 1
  rw [Matrix.mul_assoc (Uᴴ * (Λ.mats y).mat), Matrix.mul_assoc Uᴴ, Matrix.trace_mul_comm Uᴴ]
  simp only [Matrix.mul_assoc]

/-- Pullback of a 2-register POVM `Λ` on `d × d` through a continuous unitary integral `t ∈ [0, 1]`
    acting on the FIRST register (`U(t) ⊗ I`). -/
def leftUnitaryIntegralPOVM {Y : Type} [Fintype Y]
    (H : HermitianMat d ℂ) (Λ : POVM Y (d × d)) : POVM Y (d × d) :=
  let U : ℝ → Matrix (d × d) (d × d) ℂ := fun t => unitaryEvol H t ⊗ₖ (1 : Matrix d d ℂ)
  have hU_entry : ∀ a b : d × d, Continuous (fun t : ℝ => U t a b) := fun a b => by
    have h1 : Continuous (fun t : ℝ => unitaryEvol H t) := continuous_unitaryEvol H
    simp only [U, Matrix.kroneckerMap_apply]
    exact ((continuous_apply b.1).comp ((continuous_apply a.1).comp h1)).mul continuous_const
  have hconj_entry : ∀ (y : Y) (a b : d × d),
      Continuous (fun t : ℝ => ((U t)ᴴ * (Λ.mats y).mat * U t) a b) := fun y a b => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun c' _ =>
        ((continuous_star.comp (hU_entry c' a)).mul continuous_const)).mul (hU_entry c b)
  let eff : Y → HermitianMat (d × d) ℂ := fun y =>
    ⟨Matrix.of fun a b => ∫ t in (0 : ℝ)..1, ((U t)ᴴ * (Λ.mats y).mat * U t) a b, by
      show (Matrix.of fun a b => ∫ t in (0 : ℝ)..1, ((U t)ᴴ * (Λ.mats y).mat * U t) a b)ᴴ = _
      ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      have hconj : star (∫ t in (0 : ℝ)..1, ((U t)ᴴ * (Λ.mats y).mat * U t) b a) =
          ∫ t in (0 : ℝ)..1, star (((U t)ᴴ * (Λ.mats y).mat * U t) b a) :=
        (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm ((hconj_entry y b a).intervalIntegrable 0 1)).symm
      rw [hconj]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hH : ((U t)ᴴ * (Λ.mats y).mat * U t).IsHermitian := by
        change ((U t)ᴴ * (Λ.mats y).mat * U t)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (Λ.mats y).H, Matrix.mul_assoc]
      exact congrFun₂ hH a b⟩
  { mats := eff
    nonneg := fun y => by
      rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(eff y).H, fun v => ?_⟩
      have hint : ∀ a b, IntervalIntegrable (fun t => star (v a) * ((U t)ᴴ * (Λ.mats y).mat * U t) a b * v b)
          MeasureTheory.volume 0 1 := fun a b =>
        ((continuous_const.mul (hconj_entry y a b)).mul continuous_const).intervalIntegrable 0 1
      have hquad : star v ⬝ᵥ ((eff y).mat *ᵥ v) =
          ∫ t in (0 : ℝ)..1, star v ⬝ᵥ (((U t)ᴴ * (Λ.mats y).mat * U t) *ᵥ v) := by
        change ∑ a, star (v a) * ∑ b, (∫ t in (0 : ℝ)..1, ((U t)ᴴ * (Λ.mats y).mat * U t) a b) * v b = _
        have h1 : ∀ a, star (v a) * ∑ b, (∫ t in (0 : ℝ)..1, ((U t)ᴴ * (Λ.mats y).mat * U t) a b) * v b =
            ∫ t in (0 : ℝ)..1, ∑ b, star (v a) * ((U t)ᴴ * (Λ.mats y).mat * U t) a b * v b := fun a => by
          rw [intervalIntegral.integral_finsetSum (fun b _ => hint a b), Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]; ring
        have hint_a : ∀ a, IntervalIntegrable
            (fun t => ∑ b, star (v a) * ((U t)ᴴ * (Λ.mats y).mat * U t) a b * v b)
            MeasureTheory.volume 0 1 := fun a =>
          (continuous_finsetSum _ fun b _ => (continuous_const.mul (hconj_entry y a b)).mul continuous_const).intervalIntegrable 0 1
        simp_rw [h1]
        rw [← intervalIntegral.integral_finsetSum (fun a _ => hint_a a)]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hquad]
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ star v ⬝ᵥ (((U t)ᴴ * (Λ.mats y).mat * U t) *ᵥ v) := fun t _ => by
        have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
          (HermitianMat.zero_le_iff.mp (Λ.nonneg y))).2 (U t *ᵥ v)
        have heq : star (U t *ᵥ v) ⬝ᵥ ((Λ.mats y).mat *ᵥ (U t *ᵥ v)) =
            star v ⬝ᵥ (((U t)ᴴ * (Λ.mats y).mat * U t) *ᵥ v) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        rwa [heq] at hpsd
      have hint_quad : IntervalIntegrable (fun t => star v ⬝ᵥ (((U t)ᴴ * (Λ.mats y).mat * U t) *ᵥ v))
          MeasureTheory.volume 0 1 := by
        have hrew : (fun t => star v ⬝ᵥ (((U t)ᴴ * (Λ.mats y).mat * U t) *ᵥ v)) =
            fun t => ∑ a, ∑ b, star (v a) * ((U t)ᴴ * (Λ.mats y).mat * U t) a b * v b := funext fun t => by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hrew]
        exact (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          (continuous_const.mul (hconj_entry y a b)).mul continuous_const).intervalIntegrable 0 1
      have hre_nonneg : 0 ≤ (∫ t in (0 : ℝ)..1, star v ⬝ᵥ (((U t)ᴴ * (Λ.mats y).mat * U t) *ᵥ v)).re := by
        change 0 ≤ Complex.reCLM (∫ t in (0 : ℝ)..1, star v ⬝ᵥ (((U t)ᴴ * (Λ.mats y).mat * U t) *ᵥ v))
        rw [← Complex.reCLM.intervalIntegral_comp_comm hint_quad]
        refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
        exact (Complex.le_def.mp (hpt t ht)).1
      have him_zero : (∫ t in (0 : ℝ)..1, star v ⬝ᵥ (((U t)ᴴ * (Λ.mats y).mat * U t) *ᵥ v)).im = 0 := by
        change Complex.imCLM (∫ t in (0 : ℝ)..1, star v ⬝ᵥ (((U t)ᴴ * (Λ.mats y).mat * U t) *ᵥ v)) = 0
        rw [← Complex.imCLM.intervalIntegral_comp_comm hint_quad]
        have h0 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, Complex.imCLM (star v ⬝ᵥ (((U t)ᴴ * (Λ.mats y).mat * U t) *ᵥ v)) = 0 := by
          intro t ht
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
          exact (Complex.le_def.mp (hpt t ht')).2.symm
        rw [intervalIntegral.integral_congr h0]
        simp
      exact Complex.le_def.mpr ⟨hre_nonneg, him_zero.symm⟩
    normalized := by
      apply Subtype.ext
      change (∑ y : Y, eff y).mat = (1 : HermitianMat (d × d) ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      have hsum : ∑ y : Y, (Λ.mats y).mat = 1 := by
        have := congrArg HermitianMat.mat Λ.normalized
        rwa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at this
      ext a b
      rw [Matrix.sum_apply, Matrix.one_apply]
      change ∑ y : Y, ∫ t in (0 : ℝ)..1, ((U t)ᴴ * (Λ.mats y).mat * U t) a b = _
      rw [← intervalIntegral.integral_finsetSum (fun y _ => (hconj_entry y a b).intervalIntegrable 0 1)]
      have hpt : ∀ t : ℝ, ∑ y : Y, ((U t)ᴴ * (Λ.mats y).mat * U t) a b = (1 : Matrix (d × d) (d × d) ℂ) a b := fun t => by
        rw [← Matrix.sum_apply]
        have hUt : U t ∈ Matrix.unitaryGroup (d × d) ℂ :=
          kronecker_mem_unitary (unitaryEvol_unitary H t) (Matrix.mem_unitaryGroup_iff.mpr (by simp))
        have hUt' : (U t)ᴴ * U t = 1 := (Matrix.mem_unitaryGroup_iff').mp hUt
        have h1 : ∑ y : Y, (U t)ᴴ * (Λ.mats y).mat * U t = 1 := by
          calc ∑ y : Y, (U t)ᴴ * (Λ.mats y).mat * U t
              = (∑ y : Y, (U t)ᴴ * (Λ.mats y).mat) * U t := (Finset.sum_mul _ _ _).symm
            _ = ((U t)ᴴ * ∑ y : Y, (Λ.mats y).mat) * U t := by rw [Finset.mul_sum]
            _ = 1 := by rw [hsum, Matrix.mul_one, hUt']
        rw [h1]
      simp_rw [hpt, Matrix.one_apply, intervalIntegral.integral_const, sub_zero, one_smul] }

/-- Pullback of a 2-register POVM on `d × d` through a `reducedDataState F R u · 1` step on register 1. -/
def leftReducedStepPOVM {M : ℕ} {Y : Type} [Fintype Y]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) (Λ : POVM Y (d × d)) :
    POVM Y (d × d) :=
  convexMixPOVM (unifProb (α := QubitVec M)) fun z =>
    unitaryPullbackPOVM (unitaryEvol (branchH F R u z) 1 ⊗ₖ (1 : Matrix d d ℂ))
      (kronecker_mem_unitary (unitaryEvol_unitary _ 1) (Matrix.mem_unitaryGroup_iff.mpr (by simp))) Λ

/-- Pullback of a 2-register POVM on `d × d` through `replayState F R u` on register 1. -/
def leftReplayPOVM {M : ℕ} {Y : Type} [Fintype Y]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) (Λ : POVM Y (d × d)) :
    POVM Y (d × d) :=
  convexMixPOVM (unifProb (α := QubitVec M)) fun z =>
    leftUnitaryIntegralPOVM (branchH F R u z) Λ

/-- Pullback of a 2-register POVM on `d × d` through `slotReplayState F R lam · t` on register 1. -/
def leftSlotReplayPOVM {M : ℕ} {Y : Type} [Fintype Y]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ) (Λ : POVM Y (d × d)) :
    ℕ → POVM Y (d × d)
  | 0 => leftReplayPOVM F R lam Λ
  | t + 1 => leftReducedStepPOVM F R lam (leftSlotReplayPOVM F R lam Λ t)

/-- Pullback of a 2-register POVM on `d × d` through `multiSlotReplay F R lam L hL` on register 1. -/
def leftMultiSlotReplayPOVM {M : ℕ} {Y : Type} [Fintype Y]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (L : ℕ) (hL : 1 ≤ L) (Λ : POVM Y (d × d)) : POVM Y (d × d) :=
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  convexMixPOVM (unifProb (α := Fin L)) fun t => leftSlotReplayPOVM F R lam Λ t.val

private lemma continuous_mstateConj_entry {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ρ : MState d) (a b : d) :
    Continuous (fun t : ℝ => (mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ρ).m a b) := by
  have hU := continuous_unitaryEvol H
  have hUe : ∀ x y : d, Continuous (fun t : ℝ => unitaryEvol H t x y) :=
    fun x y => (continuous_apply y).comp ((continuous_apply x).comp hU)
  change Continuous (fun t : ℝ => (unitaryEvol H t * ρ.m * (unitaryEvol H t)ᴴ) a b)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact continuous_finsetSum _ fun c _ =>
    (continuous_finsetSum _ fun c' _ => (hUe a c').mul continuous_const).mul (continuous_star.comp (hUe b c))

lemma leftUnitaryIntegralPOVM_measure {Y : Type} [Fintype Y]
    (H : HermitianMat d ℂ) (Λ : POVM Y (d × d)) (ρ σ : MState d) (y : Y) :
    ((leftUnitaryIntegralPOVM H Λ).measure (ρ ⊗ᴹ σ) y : ℝ) =
      ∫ t in (0 : ℝ)..1, (Λ.measure ((mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ρ) ⊗ᴹ σ) y : ℝ) := by
  let U : ℝ → Matrix (d × d) (d × d) ℂ := fun t => unitaryEvol H t ⊗ₖ (1 : Matrix d d ℂ)
  have hU_entry : ∀ a b : d × d, Continuous (fun t : ℝ => U t a b) := fun a b => by
    have h1 : Continuous (fun t : ℝ => unitaryEvol H t) := continuous_unitaryEvol H
    simp only [U, Matrix.kroneckerMap_apply]
    exact ((continuous_apply b.1).comp ((continuous_apply a.1).comp h1)).mul continuous_const
  have hconj_entry : ∀ a b : d × d, Continuous (fun t : ℝ => ((U t)ᴴ * (Λ.mats y).mat * U t) a b) := fun a b => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun c' _ =>
        ((continuous_star.comp (hU_entry c' a)).mul continuous_const)).mul (hU_entry c b)
  have hint : ∀ a b, IntervalIntegrable (fun t => ((U t)ᴴ * (Λ.mats y).mat * U t) a b * (ρ ⊗ᴹ σ).m b a)
      MeasureTheory.volume 0 1 := fun a b =>
    ((hconj_entry a b).mul continuous_const).intervalIntegrable 0 1
  change Complex.re (((leftUnitaryIntegralPOVM H Λ).mats y).mat * (ρ ⊗ᴹ σ).m).trace = _
  have htr : (((leftUnitaryIntegralPOVM H Λ).mats y).mat * (ρ ⊗ᴹ σ).m).trace =
      ∫ t in (0 : ℝ)..1, ((Λ.mats y).mat * ((mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ρ) ⊗ᴹ σ).m).trace := by
    change ∑ a, ∑ b, (∫ t in (0 : ℝ)..1, ((U t)ᴴ * (Λ.mats y).mat * U t) a b) * (ρ ⊗ᴹ σ).m b a = _
    have h1 : ∀ a, ∑ b, (∫ t in (0 : ℝ)..1, ((U t)ᴴ * (Λ.mats y).mat * U t) a b) * (ρ ⊗ᴹ σ).m b a =
        ∫ t in (0 : ℝ)..1, ∑ b, ((U t)ᴴ * (Λ.mats y).mat * U t) a b * (ρ ⊗ᴹ σ).m b a := fun a => by
      rw [intervalIntegral.integral_finsetSum (fun b _ => hint a b)]
      refine Finset.sum_congr rfl fun b _ => (intervalIntegral.integral_mul_const _ _).symm
    have hint_a : ∀ a, IntervalIntegrable
        (fun t => ∑ b, ((U t)ᴴ * (Λ.mats y).mat * U t) a b * (ρ ⊗ᴹ σ).m b a)
        MeasureTheory.volume 0 1 := fun a =>
      (continuous_finsetSum _ fun b _ => (hconj_entry a b).mul continuous_const).intervalIntegrable 0 1
    simp_rw [h1]
    rw [← intervalIntegral.integral_finsetSum (fun a _ => hint_a a)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hconj : ((mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ρ) ⊗ᴹ σ).m =
        U t * (ρ ⊗ᴹ σ).m * (U t)ᴴ := by
      change (unitaryEvol H t * ρ.m * (unitaryEvol H t)ᴴ) ⊗ₖ σ.m =
        (unitaryEvol H t ⊗ₖ (1 : Matrix d d ℂ)) * (ρ.m ⊗ₖ σ.m) * (unitaryEvol H t ⊗ₖ (1 : Matrix d d ℂ))ᴴ
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    change (((U t)ᴴ * (Λ.mats y).mat * U t) * (ρ ⊗ᴹ σ).m).trace = _
    rw [hconj, Matrix.mul_assoc (U t)ᴴ, Matrix.mul_assoc (U t)ᴴ, Matrix.trace_mul_comm (U t)ᴴ]
    simp only [Matrix.mul_assoc]
  rw [htr]
  change Complex.reCLM (∫ t in (0 : ℝ)..1, ((Λ.mats y).mat *
    ((mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ρ) ⊗ᴹ σ).m).trace) = _
  rw [← Complex.reCLM.intervalIntegral_comp_comm]
  · rfl
  · have hcont : Continuous (fun t => ((Λ.mats y).mat *
        ((mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ρ) ⊗ᴹ σ).m).trace) := by
      refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun c' _ => ?_
      refine continuous_const.mul ?_
      change Continuous (fun t => (mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ρ).m c'.1 c.1 * σ.m c'.2 c.2)
      exact (continuous_mstateConj_entry H ρ c'.1 c.1).mul continuous_const
    exact hcont.intervalIntegrable 0 1

lemma leftReducedStepPOVM_measure {M : ℕ} {Y : Type} [Fintype Y]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (Λ : POVM Y (d × d)) (ρ σ : MState d) :
    (leftReducedStepPOVM F R u Λ).measure (ρ ⊗ᴹ σ) =
      Λ.measure ((reducedDataState F R u ρ 1) ⊗ᴹ σ) := by
  ext y
  rw [leftReducedStepPOVM, convexMixPOVM_measure]
  have hterm : ∀ z : QubitVec M,
      ((unitaryPullbackPOVM (unitaryEvol (branchH F R u z) 1 ⊗ₖ (1 : Matrix d d ℂ))
        (kronecker_mem_unitary (unitaryEvol_unitary _ 1) (Matrix.mem_unitaryGroup_iff.mpr (by simp))) Λ).measure
        (ρ ⊗ᴹ σ) y : ℝ) =
      (Λ.measure ((mstateConj (unitaryEvol (branchH F R u z) 1) (unitaryEvol_unitary _ 1) ρ) ⊗ᴹ σ) y : ℝ) := fun z => by
    rw [unitaryPullbackPOVM_measure]
    have hst : mstateConj (unitaryEvol (branchH F R u z) 1 ⊗ₖ (1 : Matrix d d ℂ))
        (kronecker_mem_unitary (unitaryEvol_unitary _ 1) (Matrix.mem_unitaryGroup_iff.mpr (by simp))) (ρ ⊗ᴹ σ) =
        (mstateConj (unitaryEvol (branchH F R u z) 1) (unitaryEvol_unitary _ 1) ρ) ⊗ᴹ σ := by
      apply MState.ext_m
      change (unitaryEvol (branchH F R u z) 1 ⊗ₖ (1 : Matrix d d ℂ)) * (ρ.m ⊗ₖ σ.m) *
          (unitaryEvol (branchH F R u z) 1 ⊗ₖ (1 : Matrix d d ℂ))ᴴ =
        (unitaryEvol (branchH F R u z) 1 * ρ.m * (unitaryEvol (branchH F R u z) 1)ᴴ) ⊗ₖ σ.m
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hst]
  simp_rw [hterm]
  have hred := reducedDataState_eq_avg F R u ρ 1
  change ∑ z : QubitVec M, (unifProb z : ℝ) * Complex.re ((Λ.mats y).mat *
      ((mstateConj (unitaryEvol (branchH F R u z) 1) (unitaryEvol_unitary _ 1) ρ) ⊗ᴹ σ).m).trace =
    Complex.re ((Λ.mats y).mat * ((reducedDataState F R u ρ 1) ⊗ᴹ σ).m).trace
  have hmat : ((reducedDataState F R u ρ 1) ⊗ᴹ σ).m =
      ∑ z : QubitVec M, ((unifProb z : ℝ) : ℂ) •
        ((mstateConj (unitaryEvol (branchH F R u z) 1) (unitaryEvol_unitary _ 1) ρ) ⊗ᴹ σ).m := by
    have hcard : (Fintype.card (QubitVec M) : ℝ) = (2 : ℝ) ^ M := by
      simp [Fintype.card_fin]
    have hunif : ∀ z : QubitVec M, (unifProb z : ℝ) = ((2 : ℝ) ^ M)⁻¹ := fun z => by
      change (Fintype.card (QubitVec M) : ℝ)⁻¹ = _; rw [hcard]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change (reducedDataState F R u ρ 1).m a₁ a₂ * σ.m b₁ b₂ =
      (∑ z : QubitVec M, ((unifProb z : ℝ) : ℂ) •
        ((mstateConj (unitaryEvol (branchH F R u z) 1) (unitaryEvol_unitary _ 1) ρ).m ⊗ₖ σ.m)) (a₁, b₁) (a₂, b₂)
    rw [hred]
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hunif,
      one_div, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hmc : (mstateConj (unitaryEvol (branchH F R u z) 1) (unitaryEvol_unitary _ 1) ρ).m a₁ a₂ =
        (unitaryEvol (branchH F R u z) 1 * ρ.m * (unitaryEvol (branchH F R u z) 1)ᴴ) a₁ a₂ := rfl
    rw [hmc]; ring
  rw [hmat, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

lemma leftReplayPOVM_measure {M : ℕ} {Y : Type} [Fintype Y]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (Λ : POVM Y (d × d)) (ρ σ : MState d) :
    (leftReplayPOVM F R u Λ).measure (ρ ⊗ᴹ σ) =
      Λ.measure ((replayState F R u ρ) ⊗ᴹ σ) := by
  ext y
  rw [leftReplayPOVM, convexMixPOVM_measure]
  simp_rw [leftUnitaryIntegralPOVM_measure]
  have hcard : (Fintype.card (QubitVec M) : ℝ) = (2 : ℝ) ^ M := by
    simp [Fintype.card_fin]
  have hunif : ∀ z : QubitVec M, (unifProb z : ℝ) = ((2 : ℝ) ^ M)⁻¹ := fun z => by
    change (Fintype.card (QubitVec M) : ℝ)⁻¹ = _; rw [hcard]
  have hmat : ∀ a b : d × d, ((replayState F R u ρ) ⊗ᴹ σ).m a b =
      ∫ t in (0 : ℝ)..1, ((reducedDataState F R u ρ t) ⊗ᴹ σ).m a b := fun a b => by
    change (∫ t in (0 : ℝ)..1, (reducedDataState F R u ρ t).m a.1 b.1) * σ.m a.2 b.2 =
      ∫ t in (0 : ℝ)..1, (reducedDataState F R u ρ t).m a.1 b.1 * σ.m a.2 b.2
    rw [intervalIntegral.integral_mul_const]
  have hcont_z : ∀ z : QubitVec M, Continuous (fun t : ℝ =>
      (Λ.measure ((mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ) ⊗ᴹ σ) y : ℝ)) := by
    intro z
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_)
    refine continuous_const.mul ?_
    change Continuous (fun t => (mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ).m b.1 a.1 * σ.m b.2 a.2)
    exact (continuous_mstateConj_entry (branchH F R u z) ρ b.1 a.1).mul continuous_const
  have hconst_mul : ∀ z : QubitVec M, (unifProb z : ℝ) *
      (∫ t in (0 : ℝ)..1, (Λ.measure ((mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ) ⊗ᴹ σ) y : ℝ)) =
      ∫ t in (0 : ℝ)..1, (unifProb z : ℝ) *
        (Λ.measure ((mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ) ⊗ᴹ σ) y : ℝ) := fun z =>
    (intervalIntegral.integral_const_mul _ _).symm
  have hint_z : ∀ z : QubitVec M, IntervalIntegrable
      (fun t => (unifProb z : ℝ) *
        (Λ.measure ((mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ) ⊗ᴹ σ) y : ℝ))
      MeasureTheory.volume 0 1 := fun z => (continuous_const.mul (hcont_z z)).intervalIntegrable 0 1
  simp_rw [hconst_mul]
  rw [← intervalIntegral.integral_finsetSum (fun z _ => hint_z z)]
  have hpt : ∀ t : ℝ, ∑ z : QubitVec M, (unifProb z : ℝ) *
      (Λ.measure ((mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ) ⊗ᴹ σ) y : ℝ) =
      (Λ.measure ((reducedDataState F R u ρ t) ⊗ᴹ σ) y : ℝ) := fun t => by
    have hred := reducedDataState_eq_avg F R u ρ t
    have hmt : ((reducedDataState F R u ρ t) ⊗ᴹ σ).m =
        ∑ z : QubitVec M, ((unifProb z : ℝ) : ℂ) •
          ((mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ) ⊗ᴹ σ).m := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      change (reducedDataState F R u ρ t).m a₁ a₂ * σ.m b₁ b₂ =
        (∑ z : QubitVec M, ((unifProb z : ℝ) : ℂ) •
          ((mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ).m ⊗ₖ σ.m)) (a₁, b₁) (a₂, b₂)
      rw [hred]
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hunif,
        one_div, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hmc : (mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ).m a₁ a₂ =
          (unitaryEvol (branchH F R u z) t * ρ.m * (unitaryEvol (branchH F R u z) t)ᴴ) a₁ a₂ := rfl
      rw [hmc]; ring
    change _ = Complex.re ((Λ.mats y).mat * ((reducedDataState F R u ρ t) ⊗ᴹ σ).m).trace
    rw [hmt, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; rfl
  simp_rw [hpt]
  change ∫ t in (0 : ℝ)..1, Complex.reCLM ((Λ.mats y).mat * ((reducedDataState F R u ρ t) ⊗ᴹ σ).m).trace =
    Complex.reCLM ((Λ.mats y).mat * ((replayState F R u ρ) ⊗ᴹ σ).m).trace
  have hcont_r : ∀ a b, Continuous (fun t : ℝ => ((reducedDataState F R u ρ t) ⊗ᴹ σ).m a b) := fun a b => by
    have h1 : ∀ t, ((reducedDataState F R u ρ t) ⊗ᴹ σ).m a b =
        ∑ z : QubitVec M, ((unifProb z : ℝ) : ℂ) *
          ((mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ) ⊗ᴹ σ).m a b := fun t => by
      have hred := reducedDataState_eq_avg F R u ρ t
      change (reducedDataState F R u ρ t).m a.1 b.1 * σ.m a.2 b.2 =
        ∑ z : QubitVec M, ((unifProb z : ℝ) : ℂ) *
          ((mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ).m a.1 b.1 * σ.m a.2 b.2)
      rw [hred]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hunif,
        one_div, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hmc : (mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ).m a.1 b.1 =
          (unitaryEvol (branchH F R u z) t * ρ.m * (unitaryEvol (branchH F R u z) t)ᴴ) a.1 b.1 := rfl
      rw [hmc]; ring
    simp_rw [h1]
    refine continuous_finsetSum _ fun z _ => continuous_const.mul ?_
    change Continuous (fun t => (mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ).m a.1 b.1 * σ.m a.2 b.2)
    exact (continuous_mstateConj_entry (branchH F R u z) ρ a.1 b.1).mul continuous_const
  have hint_tr : IntervalIntegrable
      (fun t => ((Λ.mats y).mat * ((reducedDataState F R u ρ t) ⊗ᴹ σ).m).trace)
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul (hcont_r b a)
  rw [Complex.reCLM.intervalIntegral_comp_comm hint_tr]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hmat]
  have hint_ab : ∀ a b, IntervalIntegrable
      (fun t => (Λ.mats y).mat a b * ((reducedDataState F R u ρ t) ⊗ᴹ σ).m b a)
      MeasureTheory.volume 0 1 := fun a b =>
    (continuous_const.mul (hcont_r b a)).intervalIntegrable 0 1
  have hint_a : ∀ a, IntervalIntegrable
      (fun t => ∑ b, (Λ.mats y).mat a b * ((reducedDataState F R u ρ t) ⊗ᴹ σ).m b a)
      MeasureTheory.volume 0 1 := fun a =>
    (continuous_finsetSum _ fun b _ => continuous_const.mul (hcont_r b a)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum (fun a _ => hint_a a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun b _ => hint_ab a b)]
  refine Finset.sum_congr rfl fun b _ => intervalIntegral.integral_const_mul _ _

lemma leftSlotReplayPOVM_measure {M : ℕ} {Y : Type} [Fintype Y]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (Λ : POVM Y (d × d)) (σ : MState d) :
    ∀ (t : ℕ) (ρ : MState d),
      (leftSlotReplayPOVM F R lam Λ t).measure (ρ ⊗ᴹ σ) =
        Λ.measure ((slotReplayState F R lam ρ t) ⊗ᴹ σ)
  | 0, ρ => leftReplayPOVM_measure F R lam Λ ρ σ
  | t + 1, ρ => by
      rw [leftSlotReplayPOVM, leftReducedStepPOVM_measure,
        leftSlotReplayPOVM_measure F R lam Λ σ t (reducedDataState F R lam ρ 1)]
      -- Note: `slotInputState F R lam (reducedDataState F R lam ρ 1) t = slotInputState F R lam ρ (t + 1)`
      have hshift : ∀ s (ω : MState d),
          slotInputState F R lam (reducedDataState F R lam ω 1) s = slotInputState F R lam ω (s + 1) := by
        intro s
        induction s with
        | zero => intro ω; rfl
        | succ s ih => intro ω; simp only [slotInputState, ih]
      simp only [slotReplayState, hshift]

lemma leftMultiSlotReplayPOVM_measure {M : ℕ} {Y : Type} [Fintype Y]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (L : ℕ) (hL : 1 ≤ L) (Λ : POVM Y (d × d)) (ρ σ : MState d) :
    (leftMultiSlotReplayPOVM F R lam L hL Λ).measure (ρ ⊗ᴹ σ) =
      Λ.measure ((multiSlotReplay F R lam L hL ρ) ⊗ᴹ σ) := by
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  ext y
  rw [leftMultiSlotReplayPOVM, convexMixPOVM_measure]
  simp_rw [leftSlotReplayPOVM_measure]
  change ∑ t : Fin L, (unifProb t : ℝ) * Complex.re ((Λ.mats y).mat * ((slotReplayState F R lam ρ t.val) ⊗ᴹ σ).m).trace =
    Complex.re ((Λ.mats y).mat * ((multiSlotReplay F R lam L hL ρ) ⊗ᴹ σ).m).trace
  have hmat : ((multiSlotReplay F R lam L hL ρ) ⊗ᴹ σ).m =
      ∑ t : Fin L, ((unifProb t : ℝ) : ℂ) • ((slotReplayState F R lam ρ t.val) ⊗ᴹ σ).m := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change (multiSlotReplay F R lam L hL ρ).m a₁ a₂ * σ.m b₁ b₂ =
      (∑ t : Fin L, ((unifProb t : ℝ) : ℂ) • ((slotReplayState F R lam ρ t.val).m ⊗ₖ σ.m)) (a₁, b₁) (a₂, b₂)
    rw [multiSlotReplay, mixMState_mat]
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hmat, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- **Unified classical description of a saved CountSketch circuit mixture (`PauliSavedCircuit`):**
    Captures BOTH cold-start (`nMix = 1`, `fields 0 = 0`) and post-attempt (`nMix = s`, `π`-weighted
    fields `F_j`) groups in a single state-independent data structure! -/
structure PauliSavedCircuit (n m : ℕ) where
  P_pos : Fin m → PauliString n
  u : ℝ
  hu : 0 < u
  k : ℕ
  hk : 1 ≤ k
  L : ℕ
  hL : 1 ≤ L
  nMix : ℕ
  hnMix : 0 < nMix
  weights : ProbDistribution (Fin nMix)
  fields : Fin nMix → HermitianMat (QubitVec n) ℂ

namespace PauliSavedCircuit

/-- Slot strength `lam = 2 u / √L`. -/
def lam {n m : ℕ} (C : PauliSavedCircuit n m) : ℝ := 2 * C.u / Real.sqrt (C.L : ℝ)

/-- Test operators `R_i = singleTestOp (P_pos i) = (1/2) P_i`. -/
def tests {n m : ℕ} (C : PauliSavedCircuit n m) : Fin m → HermitianMat (QubitVec n) ℂ :=
  fun i => singleTestOp (C.P_pos i)

/-- Replay mixture `σ_mix(ρ) = ∑_j w_j multiSlotReplay(F_j, R, lam, L, ρ)`. -/
def replayState {n m : ℕ} (C : PauliSavedCircuit n m) (ρ : MState (QubitVec n)) : MState (QubitVec n) :=
  mixMState C.weights fun j => multiSlotReplay (C.fields j) C.tests C.lam C.L C.hL ρ

/-- Single-copy physical readout protocol (`1` copy of `ρ`, `4 k + n` live qubits). -/
def readoutProto {n m : ℕ} (C : PauliSavedCircuit n m) :
    AdaptiveBatchProtocol (QubitVec n) (Fin C.L → SlotOutcome m C.k) 2 :=
  let : Nonempty (Fin (4 * C.k)) := ⟨⟨0, by have := C.hk; omega⟩⟩
  protoBind (protoConstRand C.hnMix C.weights) fun j =>
    singleCopyStep (multiSlotPOVM (C.fields j) C.tests C.lam C.hk C.L)

lemma readoutProto_copies {n m : ℕ} (C : PauliSavedCircuit n m)
    (τ : AdaptiveBatchProtocol.Transcript C.readoutProto) :
    AdaptiveBatchProtocol.transcriptCopies τ = 1 := by
  let : Nonempty (Fin (4 * C.k)) := ⟨⟨0, by have := C.hk; omega⟩⟩
  unfold readoutProto at τ ⊢
  rw [protoBind_transcriptCopies, protoConstRand_copies, Nat.zero_add]
  exact singleCopyStep_copies _ _

open Classical in
lemma readoutProto_outputLaw {n m : ℕ} (C : PauliSavedCircuit n m) (ρ : MState (QubitVec n)) :
    AdaptiveBatchProtocol.outputLaw C.readoutProto (AdaptiveBatchProtocol.iidSupply ρ) =
      probMap Prod.snd (probBind C.weights fun j => multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ) := by
  let : Nonempty (Fin (4 * C.k)) := ⟨⟨0, by have := C.hk; omega⟩⟩
  ext traj
  have h1 : (AdaptiveBatchProtocol.outputLaw C.readoutProto (AdaptiveBatchProtocol.iidSupply ρ) traj : ℝ) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw C.readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ = traj) := by
    simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent]
  rw [h1, readoutProto, protoBind_probEvent_out (E := fun y => y = traj)]
  have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (protoConstRand (d := QubitVec n) (B := 2) C.hnMix C.weights),
      probEvent (AdaptiveBatchProtocol.transcriptLaw
          (singleCopyStep (multiSlotPOVM (C.fields (AdaptiveBatchProtocol.transcriptOut τ₁)) C.tests C.lam C.hk C.L))
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ₂ => AdaptiveBatchProtocol.transcriptOut τ₂ = traj) =
      (multiSlotLaw (C.fields (AdaptiveBatchProtocol.transcriptOut τ₁)) C.tests C.lam C.hk C.L ρ traj : ℝ) := by
    intro τ₁
    have hlaw := singleCopyStep_outputLaw
      (multiSlotPOVM (C.fields (AdaptiveBatchProtocol.transcriptOut τ₁)) C.tests C.lam C.hk C.L) ρ
    rw [multiSlotPOVM_measure] at hlaw
    have he := congrArg (fun d => (d traj : ℝ)) hlaw
    simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent] using he
  simp_rw [hinner]
  rw [probMap_apply]
  have hsum : probExpect (AdaptiveBatchProtocol.transcriptLaw
        (protoConstRand (d := QubitVec n) (B := 2) C.hnMix C.weights) (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ₁ => (multiSlotLaw (C.fields (AdaptiveBatchProtocol.transcriptOut τ₁)) C.tests C.lam C.hk C.L ρ traj : ℝ)) =
      ∑ j : Fin C.nMix, (C.weights j : ℝ) * (multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ traj : ℝ) := by
    unfold probExpect
    change ∑ x : Σ _ : Fin C.nMix, PUnit,
        (((constPOVM (d := QubitVec n) C.weights).measure (AdaptiveBatchProtocol.iidSupply ρ 0 (Nat.zero_le 2)) x.1 : ℝ) *
          (ProbDistribution.constant PUnit.unit x.2 : ℝ)) *
        (multiSlotLaw (C.fields x.1) C.tests C.lam C.hk C.L ρ traj : ℝ) = _
    rw [constPOVM_measure, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_unique, probConst_self, mul_one]
  rw [hsum, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single traj]
  · simp [probBind_apply]
  · intro t _ ht; simp [ht]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Two-copy physical Bell comparison protocol comparing `C.replayState ρ` against fresh `ρ` (`2` copies). -/
def bellComparePOVM {n m : ℕ} (C : PauliSavedCircuit n m) :
    POVM (Fin n → Qubit × Qubit) (QubitVec n × QubitVec n) :=
  convexMixPOVM C.weights fun j =>
    leftMultiSlotReplayPOVM (C.fields j) C.tests C.lam C.L C.hL (bellPOVM n)

def bellCompareProto {n m : ℕ} (C : PauliSavedCircuit n m) :
    AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  twoCopyStep C.bellComparePOVM

lemma bellCompareProto_copies {n m : ℕ} (C : PauliSavedCircuit n m)
    (τ : AdaptiveBatchProtocol.Transcript C.bellCompareProto) :
    AdaptiveBatchProtocol.transcriptCopies τ = 2 :=
  twoCopyStep_copies _ τ

lemma bellCompareProto_outputLaw {n m : ℕ} (C : PauliSavedCircuit n m) (ρ : MState (QubitVec n)) :
    AdaptiveBatchProtocol.outputLaw C.bellCompareProto (AdaptiveBatchProtocol.iidSupply ρ) =
      (bellPOVM n).measure (C.replayState ρ ⊗ᴹ ρ) := by
  rw [bellCompareProto, twoCopyStep_outputLaw]
  ext o
  rw [bellComparePOVM, convexMixPOVM_measure]
  simp_rw [leftMultiSlotReplayPOVM_measure]
  change ∑ j : Fin C.nMix, (C.weights j : ℝ) *
      Complex.re (((bellPOVM n).mats o).mat * ((multiSlotReplay (C.fields j) C.tests C.lam C.L C.hL ρ) ⊗ᴹ ρ).m).trace =
    Complex.re (((bellPOVM n).mats o).mat * ((C.replayState ρ) ⊗ᴹ ρ).m).trace
  have hmat : ((C.replayState ρ) ⊗ᴹ ρ).m =
      ∑ j : Fin C.nMix, ((C.weights j : ℝ) : ℂ) • ((multiSlotReplay (C.fields j) C.tests C.lam C.L C.hL ρ) ⊗ᴹ ρ).m := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change (C.replayState ρ).m a₁ a₂ * ρ.m b₁ b₂ =
      (∑ j : Fin C.nMix, ((C.weights j : ℝ) : ℂ) • ((multiSlotReplay (C.fields j) C.tests C.lam C.L C.hL ρ).m ⊗ₖ ρ.m)) (a₁, b₁) (a₂, b₂)
    rw [PauliSavedCircuit.replayState, mixMState_mat]
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmat, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

end PauliSavedCircuit

/-- Structural TV approximation relation between two `AdaptiveBatchProtocol` trees of identical
    classical branching shape, tracking exact uniform worst-case TV budget `ε`. -/
inductive ProtoTVApprox {Out : Type} {B : ℕ} :
    AdaptiveBatchProtocol d Out B → AdaptiveBatchProtocol d Out B → ℝ → Prop where
  | halt (out : Out) {ε : ℝ} (hε : 0 ≤ ε) : ProtoTVApprox (.halt out) (.halt out) ε
  | step (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
      (Λ₁ Λ₂ : POVM (Fin m) (Fin k → d))
      (next₁ next₂ : Fin m → AdaptiveBatchProtocol d Out B)
      {α β : ℝ}
      (hΛ : ∀ σ : MState (Fin k → d), tvDist (Λ₁.measure σ) (Λ₂.measure σ) ≤ α)
      (hnext : ∀ y : Fin m, ProtoTVApprox (next₁ y) (next₂ y) β) :
      ProtoTVApprox (.step k hk m hm Λ₁ next₁) (.step k hk m hm Λ₂ next₂) (α + β)

/-- **Adaptive protocol TV telescoping (`adaptive_proto_tv_le`):**
    If `ProtoTVApprox P₁ P₂ ε` holds, then for EVERY state `ρ` and EVERY output predicate `E`,
    the event probability under `P₁` differs from `P₂` by at most `ε`! -/
theorem adaptive_proto_tv_le {Out : Type} {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} {ε : ℝ}
    (h : ProtoTVApprox P₁ P₂ ε) (sup : AdaptiveBatchProtocol.BatchSupply d B) (E : Out → Prop) [DecidablePred E] :
    |probEvent (AdaptiveBatchProtocol.transcriptLaw P₁ sup) (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) -
     probEvent (AdaptiveBatchProtocol.transcriptLaw P₂ sup) (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ))| ≤ ε := by
  induction h with
  | halt out hε =>
      simp [hε]
  | step k hk m hm Λ₁ Λ₂ next₁ next₂ hΛ hnext ih =>
      set p₁ := Λ₁.measure (sup k hk)
      set p₂ := Λ₂.measure (sup k hk)
      set f₁ : Fin m → ℝ := fun y =>
        probEvent (AdaptiveBatchProtocol.transcriptLaw (next₁ y) sup)
          (fun t => E (AdaptiveBatchProtocol.transcriptOut t))
      set f₂ : Fin m → ℝ := fun y =>
        probEvent (AdaptiveBatchProtocol.transcriptLaw (next₂ y) sup)
          (fun t => E (AdaptiveBatchProtocol.transcriptOut t))
      have hprob₁ : probEvent (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ₁ next₁) sup)
            (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) = ∑ y : Fin m, (p₁ y : ℝ) * f₁ y := by
        simp only [probEvent, AdaptiveBatchProtocol.transcriptLaw, Finset.sum_filter]
        rw [AdaptiveBatchProtocol.sum_transcript_step]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [f₁, probEvent, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        change (if E (AdaptiveBatchProtocol.transcriptOut t) then (p₁ y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next₁ y) sup t : ℝ) else 0) =
          (p₁ y : ℝ) * (if E (AdaptiveBatchProtocol.transcriptOut t) then (AdaptiveBatchProtocol.transcriptLaw (next₁ y) sup t : ℝ) else 0)
        split_ifs <;> ring
      have hprob₂ : probEvent (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ₂ next₂) sup)
            (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) = ∑ y : Fin m, (p₂ y : ℝ) * f₂ y := by
        simp only [probEvent, AdaptiveBatchProtocol.transcriptLaw, Finset.sum_filter]
        rw [AdaptiveBatchProtocol.sum_transcript_step]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [f₂, probEvent, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        change (if E (AdaptiveBatchProtocol.transcriptOut t) then (p₂ y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next₂ y) sup t : ℝ) else 0) =
          (p₂ y : ℝ) * (if E (AdaptiveBatchProtocol.transcriptOut t) then (AdaptiveBatchProtocol.transcriptLaw (next₂ y) sup t : ℝ) else 0)
        split_ifs <;> ring
      rw [hprob₁, hprob₂]
      have hsplit : (∑ y : Fin m, (p₁ y : ℝ) * f₁ y) - (∑ y : Fin m, (p₂ y : ℝ) * f₂ y) =
          (∑ y : Fin m, ((p₁ y : ℝ) - (p₂ y : ℝ)) * f₂ y) +
          (∑ y : Fin m, (p₁ y : ℝ) * (f₁ y - f₂ y)) := by
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsplit]
      have hf₂_bounds : ∀ y : Fin m, 0 ≤ f₂ y ∧ f₂ y ≤ 1 := fun y =>
        ⟨probEvent_nonneg _ _, probEvent_le_one _ _⟩
      have hterm1 : |∑ y : Fin m, ((p₁ y : ℝ) - (p₂ y : ℝ)) * f₂ y| ≤ tvDist p₁ p₂ := by
        -- Standard `|∑ (p₁ - p₂) f| ≤ tvDist p₁ p₂` for `f ∈ [0, 1]` via `f - 1/2 ∈ [-1/2, 1/2]`
        have hzero : ∑ y : Fin m, ((p₁ y : ℝ) - (p₂ y : ℝ)) * (1 / 2 : ℝ) = 0 := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, p₁.normalized, p₂.normalized, sub_self, zero_mul]
        have hrew : ∑ y : Fin m, ((p₁ y : ℝ) - (p₂ y : ℝ)) * f₂ y =
            ∑ y : Fin m, ((p₁ y : ℝ) - (p₂ y : ℝ)) * (f₂ y - 1 / 2) := by
          have : (∑ y : Fin m, ((p₁ y : ℝ) - (p₂ y : ℝ)) * f₂ y) -
              (∑ y : Fin m, ((p₁ y : ℝ) - (p₂ y : ℝ)) * (1 / 2 : ℝ)) =
              ∑ y : Fin m, ((p₁ y : ℝ) - (p₂ y : ℝ)) * (f₂ y - 1 / 2) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
          linarith
        rw [hrew]
        calc |∑ y : Fin m, ((p₁ y : ℝ) - (p₂ y : ℝ)) * (f₂ y - 1 / 2)|
            ≤ ∑ y : Fin m, |((p₁ y : ℝ) - (p₂ y : ℝ)) * (f₂ y - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ y : Fin m, |(p₁ y : ℝ) - (p₂ y : ℝ)| * (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [abs_le]; constructor <;> linarith [(hf₂_bounds y).1, (hf₂_bounds y).2]
          _ = tvDist p₁ p₂ := by unfold tvDist; rw [← Finset.sum_mul]; ring
      have hterm2 : |∑ y : Fin m, (p₁ y : ℝ) * (f₁ y - f₂ y)| ≤ ∑ y : Fin m, (p₁ y : ℝ) * |f₁ y - f₂ y| := by
        calc |∑ y : Fin m, (p₁ y : ℝ) * (f₁ y - f₂ y)|
            ≤ ∑ y : Fin m, |(p₁ y : ℝ) * (f₁ y - f₂ y)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ y : Fin m, (p₁ y : ℝ) * |f₁ y - f₂ y| :=
              Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (prob_nonneg p₁ y)]
      have hterm2' := hterm2.trans ((Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (ih y) (prob_nonneg p₁ y)).trans_eq
        (by rw [← Finset.sum_mul, p₁.normalized, one_mul]))
      calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
        _ ≤ tvDist p₁ p₂ + _ := add_le_add hterm1 hterm2'
        _ ≤ _ := add_le_add (hΛ (sup k hk)) le_rfl

lemma protoMap_transcriptOut {α β : Type} {B : ℕ} (g : α → β) (P : AdaptiveBatchProtocol d α B)
    (τ : AdaptiveBatchProtocol.Transcript (protoMap g P)) :
    AdaptiveBatchProtocol.transcriptOut τ =
      g (AdaptiveBatchProtocol.transcriptOut (protoBindTranscriptEquiv P (fun a => .halt (g a)) τ).1) := by
  unfold protoMap at τ ⊢
  rw [protoBind_transcriptOut]; rfl

lemma protoMap_transcriptOut_exists {α β : Type} {B : ℕ}
    (g : α → β) (P : AdaptiveBatchProtocol d α B)
    (τ : AdaptiveBatchProtocol.Transcript (protoMap g P)) :
    ∃ τ₁ : AdaptiveBatchProtocol.Transcript P,
      AdaptiveBatchProtocol.transcriptOut τ = g (AdaptiveBatchProtocol.transcriptOut τ₁) :=
  ⟨(protoBindTranscriptEquiv P (fun a => .halt (g a)) τ).1, protoMap_transcriptOut g P τ⟩

lemma probEvent_eq_of_proto_eq {Out : Type} {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (h : P₁ = P₂)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw P₁ sup) (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P₂ sup) (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) := by
  subst h; rfl

lemma halt_probExpect {Out : Type} {B : ℕ} (o : Out)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (f : Out → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (.halt o : AdaptiveBatchProtocol d Out B) sup)
      (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) = f o := by
  unfold probExpect AdaptiveBatchProtocol.transcriptLaw
  change ∑ τ : PUnit, (ProbDistribution.constant PUnit.unit τ : ℝ) * f o = f o
  simp [ProbDistribution.constant]

lemma probEvent_transcript_eq_output {Out : Type} [Fintype Out] [DecidableEq Out] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw P sup) (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
      probEvent (AdaptiveBatchProtocol.outputLaw P sup) E := by
  rw [probEvent_eq_expect, probEvent_eq_expect, AdaptiveBatchProtocol.outputLaw,
    probExpect_map (f := fun o => if E o then (1 : ℝ) else 0)]

lemma probExpect_transcript_eq_output {Out : Type} [Fintype Out] [DecidableEq Out] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (f : Out → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw P sup) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.outputLaw P sup) f := by
  rw [AdaptiveBatchProtocol.outputLaw, probExpect_map]

lemma protoRepeat_probEvent_out {α : Type} {B : ℕ} :
    ∀ (N : ℕ) (P : AdaptiveBatchProtocol d α B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
      (E : (Fin N → α) → Prop) [DecidablePred E],
      probEvent (AdaptiveBatchProtocol.transcriptLaw (protoRepeat N P) sup)
        (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
      probEvent (probProdPi (fun _ : Fin N => AdaptiveBatchProtocol.transcriptLaw P sup))
        (fun ts => E (fun r => AdaptiveBatchProtocol.transcriptOut (ts r)))
  | 0, P, sup, E, _ => by
      have hL : probEvent (AdaptiveBatchProtocol.transcriptLaw (protoRepeat 0 P) sup)
          (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) = if E Fin.elim0 then (1 : ℝ) else 0 := by
        rw [probEvent_eq_expect]
        exact halt_probExpect Fin.elim0 sup (fun x => if E x then (1 : ℝ) else 0)
      have hR : probEvent (probProdPi (fun _ : Fin 0 => AdaptiveBatchProtocol.transcriptLaw P sup))
          (fun ts => E (fun r => AdaptiveBatchProtocol.transcriptOut (ts r))) = if E Fin.elim0 then (1 : ℝ) else 0 := by
        rw [probEvent_eq_expect]
        unfold probExpect
        have huniq : Unique (Fin 0 → AdaptiveBatchProtocol.Transcript P) := inferInstance
        rw [Fintype.sum_unique]
        have h1 : (probProdPi (fun _ : Fin 0 => AdaptiveBatchProtocol.transcriptLaw P sup) default : ℝ) = 1 := by
          rw [probProdPi_apply, Fin.prod_univ_zero]
        rw [h1, one_mul]
        dsimp only
        rw [show (fun r : Fin 0 => AdaptiveBatchProtocol.transcriptOut ((default : Fin 0 → AdaptiveBatchProtocol.Transcript P) r)) = Fin.elim0 from funext fun r => Fin.elim0 r]
      rw [hL, hR]
  | N + 1, P, sup, E, _ => by
      classical
      have hstep : protoRepeat (N + 1) P =
          protoBind (protoRepeat N P) fun pref =>
            protoMap (fun last => Fin.snoc pref last) P := rfl
      rw [probEvent_eq_of_proto_eq hstep sup E, protoBind_probEvent_out (E := E)]
      have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (protoRepeat N P),
          probEvent (AdaptiveBatchProtocol.transcriptLaw
              (protoMap (fun last => Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁) last) P) sup)
            (fun τ₂ => E (AdaptiveBatchProtocol.transcriptOut τ₂)) =
          probExpect (AdaptiveBatchProtocol.transcriptLaw P sup)
            (fun τlast => if E (Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁)
              (AdaptiveBatchProtocol.transcriptOut τlast)) then (1 : ℝ) else 0) := fun τ₁ => by
        rw [protoMap_probEvent_out (E := E), probEvent_eq_expect]
      simp_rw [hinner]
      -- Swap outer `probExpect` over `protoRepeat N P` with inner sum over `τlast : Transcript P`
      have hswap : probExpect (AdaptiveBatchProtocol.transcriptLaw (protoRepeat N P) sup)
          (fun τ₁ => probExpect (AdaptiveBatchProtocol.transcriptLaw P sup)
            (fun τlast => if E (Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁)
              (AdaptiveBatchProtocol.transcriptOut τlast)) then (1 : ℝ) else 0)) =
          probExpect (AdaptiveBatchProtocol.transcriptLaw P sup)
            (fun τlast => probEvent (AdaptiveBatchProtocol.transcriptLaw (protoRepeat N P) sup)
              (fun τ₁ => E (Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁)
                (AdaptiveBatchProtocol.transcriptOut τlast)))) := by
        unfold probExpect
        simp_rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τlast _ => Finset.sum_congr rfl fun τ₁ _ => by ring
      rw [hswap]
      have hih : ∀ τlast : AdaptiveBatchProtocol.Transcript P,
          probEvent (AdaptiveBatchProtocol.transcriptLaw (protoRepeat N P) sup)
            (fun τ₁ => E (Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁)
              (AdaptiveBatchProtocol.transcriptOut τlast))) =
          probEvent (probProdPi (fun _ : Fin N => AdaptiveBatchProtocol.transcriptLaw P sup))
            (fun ts => E (Fin.snoc (fun r => AdaptiveBatchProtocol.transcriptOut (ts r))
              (AdaptiveBatchProtocol.transcriptOut τlast))) := fun τlast =>
        protoRepeat_probEvent_out N P sup (fun pref => E (Fin.snoc pref (AdaptiveBatchProtocol.transcriptOut τlast)))
      simp_rw [hih]
      -- Re-index RHS via `eSnoc : ((Fin N → Transcript P) × Transcript P) ≃ (Fin (N + 1) → Transcript P)`
      let eSnoc : ((Fin N → AdaptiveBatchProtocol.Transcript P) × AdaptiveBatchProtocol.Transcript P) ≃
          (Fin (N + 1) → AdaptiveBatchProtocol.Transcript P) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun ts => (Fin.init ts, ts (Fin.last N))
          left_inv := fun ⟨pref, last⟩ => Prod.ext (by simp) (by simp)
          right_inv := fun ts => Fin.snoc_init_self ts }
      simp_rw [probEvent_eq_expect]
      unfold probExpect
      rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun τlast _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun pref _ => ?_
      have hprod : (probProdPi (fun _ : Fin (N + 1) => AdaptiveBatchProtocol.transcriptLaw P sup) (eSnoc (pref, τlast)) : ℝ) =
          (AdaptiveBatchProtocol.transcriptLaw P sup τlast : ℝ) *
          (probProdPi (fun _ : Fin N => AdaptiveBatchProtocol.transcriptLaw P sup) pref : ℝ) := by
        rw [probProdPi_apply, Fin.prod_univ_castSucc, probProdPi_apply]
        simp only [eSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
      have hout_eq : (fun r : Fin (N + 1) => AdaptiveBatchProtocol.transcriptOut (eSnoc (pref, τlast) r)) =
          Fin.snoc (fun r : Fin N => AdaptiveBatchProtocol.transcriptOut (pref r))
            (AdaptiveBatchProtocol.transcriptOut τlast) := by
        funext r; refine Fin.lastCases ?_ (fun j => ?_) r <;> simp [eSnoc]
      dsimp only
      rw [hprod, hout_eq, mul_assoc]

lemma probExpect_eq_of_proto_eq {Out : Type} {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (h : P₁ = P₂)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (f : Out → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
  subst h; rfl

lemma transcriptCopies_le_of_proto_eq {Out : Type} {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (h : P₁ = P₂) (C : ℝ)
    (hC : ∀ τ : AdaptiveBatchProtocol.Transcript P₂, (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ C) :
    ∀ τ : AdaptiveBatchProtocol.Transcript P₁, (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ C := by
  subst h; exact hC

lemma transcriptCopies_le_nat_of_proto_eq {Out : Type} {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (h : P₁ = P₂) (C : ℕ)
    (hC : ∀ τ : AdaptiveBatchProtocol.Transcript P₂, AdaptiveBatchProtocol.transcriptCopies τ ≤ C) :
    ∀ τ : AdaptiveBatchProtocol.Transcript P₁, AdaptiveBatchProtocol.transcriptCopies τ ≤ C := by
  subst h; exact hC

lemma forall_transcriptOut_of_proto_eq {Out : Type} {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (h : P₁ = P₂) (Q : Out → Prop)
    (hQ : ∀ τ : AdaptiveBatchProtocol.Transcript P₂, Q (AdaptiveBatchProtocol.transcriptOut τ)) :
    ∀ τ : AdaptiveBatchProtocol.Transcript P₁, Q (AdaptiveBatchProtocol.transcriptOut τ) := by
  subst h; exact hQ

end ProtocolCombinators

/-! ## Section 1: Mixed-Unitary Central-Pauli Dephasing Holevo Bounds -/

section CentralPauliMixedHolevo

/-- Spectral Lagrange polynomial closure: if `H.mat ∈ pauliAlg P`, then `unitaryEvol H t ∈ pauliAlg P`. -/
theorem unitaryEvol_mem_pauliAlg {n M : ℕ} (P : Fin M → PauliString n)
    (H : HermitianMat (QubitVec n) ℂ) (hH : H.mat ∈ pauliAlg P) (t : ℝ) :
    unitaryEvol H t ∈ pauliAlg P := by
  let D := QubitVec n
  let vals : Finset ℝ := Finset.univ.image H.H.eigenvalues
  have hlagrange : ∀ ev ∈ vals, ∃ c : Fin (vals.card) → ℂ,
      (∀ μ ∈ vals, (∑ k : Fin vals.card, c k * (μ : ℂ) ^ k.val) = if μ = ev then 1 else 0) := by
    intro ev hev
    let others : Finset ℝ := vals.erase ev
    let poly : Polynomial ℂ := ∏ μ ∈ others, (Polynomial.C (((ev - μ : ℝ) : ℂ)⁻¹) *
      (Polynomial.X - Polynomial.C (μ : ℂ)))
    have hdeg : poly.natDegree ≤ others.card := by
      calc poly.natDegree
          ≤ ∑ μ ∈ others, (Polynomial.C (((ev - μ : ℝ) : ℂ)⁻¹) * (Polynomial.X - Polynomial.C (μ : ℂ))).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _μ ∈ others, (1 : ℕ) := Finset.sum_le_sum (f := fun μ =>
              (Polynomial.C (((ev - μ : ℝ) : ℂ)⁻¹) * (Polynomial.X - Polynomial.C (μ : ℂ))).natDegree)
              (g := fun _ => (1 : ℕ)) fun μ _ => by
            calc (Polynomial.C (((ev - μ : ℝ) : ℂ)⁻¹) * (Polynomial.X - Polynomial.C (μ : ℂ))).natDegree
                ≤ (Polynomial.C (((ev - μ : ℝ) : ℂ)⁻¹)).natDegree + (Polynomial.X - Polynomial.C (μ : ℂ)).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 0 + 1 := by simp
              _ = 1 := by omega
        _ = others.card := by simp
    have hcard_lt : others.card < vals.card := by
      rw [Finset.card_erase_of_mem hev]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨ev, hev⟩) zero_lt_one
    refine ⟨fun k => poly.coeff k.val, fun μ hμ => ?_⟩
    have heval : (∑ k : Fin vals.card, poly.coeff k.val * (μ : ℂ) ^ k.val) = poly.eval (μ : ℂ) := by
      rw [Polynomial.eval_eq_sum_range' (n := vals.card) (lt_of_le_of_lt hdeg hcard_lt)]
      exact Fin.sum_univ_eq_sum_range (fun k => poly.coeff k * (μ : ℂ) ^ k) vals.card
    rw [heval, Polynomial.eval_prod]
    by_cases hμev : μ = ev
    · subst hμev; simp only [↓reduceIte]
      refine Finset.prod_eq_one fun ν hν => ?_
      have hne : (μ : ℂ) - (ν : ℂ) ≠ 0 := by
        have hneR : μ - ν ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hν).symm
        exact_mod_cast hneR
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        Complex.ofReal_sub]
      exact inv_mul_cancel₀ hne
    · simp only [hμev, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hμev, hμ⟩) ?_
      simp
  let proj : ℝ → Matrix D D ℂ := fun ev =>
    if hev : ev ∈ vals then
      ∑ k : Fin vals.card, (Classical.choose (hlagrange ev hev) k) • (H.mat ^ k.val)
    else 0
  have hpow_mem : ∀ k : ℕ, H.mat ^ k ∈ pauliAlg P := by
    intro k; induction k with
    | zero => exact (pauliAlg P).one_mem
    | succ k ih => rw [pow_succ]; exact (pauliAlg P).mul_mem ih hH
  have hproj_mem : ∀ ev, proj ev ∈ pauliAlg P := fun ev => by
    dsimp only [proj]; split_ifs with hev
    · exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hpow_mem k.val) _
    · exact (pauliAlg P).zero_mem
  have hproj_eig : ∀ (ev : ℝ) (i : D), proj ev *ᵥ (H.H.eigenvectorBasis i).ofLp =
      (if H.H.eigenvalues i = ev then (1 : ℂ) else 0) • (H.H.eigenvectorBasis i).ofLp := by
    intro ev i
    have hi_mem : H.H.eigenvalues i ∈ vals := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    by_cases hev : ev ∈ vals
    · dsimp only [proj]; rw [dite_eq_left hev]
      have hpow_eig : ∀ k : ℕ, (H.mat ^ k) *ᵥ (H.H.eigenvectorBasis i).ofLp =
          ((H.H.eigenvalues i : ℂ) ^ k) • (H.H.eigenvectorBasis i).ofLp := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
              H.H.mulVec_eigenvectorBasis i]
            have hreal : (H.H.eigenvalues i : ℝ) • (H.H.eigenvectorBasis i).ofLp =
                (H.H.eigenvalues i : ℂ) • (H.H.eigenvectorBasis i).ofLp := by
              ext q; simp [Complex.real_smul]
            rw [hreal, smul_smul, ← pow_succ]
      rw [Matrix.sum_mulVec]
      simp_rw [Matrix.smul_mulVec, hpow_eig, smul_smul, ← Finset.sum_smul]
      congr 1; exact Classical.choose_spec (hlagrange ev hev) (H.H.eigenvalues i) hi_mem
    · have hne : H.H.eigenvalues i ≠ ev := fun h => hev (h ▸ hi_mem)
      dsimp only [proj]; rw [dite_eq_right_iff.mpr (fun h => absurd h hev), ite_eq_right_iff.mpr (fun h => absurd h hne)]; simp
  let U : ℝ → Matrix D D ℂ := fun s => ∑ ev ∈ vals, Complex.exp (-Complex.I * (s : ℂ) * (ev : ℂ)) • proj ev
  have hU_mem : ∀ s : ℝ, U s ∈ pauliAlg P := fun s =>
    Subalgebra.sum_mem _ fun ev _ => Subalgebra.smul_mem _ (hproj_mem ev) _
  have hU_eq : U t = unitaryEvol H t := by
    refine unitaryEvol_unique_of_hasDerivAt H (g := U) ?_ ?_ t
    · have hcol : ∀ i : D, U 0 *ᵥ (H.H.eigenvectorBasis i).ofLp = (1 : Matrix D D ℂ) *ᵥ (H.H.eigenvectorBasis i).ofLp := by
        intro i
        simp only [U, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul,
          Matrix.sum_mulVec, hproj_eig, Matrix.one_mulVec]
        rw [Finset.sum_eq_single (H.H.eigenvalues i)]
        · simp
        · intro ev _ hne; simp [Ne.symm hne]
        · intro hm; exact False.elim (hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      ext a b
      have hvec : ∀ v : EuclideanSpace ℂ D, U 0 *ᵥ v.ofLp = (1 : Matrix D D ℂ) *ᵥ v.ofLp := fun v => by
        rw [← H.H.eigenvectorBasis.sum_repr' v]
        simp_rw [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, hcol]
      have he := congrFun (hvec (WithLp.toLp 2 (Pi.single b (1 : ℂ)))) a
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using he
    · intro s
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := D)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := D)
      let _ : NormedAlgebra ℝ (Matrix D D ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      have hderiv : HasDerivAt U (∑ ev ∈ vals, (-Complex.I * (ev : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (ev : ℂ))) • proj ev) s := by
        have hterm : ∀ ev ∈ vals, HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * (r : ℂ) * (ev : ℂ)) • proj ev)
            ((-Complex.I * (ev : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (ev : ℂ))) • proj ev) s := fun ev _ => by
          have hlin : HasDerivAt (fun r : ℝ => -Complex.I * (r : ℂ) * (ev : ℂ)) (-Complex.I * (ev : ℂ)) s := by
            have h1 := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I)).mul_const (ev : ℂ)
            simpa using h1
          have hexp := hlin.cexp
          have := hexp.smul_const (proj ev)
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        exact HasDerivAt.fun_sum hterm
      have hmul_eq : ∑ ev ∈ vals, (-Complex.I * (ev : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (ev : ℂ))) • proj ev =
          ((-Complex.I) • H.mat) * U s := by
        have hcol : ∀ i : D, (∑ ev ∈ vals, (-Complex.I * (ev : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (ev : ℂ))) • proj ev) *ᵥ
              (H.H.eigenvectorBasis i).ofLp =
            (((-Complex.I) • H.mat) * U s) *ᵥ (H.H.eigenvectorBasis i).ofLp := fun i => by
          have hi : H.H.eigenvalues i ∈ vals := Finset.mem_image_of_mem _ (Finset.mem_univ i)
          rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
          simp only [U, Matrix.sum_mulVec, Matrix.smul_mulVec, hproj_eig]
          rw [Finset.sum_eq_single (H.H.eigenvalues i), Finset.sum_eq_single (H.H.eigenvalues i)]
          · simp only [↓reduceIte, one_smul, Matrix.mulVec_smul, H.H.mulVec_eigenvectorBasis i]
            have hreal : (H.H.eigenvalues i : ℝ) • (H.H.eigenvectorBasis i).ofLp =
                (H.H.eigenvalues i : ℂ) • (H.H.eigenvectorBasis i).ofLp := by
              ext q; simp [Complex.real_smul]
            rw [hreal, smul_smul, smul_smul]; congr 1; ring
          · intro ev _ hne; simp [Ne.symm hne]
          · intro hm; exact False.elim (hm hi)
          · intro ev _ hne; simp [Ne.symm hne]
          · intro hm; exact False.elim (hm hi)
        ext a b
        have hvec : ∀ v : EuclideanSpace ℂ D,
            (∑ ev ∈ vals, (-Complex.I * (ev : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * (ev : ℂ))) • proj ev) *ᵥ v.ofLp =
            (((-Complex.I) • H.mat) * U s) *ᵥ v.ofLp := fun v => by
          rw [← H.H.eigenvectorBasis.sum_repr' v]
          simp_rw [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, hcol]
        have he := congrFun (hvec (WithLp.toLp 2 (Pi.single b (1 : ℂ)))) a
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using he
      rwa [hmul_eq] at hderiv
  rw [← hU_eq]; exact hU_mem t

set_option maxHeartbeats 1600000 in
/-- **Mixed-unitary central-Pauli dephasing Holevo bound on `slotReplayState` (`sec_pauli_core.tex:125–137`):**
    For any `P : Fin M → PauliString n` with `rank(Γ) = 2 d`, any `P_pos` whose Paulis belong to
    the range of `P`, and any family of fields `F : X → HermitianMat (QubitVec n) ℂ` in `pauliAlg P`,
    every `slotReplayState (F x) R lam ω t` dephased by `dephaseCentral P`:
    1. Preserves all `pauliHerm (P i)` expectations,
    2. Has `WUP.InfoGain.holevoInfo p (fun x => dephaseCentral P (slotReplayState (F x) R lam ω t)) ≤ 2 * d * log 2`! -/
theorem slotReplayState_pauli_dephase_holevo {n M m d : ℕ} {X : Type}
    [Fintype X] [DecidableEq X]
    (P : Fin M → PauliString n) (hrank : (pauliCommMatrix P).rank = 2 * d)
    (P_pos : Fin m → PauliString n) (hP_pos : ∀ j : Fin m, ∃ i : Fin M, P_pos j = P i)
    (F : X → HermitianMat (QubitVec n) ℂ) (hF : ∀ x : X, (F x).mat ∈ pauliAlg P)
    (lam : ℝ) (ω : MState (QubitVec n)) (t : ℕ) (p : ProbDistribution X) :
    let R : Fin m → HermitianMat (QubitVec n) ℂ := fun j => singleTestOp (P_pos j)
    let ρ_dep : X → MState (QubitVec n) := fun x =>
      dephaseCentral P (slotReplayState (F x) R lam ω t)
    (∀ x : X, ∀ i : Fin M,
      (ρ_dep x).exp_val (pauliHerm (P i)) = (slotReplayState (F x) R lam ω t).exp_val (pauliHerm (P i))) ∧
    WUP.InfoGain.holevoInfo p ρ_dep ≤ 2 * (d : ℝ) * Real.log 2 := by
  intro R ρ_dep
  have hpres : ∀ x : X, ∀ i : Fin M,
      (ρ_dep x).exp_val (pauliHerm (P i)) = (slotReplayState (F x) R lam ω t).exp_val (pauliHerm (P i)) := fun x i => by
    have hc := central_pauli_dephasing_holevo P (slotReplayState (F x) R lam ω t)
      (ProbDistribution.constant (0 : Fin 1)) (fun _ => 1)
      (fun _ => Matrix.mem_unitaryGroup_iff.mpr (by simp)) (fun _ => (pauliAlg P).one_mem)
    rcases hc with ⟨_, _, _, hmean, _⟩
    exact hmean i
  refine ⟨hpres, ?_⟩
  rw [WUP.FeedbackInfo.holevoInfo_eq_weakMeas_holevoInfo]
  -- Every `branchH (F x) R lam z` lies in `pauliAlg P`, so every unitary `unitaryEvol (branchH ...) r ∈ pauliAlg P`!
  have hsmul_alg : ∀ (r : ℝ) (A : Matrix (QubitVec n) (QubitVec n) ℂ),
      A ∈ pauliAlg P → r • A ∈ pauliAlg P := fun r A hA => by
    rw [show r • A = (r : ℂ) • A from by ext a b; simp [Complex.real_smul]]
    exact Subalgebra.smul_mem (pauliAlg P) hA (r : ℂ)
  have hbranch_mem : ∀ (x : X) (z : QubitVec m), (branchH (F x) R lam z).mat ∈ pauliAlg P := fun x z => by
    change (F x + ∑ j : Fin m, (lam * WUP.WeakMeasurement.qubitSign (z j)) • R j).mat ∈ pauliAlg P
    rw [HermitianMat.mat_add, HermitianMat.mat_finset_sum]
    refine Subalgebra.add_mem (pauliAlg P) (hF x) (Subalgebra.sum_mem (pauliAlg P) fun j _ => ?_)
    rw [HermitianMat.mat_smul]
    refine hsmul_alg _ _ ?_
    rcases hP_pos j with ⟨i, hi⟩
    change ((1 / 2 : ℝ) • pauliHerm (P_pos j)).mat ∈ pauliAlg P
    rw [hi, HermitianMat.mat_smul, pauliHerm_mat]
    exact hsmul_alg _ _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hU_mem : ∀ (x : X) (z : QubitVec m) (r : ℝ),
      unitaryEvol (branchH (F x) R lam z) r ∈ pauliAlg P := fun x z r =>
    unitaryEvol_mem_pauliAlg P (branchH (F x) R lam z) (hbranch_mem x z) r
  -- Construct sector decomposition using `Core`'s `commutingInvolutionProj` (matching `dephaseCentral P`)
  let D := QubitVec n
  let K := LinearMap.ker (pauliCommMatrix P).mulVecLin
  let bK := Module.finBasis (ZMod 2) K
  let rK := Module.finrank (ZMod 2) K
  let Qker : Fin rK → Matrix D D ℂ := fun a => pauliMat (pauliProdStr P (bK a).1)
  let Sec := Fin rK → ZMod 2
  let : DecidableEq Sec := Classical.decEq Sec
  let : DecidableEq (Sec × (D × D)) := inferInstance
  let : DecidableEq (D × (Sec × D)) := inferInstance
  let : DecidableEq (X × (D × (Sec × D))) := inferInstance
  let Psec : Sec → Matrix D D ℂ := fun s => commutingInvolutionProj Qker s
  have hPsec := commutingInvolutionProj_props Qker (fun a => pauliMat_hermitian _)
    (fun a => pauliMat_sq_one _) (fun a c => pauliProdStr_comm_ker P (bK a).2)
  have hcomm_alg : ∀ A ∈ pauliAlg P, ∀ s : Sec, A * Psec s = Psec s * A := by
    intro A hA s
    have hcomm_gen : ∀ a : Fin rK, A * Qker a = Qker a * A := fun a => by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hA
      · rintro _ ⟨i, rfl⟩; exact (pauliProdStr_comm_of_mem_ker P (bK a).2 i).symm
      · intro c; simp [Algebra.algebraMap_eq_smul_one]
      · intro X Y _ _ hX hY; rw [add_mul, mul_add, hX, hY]
      · intro X Y _ _ hX hY; rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hX, Matrix.mul_assoc]
    exact hPsec.2.2.2.2.2 s A hcomm_gen
  -- Sector probabilities and normalized states `ωSec s` with purifications `ψSec s`
  have hω_psd : ω.m.PosSemidef := HermitianMat.zero_le_iff.mp ω.nonneg
  have hpSec_nn : ∀ s : Sec, 0 ≤ RCLike.re (Psec s * ω.m * Psec s).trace := fun s => by
    have hpsd : (Psec s * ω.m * Psec s).PosSemidef := by
      have := hω_psd.mul_mul_conjTranspose_same (Psec s); rwa [(hPsec.1 s).eq] at this
    exact (Complex.le_def.mp hpsd.trace_nonneg).1
  have hpSec_sum : ∑ s : Sec, RCLike.re (Psec s * ω.m * Psec s).trace = 1 := by
    have htr : ∑ s : Sec, (Psec s * ω.m * Psec s).trace = 1 := by
      have hterm : ∀ s : Sec, (Psec s * ω.m * Psec s).trace = (Psec s * ω.m).trace := fun s => by
        rw [Matrix.trace_mul_comm _ (Psec s), ← Matrix.mul_assoc, hPsec.2.1 s]
      simp_rw [hterm]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, hPsec.2.2.2.1, Matrix.one_mul]
      exact Complex.ext ω.tr (Complex.le_def.mp hω_psd.trace_nonneg).2.symm
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre
  let pSec : ProbDistribution Sec := ProbDistribution.mk'
    (fun s => RCLike.re (Psec s * ω.m * Psec s).trace) hpSec_nn hpSec_sum
  let ωSec : Sec → MState D := fun s =>
    if hs : 0 < (pSec s : ℝ) then
      let Msec : HermitianMat D ℂ :=
        ⟨Psec s * ω.m * Psec s, by
          show (Psec s * ω.m * Psec s)ᴴ = _
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hPsec.1 s).eq, ω.Hermitian.eq, Matrix.mul_assoc]⟩
      { M := (pSec s : ℝ)⁻¹ • Msec
        nonneg := by
          rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
          have hpsd : (Psec s * ω.m * Psec s).PosSemidef := by
            have := hω_psd.mul_mul_conjTranspose_same (Psec s); rwa [(hPsec.1 s).eq] at this
          exact hpsd.smul (inv_nonneg.mpr hs.le)
        tr := by
          change RCLike.re (((pSec s : ℝ)⁻¹ • Msec).mat).trace = 1
          rw [HermitianMat.mat_smul, Matrix.trace_smul]
          have heq : (Psec s * ω.m * Psec s).trace.re = (pSec s : ℝ) := rfl
          simp only [RCLike.re_to_complex, Msec, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact inv_mul_cancel₀ hs.ne' }
    else ω
  have hωSec_mul : ∀ s : Sec, ((pSec s : ℝ) : ℂ) • (ωSec s).m = Psec s * ω.m * Psec s := fun s => by
    by_cases hs : 0 < (pSec s : ℝ)
    · dsimp only [ωSec]; rw [dite_eq_left hs]
      change ((pSec s : ℝ) : ℂ) • (((pSec s : ℝ)⁻¹ : ℝ) • (Psec s * ω.m * Psec s)) = _
      have hreal : ((pSec s : ℝ)⁻¹ : ℝ) • (Psec s * ω.m * Psec s) =
          (((pSec s : ℝ)⁻¹ : ℝ) : ℂ) • (Psec s * ω.m * Psec s) := by ext a b; simp [Complex.real_smul]
      rw [hreal, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
    · have hp0 : (pSec s : ℝ) = 0 := le_antisymm (not_lt.mp hs) (prob_nonneg pSec s)
      have hpsd : (Psec s * ω.m * Psec s).PosSemidef := by
        have := hω_psd.mul_mul_conjTranspose_same (Psec s); rwa [(hPsec.1 s).eq] at this
      have htr0 : (Psec s * ω.m * Psec s).trace = 0 :=
        Complex.ext (by change (Psec s * ω.m * Psec s).trace.re = 0; exact hp0)
          ((Complex.le_def.mp hpsd.trace_nonneg).2.symm)
      have hzero : Psec s * ω.m * Psec s = 0 := Matrix.PosSemidef.trace_eq_zero_iff hpsd |>.mp htr0
      rw [hp0, Complex.ofReal_zero, zero_smul, hzero]
  have hPsec_ωSec : ∀ s : Sec, 0 < (pSec s : ℝ) → Psec s * (ωSec s).m * Psec s = (ωSec s).m := fun s hs => by
    dsimp only [ωSec]; rw [dite_eq_left hs]
    change Psec s * (((pSec s : ℝ)⁻¹ : ℝ) • (Psec s * ω.m * Psec s)) * Psec s =
      ((pSec s : ℝ)⁻¹ : ℝ) • (Psec s * ω.m * Psec s)
    have hsq : Psec s * Psec s = Psec s := hPsec.2.1 s
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← Matrix.mul_assoc (Psec s), ← Matrix.mul_assoc (Psec s), hsq, Matrix.mul_assoc (Psec s * ω.m), hsq]
  -- Define lifted channel on `D × D` acting only on the left register (`A ⊗ I`)!
  let liftF : X → HermitianMat (D × D) ℂ := fun x => (F x) ⊗ₖ (1 : HermitianMat D ℂ)
  let liftR : Fin m → HermitianMat (D × D) ℂ := fun j => (R j) ⊗ₖ (1 : HermitianMat D ℂ)
  let ψSec : Sec → Ket (D × D) := fun s => purifyState (ωSec s)
  let ρPurSec : Sec → X → MState (D × D) := fun s x =>
    slotReplayState (liftF x) liftR lam (MState.pure (ψSec s)) t
  -- Key Lemma A: `branchH (liftF x) liftR lam z = branchH (F x) R lam z ⊗ₖ 1`
  have hbranch_lift : ∀ (x : X) (z : QubitVec m),
      (branchH (liftF x) liftR lam z).mat = (branchH (F x) R lam z).mat ⊗ₖ (1 : Matrix D D ℂ) := fun x z => by
    change (liftF x + ∑ j : Fin m, (lam * WUP.WeakMeasurement.qubitSign (z j)) • liftR j).mat =
      (F x + ∑ j : Fin m, (lam * WUP.WeakMeasurement.qubitSign (z j)) • R j).mat ⊗ₖ (1 : Matrix D D ℂ)
    simp only [liftF, liftR, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
      HermitianMat.kronecker_mat, HermitianMat.mat_one]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Complex.real_smul]
    by_cases hb : b₁ = b₂ <;> simp [hb]
  have hU_lift : ∀ (x : X) (z : QubitVec m) (r : ℝ),
      unitaryEvol (branchH (liftF x) liftR lam z) r =
        unitaryEvol (branchH (F x) R lam z) r ⊗ₖ (1 : Matrix D D ℂ) := fun x z r => by
    refine (unitaryEvol_unique_of_hasDerivAt _ (g := fun s => unitaryEvol (branchH (F x) R lam z) s ⊗ₖ (1 : Matrix D D ℂ))
      ?_ ?_ r).symm
    · rw [unitaryEvol_zero, Matrix.one_kronecker_one]
    · intro s
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := D)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := D)
      let _ : NormedAlgebra ℝ (Matrix D D ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := D × D)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := D × D)
      let _ : NormedAlgebra ℝ (Matrix (D × D) (D × D) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      let kron1 : Matrix D D ℂ →ₗ[ℝ] Matrix (D × D) (D × D) ℂ :=
        { toFun := fun A => A ⊗ₖ (1 : Matrix D D ℂ)
          map_add' := fun A B => Matrix.add_kronecker A B 1
          map_smul' := fun r' A => by
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply, Complex.real_smul]; ring }
      have hd := hasDerivAt_unitaryEvol (branchH (F x) R lam z) s
      have hcomp := kron1.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd
      refine hcomp.congr_deriv ?_
      change (((-Complex.I) • (branchH (F x) R lam z).mat) * unitaryEvol (branchH (F x) R lam z) s) ⊗ₖ (1 : Matrix D D ℂ) = _
      rw [hbranch_lift, Matrix.smul_mul, Matrix.smul_kronecker, Matrix.smul_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  -- Key Lemma B: Every `slotInputState` and `slotReplayState` on `MState.pure (ψSec s)` has support in `W_s`
  -- spanned by `2^(2d)` coset vectors `(pauliMat (pauliProdStr P (rep w)) ⊗ I) |ψSec s⟩`!
  let RSub := LinearMap.range (pauliCommMatrix P).mulVecLin
  have hRSub_card : Fintype.card RSub = 2 ^ (2 * d) := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := RSub)
    have hfin : Module.finrank (ZMod 2) RSub = 2 * d := by simpa [RSub, Matrix.rank] using hrank
    rw [hfin, ZMod.card] at hcard; exact hcard
  let rep : RSub → (Fin M → ZMod 2) := fun w => Classical.choose w.2
  have hrep_spec : ∀ w : RSub, (pauliCommMatrix P).mulVec (rep w) = w.1 :=
    fun w => Classical.choose_spec w.2
  -- Key Step 1: For every sector `s` with `pSec s > 0`, `Sᵥₙ (mixMState p (ρPurSec s)) ≤ 2 * d * log 2`!
  have hS_sec : ∀ s : Sec, 0 < (pSec s : ℝ) →
      Sᵥₙ (mixMState p (ρPurSec s)) ≤ 2 * (d : ℝ) * Real.log 2 := by
    intro s hs
    let genVec : RSub → EuclideanSpace ℂ (D × D) := fun w =>
      WithLp.toLp 2 fun q : D × D =>
        ∑ k : D, pauliMat (pauliProdStr P (rep w)) q.1 k * (ψSec s).vec (k, q.2)
    let W : Submodule ℂ (EuclideanSpace ℂ (D × D)) := Submodule.span ℂ (Set.range genVec)
    have hW_dim : Module.finrank ℂ W ≤ 2 ^ (2 * d) := by
      classical
      have h1 : Module.finrank ℂ W ≤ (Finset.image genVec Finset.univ).card := by
        simpa [W, Set.toFinset_range] using finrank_span_le_card (R := ℂ) (Set.range genVec)
      exact (h1.trans (Finset.card_image_le.trans (by simp))).trans_eq hRSub_card
    -- `(Psec s ⊗ I) |ψSec s⟩ = |ψSec s⟩`
    have hPsec_ψ : ∀ q : D × D, ∑ k : D, Psec s q.1 k * (ψSec s).vec (k, q.2) = (ψSec s).vec q := by
      intro q
      have hlam_nn := (HermitianMat.zero_le_iff.mp (ωSec s).nonneg).eigenvalues_nonneg q.2
      by_cases h0 : (ωSec s).M.H.eigenvalues q.2 = 0
      · dsimp only [ψSec, purifyState]; rw [h0]; simp
      · have hpos : 0 < (ωSec s).M.H.eigenvalues q.2 := lt_of_le_of_ne hlam_nn (Ne.symm h0)
        set bj := (ωSec s).M.H.eigenvectorBasis q.2
        have hbj_eig : (ωSec s).m *ᵥ bj.ofLp = ((ωSec s).M.H.eigenvalues q.2 : ℂ) • bj.ofLp := by
          simpa [bj] using (ωSec s).M.H.mulVec_eigenvectorBasis q.2
        have hn : star bj.ofLp ⬝ᵥ bj.ofLp = 1 := by
          have hno := (ωSec s).M.H.eigenvectorBasis.orthonormal.1 q.2
          have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) bj
          rw [EuclideanSpace.inner_eq_star_dotProduct, hno] at hi
          rw [dotProduct_comm]; simpa using hi
        have hpb : Psec s *ᵥ bj.ofLp = bj.ofLp := by
          have h1 : (Psec s * (ωSec s).m * Psec s) *ᵥ bj.ofLp = ((ωSec s).M.H.eigenvalues q.2 : ℂ) • bj.ofLp := by
            rw [hPsec_ωSec s hs, hbj_eig]
          have hmulP : Psec s *ᵥ (((ωSec s).M.H.eigenvalues q.2 : ℂ) • bj.ofLp) =
              ((ωSec s).M.H.eigenvalues q.2 : ℂ) • bj.ofLp := by
            rw [← h1, Matrix.mulVec_mulVec, ← Matrix.mul_assoc (Psec s), ← Matrix.mul_assoc (Psec s),
              hPsec.2.1 s, h1]
          rw [Matrix.mulVec_smul] at hmulP
          exact smul_right_injective _ (by exact_mod_cast hpos.ne') hmulP
        dsimp only [ψSec, purifyState]
        have hfac : ∑ k : D, Psec s q.1 k * ((Real.sqrt ((ωSec s).M.H.eigenvalues q.2) : ℂ) * bj.ofLp k) =
            (Real.sqrt ((ωSec s).M.H.eigenvalues q.2) : ℂ) * (Psec s *ᵥ bj.ofLp) q.1 := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfac, hpb]
    -- Every `A ∈ pauliAlg P` satisfies `(A ⊗ I) |ψSec s⟩ ∈ W` (and in fact `(A ⊗ I)` leaves `W` invariant!)
    have hAlg_W_invar : ∀ A ∈ pauliAlg P, ∀ v ∈ W,
        WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ v.ofLp) ∈ W := by
      intro A hA v hv
      -- Show every Pauli generator `pauliMat (pauliProdStr P u)` maps every `genVec w` into `W`
      have hgen_map : ∀ (u : Fin M → ZMod 2) (w : RSub),
          WithLp.toLp 2 ((pauliMat (pauliProdStr P u) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ (genVec w).ofLp) ∈ W := by
        intro u w
        let v_sum : Fin M → ZMod 2 := u + rep w
        let w' : RSub := ⟨(pauliCommMatrix P).mulVec v_sum, ⟨v_sum, rfl⟩⟩
        let diff : Fin M → ZMod 2 := v_sum + rep w'
        have hdiff_ker : diff ∈ K := by
          change (pauliCommMatrix P).mulVec (v_sum + rep w') = 0
          rw [Matrix.mulVec_add, hrep_spec w']
          change w'.1 + w'.1 = 0
          funext i; exact CharTwo.add_self_eq_zero (w'.1 i)
        -- Expand `diff` in basis `bK` of `K`: `pauliMat (pauliProdStr P diff) * Psec s = c • Psec s`
        have hker_scalar : ∃ c : ℂ, pauliMat (pauliProdStr P diff) * Psec s = c • Psec s := by
          let coords := bK.repr ⟨diff, hdiff_ker⟩
          have hdiff_eq : diff = ∑ a : Fin rK, coords a • (bK a).1 := by
            have h1 : (∑ a : Fin rK, coords a • bK a : K) = ⟨diff, hdiff_ker⟩ := bK.sum_repr ⟨diff, hdiff_ker⟩
            have h2 := congrArg Subtype.val h1.symm
            simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h2
          have hprod_aux : ∀ (S : Finset (Fin rK)),
              ∃ c : ℂ, pauliMat (pauliProdStr P (∑ a ∈ S, coords a • (bK a).1)) * Psec s = c • Psec s := by
            intro S; classical
            induction S using Finset.induction_on with
            | empty =>
                refine ⟨1, ?_⟩
                simp [pauliProdStr_zero, pauliMat_pauliId]
            | insert a S ha ih =>
                rcases ih with ⟨c₀, hc₀⟩
                rw [Finset.sum_insert ha]
                have hadd := pauliProdStr_add P (coords a • (bK a).1) (∑ b ∈ S, coords b • (bK b).1)
                have hmat := pauliMat_mul_eq (pauliProdStr P (coords a • (bK a).1))
                  (pauliProdStr P (∑ b ∈ S, coords b • (bK b).1))
                rw [← hadd] at hmat
                have hph_ne := pauliMulPhase_ne_zero (pauliProdStr P (coords a • (bK a).1))
                  (pauliProdStr P (∑ b ∈ S, coords b • (bK b).1))
                have hmat' : pauliMat (pauliProdStr P (coords a • (bK a).1 + ∑ b ∈ S, coords b • (bK b).1)) =
                    (pauliMulPhase (pauliProdStr P (coords a • (bK a).1))
                      (pauliProdStr P (∑ b ∈ S, coords b • (bK b).1)))⁻¹ •
                      (pauliMat (pauliProdStr P (coords a • (bK a).1)) *
                        pauliMat (pauliProdStr P (∑ b ∈ S, coords b • (bK b).1))) := by
                  rw [hmat, smul_smul, inv_mul_cancel₀ hph_ne, one_smul]
                have ha_eig : ∃ c₁ : ℂ, pauliMat (pauliProdStr P (coords a • (bK a).1)) * Psec s = c₁ • Psec s := by
                  have hcases : coords a = 0 ∨ coords a = 1 := by
                    generalize coords a = x
                    fin_cases x
                    · left; rfl
                    · right; rfl
                  rcases hcases with h0 | h1
                  · refine ⟨1, ?_⟩; rw [h0, zero_smul, pauliProdStr_zero, pauliMat_pauliId, Matrix.one_mul, one_smul]
                  · refine ⟨if s a = 0 then 1 else -1, ?_⟩
                    rw [h1, one_smul]
                    simpa [Qker, Psec] using hPsec.2.2.2.2.1 s a
                rcases ha_eig with ⟨c₁, hc₁⟩
                refine ⟨(pauliMulPhase (pauliProdStr P (coords a • (bK a).1))
                  (pauliProdStr P (∑ b ∈ S, coords b • (bK b).1)))⁻¹ * c₀ * c₁, ?_⟩
                rw [hmat', Matrix.smul_mul, Matrix.mul_assoc, hc₀, Matrix.mul_smul, hc₁, smul_smul, smul_smul]
          rw [hdiff_eq]; exact hprod_aux Finset.univ
        rcases hker_scalar with ⟨c_ker, hc_ker⟩
        -- Express `pauliMat (pauliProdStr P u) * pauliMat (pauliProdStr P (rep w))` as phase * `pauliMat (pauliProdStr P (rep w')) * pauliMat (pauliProdStr P diff)`
        have hv_eq : rep w' + diff = v_sum := by
          funext i; dsimp only [diff]
          simp only [Pi.add_apply]
          rw [add_comm (v_sum i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        have hm1 := pauliMat_mul_eq (pauliProdStr P u) (pauliProdStr P (rep w))
        rw [← pauliProdStr_add P u (rep w)] at hm1
        have hm2 := pauliMat_mul_eq (pauliProdStr P (rep w')) (pauliProdStr P diff)
        rw [← pauliProdStr_add P (rep w') diff, hv_eq] at hm2
        have hph2_ne := pauliMulPhase_ne_zero (pauliProdStr P (rep w')) (pauliProdStr P diff)
        have hprod_mat : pauliMat (pauliProdStr P u) * pauliMat (pauliProdStr P (rep w)) * Psec s =
            (pauliMulPhase (pauliProdStr P u) (pauliProdStr P (rep w)) *
              (pauliMulPhase (pauliProdStr P (rep w')) (pauliProdStr P diff))⁻¹ * c_ker) •
              (pauliMat (pauliProdStr P (rep w')) * Psec s) := by
          rw [hm1, Matrix.smul_mul]
          have hsub : pauliMat (pauliProdStr P v_sum) =
              (pauliMulPhase (pauliProdStr P (rep w')) (pauliProdStr P diff))⁻¹ •
                (pauliMat (pauliProdStr P (rep w')) * pauliMat (pauliProdStr P diff)) := by
            rw [hm2, smul_smul, inv_mul_cancel₀ hph2_ne, one_smul]
          rw [hsub, Matrix.smul_mul, Matrix.mul_assoc, hc_ker, Matrix.mul_smul, smul_smul, smul_smul]
        set c_tot : ℂ := pauliMulPhase (pauliProdStr P u) (pauliProdStr P (rep w)) *
          (pauliMulPhase (pauliProdStr P (rep w')) (pauliProdStr P diff))⁻¹ * c_ker
        have hvec_eq : WithLp.toLp 2 ((pauliMat (pauliProdStr P u) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ (genVec w).ofLp) =
            c_tot • genVec w' := by
          ext q
          change ∑ r : D × D, (pauliMat (pauliProdStr P u) q.1 r.1 * (1 : Matrix D D ℂ) q.2 r.2) *
              (∑ k : D, pauliMat (pauliProdStr P (rep w)) r.1 k * (ψSec s).vec (k, r.2)) =
            c_tot * ∑ k : D, pauliMat (pauliProdStr P (rep w')) q.1 k * (ψSec s).vec (k, q.2)
          rw [Fintype.sum_prod_type]
          have hinner_r2 : ∀ r₁ : D,
              ∑ r₂ : D, pauliMat (pauliProdStr P u) q.1 r₁ * (1 : Matrix D D ℂ) q.2 r₂ *
                (∑ k : D, pauliMat (pauliProdStr P (rep w)) r₁ k * (ψSec s).vec (k, r₂)) =
              pauliMat (pauliProdStr P u) q.1 r₁ *
                (∑ k : D, pauliMat (pauliProdStr P (rep w)) r₁ k * (ψSec s).vec (k, q.2)) := fun r₁ => by
            rw [Finset.sum_eq_single q.2]
            · simp
            · intro r₂ _ hne; simp [Ne.symm hne]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          simp_rw [hinner_r2, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hlhs : (∑ k : D, ∑ r₁ : D, pauliMat (pauliProdStr P u) q.1 r₁ *
                (pauliMat (pauliProdStr P (rep w)) r₁ k * (ψSec s).vec (k, q.2))) =
              ∑ k : D, (pauliMat (pauliProdStr P u) * pauliMat (pauliProdStr P (rep w))) q.1 k *
                (ψSec s).vec (k, q.2) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r₁ _ => by ring
          rw [hlhs]
          have hPsec_expand : ∑ k : D, (pauliMat (pauliProdStr P u) * pauliMat (pauliProdStr P (rep w))) q.1 k *
                (ψSec s).vec (k, q.2) =
              ∑ k : D, ∑ l : D, (pauliMat (pauliProdStr P u) * pauliMat (pauliProdStr P (rep w))) q.1 k *
                (Psec s k l * (ψSec s).vec (l, q.2)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum, hPsec_ψ (k, q.2)]
          rw [hPsec_expand, Finset.sum_comm]
          have hmid : (∑ l : D, ∑ k : D,
                (pauliMat (pauliProdStr P u) * pauliMat (pauliProdStr P (rep w))) q.1 k *
                  (Psec s k l * (ψSec s).vec (l, q.2))) =
              ∑ l : D, (pauliMat (pauliProdStr P u) * pauliMat (pauliProdStr P (rep w)) * Psec s) q.1 l *
                (ψSec s).vec (l, q.2) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hmid, hprod_mat]
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hinner_l : ∑ l : D, c_tot * (pauliMat (pauliProdStr P (rep w')) q.1 k * Psec s k l) * (ψSec s).vec (l, q.2) =
              c_tot * (pauliMat (pauliProdStr P (rep w')) q.1 k * ∑ l : D, Psec s k l * (ψSec s).vec (l, q.2)) := by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          rw [hinner_l, hPsec_ψ (k, q.2)]
        rw [hvec_eq]
        exact W.smul_mem c_tot (Submodule.subset_span ⟨w', rfl⟩)
      -- Extend from `genVec w` to any `v ∈ W`, and from `pauliProdStr P u` to `A ∈ pauliAlg P`
      have hspan_A : A ∈ Submodule.span ℂ (Set.range (fun u : Fin M → ZMod 2 => pauliMat (pauliProdStr P u))) :=
        pauliAlg_le_span_pauliProdStr P hA
      have hlin_u : ∀ u : Fin M → ZMod 2, ∀ v' ∈ W,
          WithLp.toLp 2 ((pauliMat (pauliProdStr P u) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ v'.ofLp) ∈ W := by
        intro u v' hv'
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv'
        · rintro _ ⟨w, rfl⟩; exact hgen_map u w
        · simp [W.zero_mem]
        · intro x y _ _ hx hy
          have : WithLp.toLp 2 ((pauliMat (pauliProdStr P u) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ (x + y).ofLp) =
              WithLp.toLp 2 ((pauliMat (pauliProdStr P u) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ x.ofLp) +
              WithLp.toLp 2 ((pauliMat (pauliProdStr P u) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ y.ofLp) := by
            ext q; simp [Matrix.mulVec_add]
          rw [this]; exact W.add_mem hx hy
        · intro c x _ hx
          have : WithLp.toLp 2 ((pauliMat (pauliProdStr P u) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ (c • x).ofLp) =
              c • WithLp.toLp 2 ((pauliMat (pauliProdStr P u) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ x.ofLp) := by
            ext q; simp [Matrix.mulVec_smul]
          rw [this]; exact W.smul_mem c hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan_A
      · rintro _ ⟨u, rfl⟩; exact hlin_u u v hv
      · have : (0 : Matrix D D ℂ) ⊗ₖ (1 : Matrix D D ℂ) = 0 := by ext a b; simp
        simp [this, W.zero_mem]
      · intro X Y _ _ hX hY
        have : WithLp.toLp 2 (((X + Y) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ v.ofLp) =
            WithLp.toLp 2 ((X ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ v.ofLp) +
            WithLp.toLp 2 ((Y ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ v.ofLp) := by
          ext q; simp [Matrix.add_kronecker, Matrix.add_mulVec]
        rw [this]; exact W.add_mem hX hY
      · intro c X _ hX
        have : WithLp.toLp 2 (((c • X) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ v.ofLp) =
            c • WithLp.toLp 2 ((X ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ v.ofLp) := by
          ext q; simp [Matrix.smul_kronecker, Matrix.smul_mulVec]
        rw [this]; exact W.smul_mem c hX
    -- `ψSec s ∈ W` (since `I = pauliMat (pauliProdStr P 0) ∈ pauliAlg P`)
    have hψ_mem : WithLp.toLp 2 (ψSec s).vec ∈ W := by
      have hw0 : (0 : Fin M → ZMod 2) ∈ Set.univ := Set.mem_univ _
      let w0 : RSub := ⟨0, ⟨0, by simp⟩⟩
      have h1 := hAlg_W_invar (1 : Matrix D D ℂ) (pauliAlg P).one_mem
      -- Show `genVec w0` is scalar multiple? Even simpler: `(pauliProdStr P 0) = pauliId n`, `rep w0 ∈ ker`!
      have hrep0_ker : rep w0 ∈ K := by
        change (pauliCommMatrix P).mulVec (rep w0) = 0; exact hrep_spec w0
      have hmul_inv : WithLp.toLp 2 ((pauliMat (pauliProdStr P (rep w0)) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ (genVec w0).ofLp) ∈ W := by
        refine hAlg_W_invar (pauliMat (pauliProdStr P (rep w0))) ?_ (genVec w0) (Submodule.subset_span ⟨w0, rfl⟩)
        have haux : ∀ (k : ℕ) (hk : k ≤ M), pauliMat (pauliProdStrAux P (rep w0) k hk) ∈ pauliAlg P := by
          intro k; induction k with
          | zero => intro _; rw [pauliProdStrAux, pauliMat_pauliId]; exact (pauliAlg P).one_mem
          | succ k ih =>
              intro hk
              rw [pauliProdStrAux]
              split_ifs
              · have hm := pauliMat_mul_eq (pauliProdStrAux P (rep w0) k (Nat.le_of_succ_le hk)) (P ⟨k, hk⟩)
                have hne := pauliMulPhase_ne_zero (pauliProdStrAux P (rep w0) k (Nat.le_of_succ_le hk)) (P ⟨k, hk⟩)
                have hsub : pauliMat (pauliMul (pauliProdStrAux P (rep w0) k (Nat.le_of_succ_le hk)) (P ⟨k, hk⟩)) =
                    (pauliMulPhase (pauliProdStrAux P (rep w0) k (Nat.le_of_succ_le hk)) (P ⟨k, hk⟩))⁻¹ •
                    (pauliMat (pauliProdStrAux P (rep w0) k (Nat.le_of_succ_le hk)) * pauliMat (P ⟨k, hk⟩)) := by
                  rw [hm, smul_smul, inv_mul_cancel₀ hne, one_smul]
                rw [hsub]
                exact Subalgebra.smul_mem (pauliAlg P) ((pauliAlg P).mul_mem (ih (Nat.le_of_succ_le hk))
                  (Algebra.subset_adjoin ⟨⟨k, hk⟩, rfl⟩)) _
              · exact ih (Nat.le_of_succ_le hk)
        exact haux M le_rfl
      have heq_ψ : WithLp.toLp 2 ((pauliMat (pauliProdStr P (rep w0)) ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ (genVec w0).ofLp) =
          WithLp.toLp 2 (ψSec s).vec := by
        ext q
        change ∑ r : D × D, pauliMat (pauliProdStr P (rep w0)) q.1 r.1 * (1 : Matrix D D ℂ) q.2 r.2 *
            (∑ k : D, pauliMat (pauliProdStr P (rep w0)) r.1 k * (ψSec s).vec (k, r.2)) = (ψSec s).vec q
        rw [Fintype.sum_prod_type]
        have hinner : ∀ r₁ : D, ∑ r₂ : D, pauliMat (pauliProdStr P (rep w0)) q.1 r₁ * (1 : Matrix D D ℂ) q.2 r₂ *
            (∑ k : D, pauliMat (pauliProdStr P (rep w0)) r₁ k * (ψSec s).vec (k, r₂)) =
            pauliMat (pauliProdStr P (rep w0)) q.1 r₁ *
              (∑ k : D, pauliMat (pauliProdStr P (rep w0)) r₁ k * (ψSec s).vec (k, q.2)) := fun r₁ => by
          rw [Finset.sum_eq_single q.2]; · simp
          · intro r₂ _ hne; simp [Ne.symm hne]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        simp_rw [hinner, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hsq : ∀ k : D, ∑ r₁ : D, pauliMat (pauliProdStr P (rep w0)) q.1 r₁ *
            (pauliMat (pauliProdStr P (rep w0)) r₁ k * (ψSec s).vec (k, q.2)) =
            (1 : Matrix D D ℂ) q.1 k * (ψSec s).vec (k, q.2) := fun k => by
          have h1 := congrFun₂ (pauliMat_sq_one (pauliProdStr P (rep w0))) q.1 k
          rw [← h1, Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ => by ring
        simp_rw [hsq]
        rw [Finset.sum_eq_single q.1]; · simp
        · intro k _ hne; simp [Ne.symm hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rwa [heq_ψ] at hmul_inv
    -- Prove by induction on `k` that for EVERY `v ∈ Wᗮ`, `(slotInputState ... k).m *ᵥ v = 0`,
    -- and hence `(slotReplayState ... t).m *ᵥ v = 0`!
    have hconj_orth : ∀ (A : Matrix D D ℂ) (hA_alg : A ∈ pauliAlg P) (σ : MState (D × D)),
        (∀ v ∈ Wᗮ, σ.m *ᵥ v.ofLp = 0) →
        ∀ v ∈ Wᗮ, ((A ⊗ₖ (1 : Matrix D D ℂ)) * σ.m * (A ⊗ₖ (1 : Matrix D D ℂ))ᴴ) *ᵥ v.ofLp = 0 := by
      intro A hA_alg σ hσ v hv
      -- Show `Aᴴ ∈ pauliAlg P`: `pauliAlg P` is closed under conjugate transpose since every `pauliMat (P i)` is Hermitian!
      have hA_conj_mem : Aᴴ ∈ pauliAlg P := by
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hA_alg
        · rintro _ ⟨i, rfl⟩; rw [(pauliMat_hermitian (P i)).eq]; exact Algebra.subset_adjoin ⟨i, rfl⟩
        · intro c; simp [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul, (pauliAlg P).smul_mem, (pauliAlg P).one_mem]
        · intro X Y _ _ hX hY; rw [Matrix.conjTranspose_add]; exact (pauliAlg P).add_mem hX hY
        · intro X Y _ _ hX hY; rw [Matrix.conjTranspose_mul]; exact (pauliAlg P).mul_mem hY hX
      -- For any `v ∈ Wᗮ`, `(Aᴴ ⊗ I) v ∈ Wᗮ` because for `w ∈ W`, `⟨w, (Aᴴ ⊗ I) v⟩ = ⟨(A ⊗ I) w, v⟩ = 0`!
      have hAv_orth : WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix D D ℂ))ᴴ *ᵥ v.ofLp) ∈ Wᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        have hAw : WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ w.ofLp) ∈ W := hAlg_W_invar A hA_alg w hw
        have h0 := (Submodule.mem_orthogonal W v).mp hv _ hAw
        have hinner_eq : @inner ℂ _ _ w (WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix D D ℂ))ᴴ *ᵥ v.ofLp)) =
            @inner ℂ _ _ (WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ w.ofLp)) v := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec, dotProduct,
            Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', Pi.star_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hinner_eq]; exact h0
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h0 := hσ _ hAv_orth
      change (A ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ (σ.m *ᵥ ((A ⊗ₖ (1 : Matrix D D ℂ))ᴴ *ᵥ v.ofLp)) = 0
      rw [h0, Matrix.mulVec_zero]
    have hred_orth : ∀ (x : X) (r : ℝ) (σ : MState (D × D)),
        (∀ v ∈ Wᗮ, σ.m *ᵥ v.ofLp = 0) →
        ∀ v ∈ Wᗮ, (reducedDataState (liftF x) liftR lam σ r).m *ᵥ v.ofLp = 0 := by
      intro x r σ hσ v hv
      rw [reducedDataState_eq_avg, Matrix.smul_mulVec, Matrix.sum_mulVec]
      have hterm : ∀ z : QubitVec m,
          (unitaryEvol (branchH (liftF x) liftR lam z) r * σ.m *
            (unitaryEvol (branchH (liftF x) liftR lam z) r)ᴴ) *ᵥ v.ofLp = 0 := fun z => by
        rw [hU_lift x z r]
        exact hconj_orth _ (hU_mem x z r) σ hσ v hv
      simp [hterm, smul_zero]
    have hinput_orth : ∀ (x : X) (k : ℕ) (v : EuclideanSpace ℂ (D × D)), v ∈ Wᗮ →
        (slotInputState (liftF x) liftR lam (MState.pure (ψSec s)) k).m *ᵥ v.ofLp = 0 := by
      intro x k; induction k with
      | zero =>
          intro v hv; ext q
          change ∑ r : D × D, (ψSec s).vec q * star ((ψSec s).vec r) * v.ofLp r = 0
          have h0 := (Submodule.mem_orthogonal W v).mp hv _ hψ_mem
          have hdot : ∑ r : D × D, star ((ψSec s).vec r) * v.ofLp r = 0 := by
            simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h0
          have hfac : ∑ r : D × D, (ψSec s).vec q * star ((ψSec s).vec r) * v.ofLp r =
              (ψSec s).vec q * ∑ r : D × D, star ((ψSec s).vec r) * v.ofLp r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [hfac, hdot, mul_zero]
      | succ k ih =>
          intro v hv
          exact hred_orth x 1 _ (ih) v hv
    have hreplay_orth : ∀ (x : X) (v : EuclideanSpace ℂ (D × D)), v ∈ Wᗮ →
        (ρPurSec s x).m *ᵥ v.ofLp = 0 := by
      intro x v hv; ext q
      change ∑ r : D × D, (∫ u in (0 : ℝ)..1, (reducedDataState (liftF x) liftR lam
          (slotInputState (liftF x) liftR lam (MState.pure (ψSec s)) t) u).m q r) * v.ofLp r = 0
      have hcont_r : ∀ r : D × D, Continuous (fun u : ℝ =>
          (reducedDataState (liftF x) liftR lam
            (slotInputState (liftF x) liftR lam (MState.pure (ψSec s)) t) u).m q r * v.ofLp r) := fun r => by
        have h1 : ∀ u, (reducedDataState (liftF x) liftR lam
            (slotInputState (liftF x) liftR lam (MState.pure (ψSec s)) t) u).m q r =
            (((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) * ∑ z : QubitVec m,
              (mstateConj (unitaryEvol (branchH (liftF x) liftR lam z) u) (unitaryEvol_unitary _ u)
                (slotInputState (liftF x) liftR lam (MState.pure (ψSec s)) t)).m q r := fun u => by
          rw [reducedDataState_eq_avg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl
        simp_rw [h1]
        refine Continuous.mul (continuous_const.mul (continuous_finsetSum _ fun z _ => ?_)) continuous_const
        exact continuous_mstateConj_entry (branchH (liftF x) liftR lam z) _ q r
      simp_rw [← intervalIntegral.integral_mul_const]
      rw [← intervalIntegral.integral_finsetSum (fun r _ => (hcont_r r).intervalIntegrable 0 1)]
      have hpt0 : ∀ u : ℝ, ∑ r : D × D, (reducedDataState (liftF x) liftR lam
          (slotInputState (liftF x) liftR lam (MState.pure (ψSec s)) t) u).m q r * v.ofLp r = 0 := fun u =>
        congrFun (hred_orth x u _ (hinput_orth x t) v hv) q
      simp [hpt0]
    have hsupp : ∀ v ∈ Wᗮ, (mixMState p (ρPurSec s)).m *ᵥ v.ofLp = 0 := by
      intro v hv
      change (∑ x : X, ((p x : ℝ) : ℂ) • (ρPurSec s x).m) *ᵥ v.ofLp = 0
      rw [Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun x _ => by rw [Matrix.smul_mulVec, hreplay_orth x v hv, smul_zero]
    have hle := Sᵥₙ_le_log_of_support_dim (mixMState p (ρPurSec s)) W (Nat.one_le_pow _ _ (by norm_num)) hW_dim hsupp
    calc Sᵥₙ (mixMState p (ρPurSec s)) ≤ Real.log ((2 ^ (2 * d) : ℕ) : ℝ) := hle
      _ = Real.log ((2 : ℝ) ^ (2 * d)) := by push_cast; rfl
      _ = ((2 * d : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * d)
      _ = 2 * (d : ℝ) * Real.log 2 := by push_cast; ring
  -- Key Step 2: Assemble `ρFull x := cqState pSec (fun s => ρPurSec s x)`, bound `holevoInfo p ρFull ≤ 2 d ln 2`,
  -- and apply `qMutualInfo_strong_subadditivity` to discard `(Sec, purification)`!
  let ρFull : X → MState (Sec × (D × D)) := fun x => cqState pSec (fun s => ρPurSec s x)
  have hholevo_full : WeakMeasurement.holevoInfo p ρFull ≤ 2 * (d : ℝ) * Real.log 2 := by
    have hmix_eq : mixMState p ρFull = cqState pSec (fun s => mixMState p (ρPurSec s)) := by
      apply MState.ext_m; ext ⟨s₁, q₁⟩ ⟨s₂, q₂⟩
      change (∑ x : X, ((p x : ℝ) : ℂ) • blockDiagGen (fun s => ((pSec s : ℝ) : ℂ) • (ρPurSec s x).m)) (s₁, q₁) (s₂, q₂) =
        blockDiagGen (fun s => ((pSec s : ℝ) : ℂ) • (mixMState p (ρPurSec s)).m) (s₁, q₁) (s₂, q₂)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blockDiagGen, Matrix.of_apply]
      by_cases hs : s₁ = s₂
      · subst hs; simp only [↓reduceIte]
        have hmix_m : (mixMState p (ρPurSec s₁)).m q₁ q₂ = ∑ x : X, ((p x : ℝ) : ℂ) * (ρPurSec s₁ x).m q₁ q₂ := by
          change (∑ x : X, ((p x : ℝ) : ℂ) • (ρPurSec s₁ x).m) q₁ q₂ = _; simp [Matrix.sum_apply, Matrix.smul_apply]
        rw [hmix_m, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      · simp [hs]
    have hS_mix := cqState_Sᵥₙ pSec (fun s => mixMState p (ρPurSec s))
    have hS_x_ge : ∀ x : X, ∑ s : Sec, Real.negMulLog (pSec s : ℝ) ≤ Sᵥₙ (ρFull x) := fun x => by
      rw [cqState_Sᵥₙ pSec (fun s => ρPurSec s x)]
      have hnn : 0 ≤ ∑ s : Sec, (pSec s : ℝ) * Sᵥₙ (ρPurSec s x) :=
        Finset.sum_nonneg fun s _ => mul_nonneg (prob_nonneg pSec s) (Sᵥₙ_nonneg _)
      linarith
    have hsum_ge : ∑ s : Sec, Real.negMulLog (pSec s : ℝ) ≤ ∑ x : X, (p x : ℝ) * Sᵥₙ (ρFull x) := by
      calc ∑ s : Sec, Real.negMulLog (pSec s : ℝ)
          = ∑ x : X, (p x : ℝ) * (∑ s : Sec, Real.negMulLog (pSec s : ℝ)) := by
            rw [← Finset.sum_mul, p.normalized, one_mul]
        _ ≤ ∑ x : X, (p x : ℝ) * Sᵥₙ (ρFull x) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hS_x_ge x) (prob_nonneg p x)
    unfold WeakMeasurement.holevoInfo
    rw [hmix_eq, hS_mix]
    have hsec_sum : ∑ s : Sec, (pSec s : ℝ) * Sᵥₙ (mixMState p (ρPurSec s)) ≤ 2 * (d : ℝ) * Real.log 2 := by
      calc ∑ s : Sec, (pSec s : ℝ) * Sᵥₙ (mixMState p (ρPurSec s))
          ≤ ∑ s : Sec, (pSec s : ℝ) * (2 * (d : ℝ) * Real.log 2) := by
            refine Finset.sum_le_sum fun s _ => ?_
            by_cases hs : 0 < (pSec s : ℝ)
            · exact mul_le_mul_of_nonneg_left (hS_sec s hs) hs.le
            · have hp0 : (pSec s : ℝ) = 0 := le_antisymm (not_lt.mp hs) (prob_nonneg pSec s)
              rw [hp0, zero_mul, zero_mul]
        _ = 2 * (d : ℝ) * Real.log 2 := by rw [← Finset.sum_mul, pSec.normalized, one_mul]
    linarith
  -- Key Step 3: Reorder `Sec × (D × D) ≃ D × (Sec × D)` and show `(ρReord x).traceRight = ρ_dep x`!
  let eDrop : Sec × (D × D) ≃ D × (Sec × D) :=
    { toFun := fun ⟨s, d₁, d₂⟩ => (d₁, s, d₂)
      invFun := fun ⟨d₁, s, d₂⟩ => (s, d₁, d₂)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let ρReord : X → MState (D × (Sec × D)) := fun x => (ρFull x).relabel eDrop.symm
  -- Partial trace of `slotReplayState (liftF x) liftR lam (MState.pure (ψSec s)) t` over right `D` is `slotReplayState (F x) R lam (ωSec s) t`!
  have htrace_red : ∀ (x : X) (r : ℝ) (σ : MState (D × D)),
      (reducedDataState (liftF x) liftR lam σ r).traceRight =
        reducedDataState (F x) R lam σ.traceRight r := by
    intro x r σ; apply MState.ext_m; ext a b
    have htr_z : ∀ z : QubitVec m,
        ∑ c : D, (mstateConj (unitaryEvol (branchH (liftF x) liftR lam z) r) (unitaryEvol_unitary _ r) σ).m (a, c) (b, c) =
        (mstateConj (unitaryEvol (branchH (F x) R lam z) r) (unitaryEvol_unitary _ r) σ.traceRight).m a b := fun z => by
      change ∑ c : D, (unitaryEvol (branchH (liftF x) liftR lam z) r * σ.m *
          (unitaryEvol (branchH (liftF x) liftR lam z) r)ᴴ) (a, c) (b, c) = _
      rw [hU_lift x z r]
      set U := unitaryEvol (branchH (F x) R lam z) r
      simp only [Matrix.mul_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      have h1 : ∀ c : D, ∑ k₁ : D, ∑ k₂ : D,
          (∑ l₁ : D, ∑ l₂ : D, U a l₁ * (if c = l₂ then (1 : ℂ) else 0) * σ.m (l₁, l₂) (k₁, k₂)) *
            (Uᴴ k₁ b * (if k₂ = c then (1 : ℂ) else 0)) =
          ∑ k₁ : D, (∑ l₁ : D, U a l₁ * σ.m (l₁, c) (k₁, c)) * Uᴴ k₁ b := fun c => by
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_eq_single c]
        · simp only [↓reduceIte, mul_one]; congr 1
          refine Finset.sum_congr rfl fun l₁ _ => ?_
          rw [Finset.sum_eq_single c]; · simp
          · intro l₂ _ hne; simp [Ne.symm hne]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro k₂ _ hne; simp [hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have h2 : ∑ c : D, ∑ k₁ : D, ∑ k₂ : D,
          (∑ l₁ : D, ∑ l₂ : D, U a l₁ * (if c = l₂ then (1 : ℂ) else 0) * σ.m (l₁, l₂) (k₁, k₂)) *
            (Uᴴ k₁ b * (if k₂ = c then (1 : ℂ) else 0)) =
          ∑ c : D, ∑ k₁ : D, (∑ l₁ : D, U a l₁ * σ.m (l₁, c) (k₁, c)) * Uᴴ k₁ b :=
        Finset.sum_congr rfl fun c _ => h1 c
      change ∑ c : D, ∑ k₁ : D, ∑ k₂ : D,
          (∑ l₁ : D, ∑ l₂ : D, U a l₁ * (if c = l₂ then (1 : ℂ) else 0) * σ.m (l₁, l₂) (k₁, k₂)) *
            (Uᴴ k₁ b * (if k₂ = c then (1 : ℂ) else 0)) =
        ∑ k₁ : D, (∑ l₁ : D, U a l₁ * (∑ c : D, σ.m (l₁, c) (k₁, c))) * Uᴴ k₁ b
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [← Finset.sum_mul]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₁ _ => (Finset.mul_sum _ _ _).symm
    change ∑ c : D, (reducedDataState (liftF x) liftR lam σ r).m (a, c) (b, c) =
      (reducedDataState (F x) R lam σ.traceRight r).m a b
    rw [reducedDataState_eq_avg, reducedDataState_eq_avg]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun z _ => htr_z z
  have htrace_input : ∀ (x : X) (s : Sec) (k : ℕ),
      (slotInputState (liftF x) liftR lam (MState.pure (ψSec s)) k).traceRight =
        slotInputState (F x) R lam (ωSec s) k := by
    intro x s k; induction k with
    | zero => exact purifyState_traceRight (ωSec s)
    | succ k ih => simp only [slotInputState, htrace_red, ih]
  have htrace_sec : ∀ (x : X) (s : Sec),
      (ρPurSec s x).traceRight = slotReplayState (F x) R lam (ωSec s) t := by
    intro x s; apply MState.ext_m; ext a b
    change ∑ c : D, ∫ u in (0 : ℝ)..1, (reducedDataState (liftF x) liftR lam
        (slotInputState (liftF x) liftR lam (MState.pure (ψSec s)) t) u).m (a, c) (b, c) =
      ∫ u in (0 : ℝ)..1, (reducedDataState (F x) R lam (slotInputState (F x) R lam (ωSec s) t) u).m a b
    have hcont : ∀ c : D, Continuous (fun u : ℝ => (reducedDataState (liftF x) liftR lam
        (slotInputState (liftF x) liftR lam (MState.pure (ψSec s)) t) u).m (a, c) (b, c)) := fun c => by
      have h1 : ∀ u, (reducedDataState (liftF x) liftR lam
          (slotInputState (liftF x) liftR lam (MState.pure (ψSec s)) t) u).m (a, c) (b, c) =
          (((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) * ∑ z : QubitVec m,
            (mstateConj (unitaryEvol (branchH (liftF x) liftR lam z) u) (unitaryEvol_unitary _ u)
              (slotInputState (liftF x) liftR lam (MState.pure (ψSec s)) t)).m (a, c) (b, c) := fun u => by
        rw [reducedDataState_eq_avg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl
      simp_rw [h1]
      refine continuous_const.mul (continuous_finsetSum _ fun z _ => ?_)
      exact continuous_mstateConj_entry (branchH (liftF x) liftR lam z) _ (a, c) (b, c)
    rw [← intervalIntegral.integral_finsetSum (fun c _ => (hcont c).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have h1 := congrFun₂ (congrArg MState.m (htrace_red x u (slotInputState (liftF x) liftR lam (MState.pure (ψSec s)) t))) a b
    rwa [htrace_input x s t] at h1
  -- Show `(ρReord x).traceRight = ρ_dep x` via commutation of `Psec s` with `unitaryEvol (branchH ...)`!
  have hdephase_red : ∀ (x : X) (r : ℝ) (σ : MState D),
      dephaseCentral P (reducedDataState (F x) R lam σ r) =
        reducedDataState (F x) R lam (dephaseCentral P σ) r := by
    intro x r σ; apply MState.ext_m
    change ∑ s : Sec, Psec s * (reducedDataState (F x) R lam σ r).m * Psec s =
      (reducedDataState (F x) R lam (dephaseCentral P σ) r).m
    rw [reducedDataState_eq_avg, reducedDataState_eq_avg]
    have hterm : ∀ s : Sec, Psec s * ((((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) • ∑ z : QubitVec m,
        (mstateConj (unitaryEvol (branchH (F x) R lam z) r) (unitaryEvol_unitary _ r) σ).m) * Psec s =
        (((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) • ∑ z : QubitVec m,
          (unitaryEvol (branchH (F x) R lam z) r * (Psec s * σ.m * Psec s) *
            (unitaryEvol (branchH (F x) R lam z) r)ᴴ) := fun s => by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun z _ => ?_
      set U := unitaryEvol (branchH (F x) R lam z) r
      have hcommU : U * Psec s = Psec s * U := hcomm_alg U (hU_mem x z r) s
      have hcommU_dag : Psec s * Uᴴ = Uᴴ * Psec s := by
        have hPH : (Psec s)ᴴ = Psec s := (hPsec.1 s).eq
        have := congrArg Matrix.conjTranspose hcommU
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH] at this
        exact this
      change Psec s * (U * σ.m * Uᴴ) * Psec s = U * (Psec s * σ.m * Psec s) * Uᴴ
      calc Psec s * (U * σ.m * Uᴴ) * Psec s
          = (Psec s * U) * σ.m * (Uᴴ * Psec s) := by simp [Matrix.mul_assoc]
        _ = (U * Psec s) * σ.m * (Psec s * Uᴴ) := by rw [← hcommU, ← hcommU_dag]
        _ = U * (Psec s * σ.m * Psec s) * Uᴴ := by simp [Matrix.mul_assoc]
    have hsum_eq : ∑ s : Sec, Psec s * ((((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) • ∑ z : QubitVec m,
        unitaryEvol (branchH (F x) R lam z) r * σ.m * (unitaryEvol (branchH (F x) R lam z) r)ᴴ) * Psec s =
        ∑ s : Sec, (((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) • ∑ z : QubitVec m,
          (unitaryEvol (branchH (F x) R lam z) r * (Psec s * σ.m * Psec s) *
            (unitaryEvol (branchH (F x) R lam z) r)ᴴ) :=
      Finset.sum_congr rfl fun s _ => hterm s
    rw [hsum_eq, ← Finset.smul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun z _ => ?_
    change ∑ s : Sec, unitaryEvol (branchH (F x) R lam z) r * (Psec s * σ.m * Psec s) *
        (unitaryEvol (branchH (F x) R lam z) r)ᴴ =
      unitaryEvol (branchH (F x) R lam z) r * (∑ s : Sec, Psec s * σ.m * Psec s) *
        (unitaryEvol (branchH (F x) R lam z) r)ᴴ
    rw [Matrix.mul_sum, Matrix.sum_mul]
  have hdephase_input : ∀ (x : X) (k : ℕ),
      dephaseCentral P (slotInputState (F x) R lam ω k) =
        slotInputState (F x) R lam (dephaseCentral P ω) k := by
    intro x k; induction k with
    | zero => rfl
    | succ k ih => simp only [slotInputState, hdephase_red, ih]
  have hdephase_replay : ∀ x : X,
      (ρ_dep x).m = (slotReplayState (F x) R lam (dephaseCentral P ω) t).m := by
    intro x; ext a b
    change (∑ s : Sec, Psec s * (slotReplayState (F x) R lam ω t).m * Psec s) a b =
      ∫ u in (0 : ℝ)..1, (reducedDataState (F x) R lam (slotInputState (F x) R lam (dephaseCentral P ω) t) u).m a b
    have hcont : ∀ c c', Continuous (fun u : ℝ =>
        (reducedDataState (F x) R lam (slotInputState (F x) R lam ω t) u).m c c') := fun c c' => by
      have h1 : ∀ u, (reducedDataState (F x) R lam (slotInputState (F x) R lam ω t) u).m c c' =
          (((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) * ∑ z : QubitVec m,
            (mstateConj (unitaryEvol (branchH (F x) R lam z) u) (unitaryEvol_unitary _ u)
              (slotInputState (F x) R lam ω t)).m c c' := fun u => by
        rw [reducedDataState_eq_avg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl
      simp_rw [h1]
      refine continuous_const.mul (continuous_finsetSum _ fun z _ => ?_)
      exact continuous_mstateConj_entry (branchH (F x) R lam z) _ c c'
    simp only [Matrix.sum_apply, Matrix.mul_apply]
    change ∑ s : Sec, ∑ k : D, (∑ l : D, Psec s a l * (∫ u in (0 : ℝ)..1,
        (reducedDataState (F x) R lam (slotInputState (F x) R lam ω t) u).m l k)) * Psec s k b = _
    have hpull : ∀ s : Sec, ∑ k : D, (∑ l : D, Psec s a l * (∫ u in (0 : ℝ)..1,
          (reducedDataState (F x) R lam (slotInputState (F x) R lam ω t) u).m l k)) * Psec s k b =
        ∫ u in (0 : ℝ)..1, (Psec s * (reducedDataState (F x) R lam (slotInputState (F x) R lam ω t) u).m * Psec s) a b := fun s => by
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      have hint_kl : ∀ k l : D, IntervalIntegrable
          (fun u => Psec s a l * (reducedDataState (F x) R lam (slotInputState (F x) R lam ω t) u).m l k * Psec s k b)
          MeasureTheory.volume 0 1 := fun k l =>
        ((continuous_const.mul (hcont l k)).mul continuous_const).intervalIntegrable 0 1
      have hint_k : ∀ k : D, IntervalIntegrable
          (fun u => ∑ l : D, Psec s a l * (reducedDataState (F x) R lam (slotInputState (F x) R lam ω t) u).m l k * Psec s k b)
          MeasureTheory.volume 0 1 := fun k =>
        (continuous_finsetSum _ fun l _ => (continuous_const.mul (hcont l k)).mul continuous_const).intervalIntegrable 0 1
      rw [intervalIntegral.integral_finsetSum (fun k _ => hint_k k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun l _ => hint_kl k l)]
      refine Finset.sum_congr rfl fun l _ => by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    simp_rw [hpull]
    have hint_s : ∀ s : Sec, IntervalIntegrable
        (fun u => (Psec s * (reducedDataState (F x) R lam (slotInputState (F x) R lam ω t) u).m * Psec s) a b)
        MeasureTheory.volume 0 1 := fun s => by
      have hrew : (fun u => (Psec s * (reducedDataState (F x) R lam (slotInputState (F x) R lam ω t) u).m * Psec s) a b) =
          fun u => ∑ k : D, ∑ l : D, Psec s a l * (reducedDataState (F x) R lam (slotInputState (F x) R lam ω t) u).m l k * Psec s k b :=
        funext fun u => by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_apply, Finset.sum_mul]
      rw [hrew]
      exact (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
        (continuous_const.mul (hcont l k)).mul continuous_const).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_finsetSum (fun s _ => hint_s s)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have h1 := congrFun₂ (congrArg MState.m (hdephase_red x u (slotInputState (F x) R lam ω t))) a b
    rw [hdephase_input x t] at h1
    change (∑ s : Sec, Psec s * (reducedDataState (F x) R lam (slotInputState (F x) R lam ω t) u).m * Psec s) a b = _ at h1
    simpa only [Matrix.sum_apply] using h1
  -- Linear expansion of `slotReplayState` in the initial state `dephaseCentral P ω = ∑ s, pSec s • ωSec s`!
  have hdephase_mix : (dephaseCentral P ω).m = ∑ s : Sec, ((pSec s : ℝ) : ℂ) • (ωSec s).m := by
    simp_rw [hωSec_mul]; rfl
  have hred_lin : ∀ (x : X) (r : ℝ) (σs : Sec → MState D) (σ_sum : MState D),
      σ_sum.m = ∑ s : Sec, ((pSec s : ℝ) : ℂ) • (σs s).m →
      (reducedDataState (F x) R lam σ_sum r).m =
        ∑ s : Sec, ((pSec s : ℝ) : ℂ) • (reducedDataState (F x) R lam (σs s) r).m := by
    intro x r σs σ_sum hlin
    rw [reducedDataState_eq_avg]
    simp_rw [reducedDataState_eq_avg]
    have hsw : ∀ s : Sec, ((pSec s : ℝ) : ℂ) • ((((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) • ∑ z : QubitVec m,
        unitaryEvol (branchH (F x) R lam z) r * (σs s).m * (unitaryEvol (branchH (F x) R lam z) r)ᴴ) =
        (((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) • ∑ z : QubitVec m, ((pSec s : ℝ) : ℂ) •
          (unitaryEvol (branchH (F x) R lam z) r * (σs s).m * (unitaryEvol (branchH (F x) R lam z) r)ᴴ) := fun s => by
      rw [smul_comm, Finset.smul_sum]
    simp_rw [hsw]
    rw [← Finset.smul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    change unitaryEvol (branchH (F x) R lam z) r * σ_sum.m * (unitaryEvol (branchH (F x) R lam z) r)ᴴ =
      ∑ s : Sec, ((pSec s : ℝ) : ℂ) • (unitaryEvol (branchH (F x) R lam z) r * (σs s).m *
        (unitaryEvol (branchH (F x) R lam z) r)ᴴ)
    rw [hlin, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  have hinput_lin : ∀ (x : X) (k : ℕ),
      (slotInputState (F x) R lam (dephaseCentral P ω) k).m =
        ∑ s : Sec, ((pSec s : ℝ) : ℂ) • (slotInputState (F x) R lam (ωSec s) k).m := by
    intro x k; induction k with
    | zero => exact hdephase_mix
    | succ k ih => exact hred_lin x 1 _ _ ih
  have htrace_eq : ∀ x : X, (ρReord x).traceRight = ρ_dep x := by
    intro x; apply MState.ext_m; ext a b
    rw [hdephase_replay x]
    change ∑ sd : Sec × D, (cqState pSec (fun s => ρPurSec s x)).m (sd.1, a, sd.2) (sd.1, b, sd.2) =
      ∫ u in (0 : ℝ)..1, (reducedDataState (F x) R lam (slotInputState (F x) R lam (dephaseCentral P ω) t) u).m a b
    rw [Fintype.sum_prod_type]
    have h1 : ∀ s : Sec, ∑ d₂ : D, (cqState pSec (fun s' => ρPurSec s' x)).m (s, a, d₂) (s, b, d₂) =
        ((pSec s : ℝ) : ℂ) * (slotReplayState (F x) R lam (ωSec s) t).m a b := fun s => by
      change ∑ d₂ : D, (if s = s then ((pSec s : ℝ) : ℂ) * (ρPurSec s x).m (a, d₂) (b, d₂) else 0) = _
      simp only [↓reduceIte, ← Finset.mul_sum]
      congr 1
      change (ρPurSec s x).traceRight.m a b = _
      exact congrFun₂ (congrArg MState.m (htrace_sec x s)) a b
    simp_rw [h1]
    have hcont_s : ∀ s : Sec, Continuous (fun u : ℝ =>
        ((pSec s : ℝ) : ℂ) * (reducedDataState (F x) R lam (slotInputState (F x) R lam (ωSec s) t) u).m a b) := fun s => by
      have h2 : ∀ u, (reducedDataState (F x) R lam (slotInputState (F x) R lam (ωSec s) t) u).m a b =
          (((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) * ∑ z : QubitVec m,
            (mstateConj (unitaryEvol (branchH (F x) R lam z) u) (unitaryEvol_unitary _ u)
              (slotInputState (F x) R lam (ωSec s) t)).m a b := fun u => by
        rw [reducedDataState_eq_avg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl
      simp_rw [h2]
      refine continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun z _ => ?_))
      exact continuous_mstateConj_entry (branchH (F x) R lam z) _ a b
    have hpull : ∀ s : Sec, ((pSec s : ℝ) : ℂ) * (slotReplayState (F x) R lam (ωSec s) t).m a b =
        ∫ u in (0 : ℝ)..1, ((pSec s : ℝ) : ℂ) *
          (reducedDataState (F x) R lam (slotInputState (F x) R lam (ωSec s) t) u).m a b := fun s =>
      (intervalIntegral.integral_const_mul _ _).symm
    simp_rw [hpull]
    rw [← intervalIntegral.integral_finsetSum (fun s _ => (hcont_s s).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hlin := congrFun₂ (hred_lin x u _ _ (hinput_lin x t)) a b
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hlin.symm
  have hcq_trace : (cqState p ρReord).assoc'.traceRight = cqState p ρ_dep := by
    apply MState.ext_m; ext ⟨x₁, a⟩ ⟨x₂, b⟩
    change ∑ sd : Sec × D, (if x₁ = x₂ then ((p x₁ : ℝ) : ℂ) * (ρReord x₁).m (a, sd) (b, sd) else 0) =
      if x₁ = x₂ then ((p x₁ : ℝ) : ℂ) * (ρ_dep x₁).m a b else 0
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte, ← Finset.mul_sum]
      congr 1
      change (ρReord x₁).traceRight.m a b = _
      exact congrFun₂ (congrArg MState.m (htrace_eq x₁)) a b
    · simp [hx]
  have hcq_reord_mi : qMutualInfo (cqState p ρReord) = WeakMeasurement.holevoInfo p ρFull := by
    rw [qMutualInfo_cqState_eq_holevoInfo]
    unfold WeakMeasurement.holevoInfo
    have hmix_reord : mixMState p ρReord = (mixMState p ρFull).relabel eDrop.symm := by
      apply MState.ext_m; ext u v
      change (∑ x : X, ((p x : ℝ) : ℂ) • (ρFull x).m.submatrix eDrop.symm eDrop.symm) u v =
        (∑ x : X, ((p x : ℝ) : ℂ) • (ρFull x).m) (eDrop.symm u) (eDrop.symm v)
      simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]
    rw [hmix_reord, Sᵥₙ_relabel]
    congr 1; refine Finset.sum_congr rfl fun x _ => by
      rw [show ρReord x = (ρFull x).relabel eDrop.symm from rfl, Sᵥₙ_relabel]
  have hssa := qMutualInfo_strong_subadditivity (cqState p ρReord)
  rw [hcq_trace, hcq_reord_mi, qMutualInfo_cqState_eq_holevoInfo] at hssa
  exact hssa.trans hholevo_full

end CentralPauliMixedHolevo

/-! ## Section 2: Generic `FeedbackProtocol → AdaptiveBatchProtocol` Bridge & Proposition E.1 (`prop_one_transition`) -/

section OneTransition

/-! ### 2.1 Generic Bridge from `FeedbackProtocol` to `AdaptiveBatchProtocol` -/

/-- Pullback of `bellPOVM` symmetry: `(bellPOVM n).measure (σ ⊗ᴹ ρ) = (bellPOVM n).measure (ρ ⊗ᴹ σ)`. -/
lemma bellPOVM_measure_swap {n : ℕ} (ρ σ : MState (QubitVec n)) :
    (bellPOVM n).measure (σ ⊗ᴹ ρ) = (bellPOVM n).measure (ρ ⊗ᴹ σ) := by
  -- Both sides evaluate `Re Tr(|bellBasisKet x⟩⟨bellBasisKet x| (· ⊗ ·))`; swapping registers maps `bell1Vec o (b, a) = ± bell1Vec o (a, b)`
  have h1 : ∀ (o : Qubit × Qubit) (a b : Qubit),
      bell1Vec o (b, a) = (if o = (1, 1) then (-1 : ℂ) else 1) * bell1Vec o (a, b) := by
    intro o a b
    rcases o with ⟨o₁, o₂⟩
    fin_cases o₁ <;> fin_cases o₂ <;> fin_cases a <;> fin_cases b <;>
      (dsimp [bell1Vec]; try norm_num)
  have hket_swap : ∀ (x : Fin n → Qubit × Qubit) (a b : QubitVec n),
      (bellBasisKet n x).vec (b, a) =
        (∏ j : Fin n, if x j = (1, 1) then (-1 : ℂ) else 1) * (bellBasisKet n x).vec (a, b) := by
    intro x a b
    change ∏ j : Fin n, bell1Vec (x j) (b j, a j) =
      (∏ j : Fin n, if x j = (1, 1) then (-1 : ℂ) else 1) * (∏ j : Fin n, bell1Vec (x j) (a j, b j))
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => h1 (x j) (a j) (b j)
  ext x
  set sgn : ℂ := ∏ j : Fin n, if x j = (1, 1) then (-1 : ℂ) else 1
  have hsgn_sq : sgn * star sgn = 1 := by
    dsimp only [sgn]
    rw [star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => by split_ifs <;> simp
  change Complex.re (((bellPOVM n).mats x).mat * (σ ⊗ᴹ ρ).m).trace =
    Complex.re (((bellPOVM n).mats x).mat * (ρ ⊗ᴹ σ).m).trace
  congr 1
  simp only [bellPOVM, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  change (bellBasisKet n x).vec (a₂, a₁) * star ((bellBasisKet n x).vec (b₂, b₁)) * (σ.m b₂ a₂ * ρ.m b₁ a₁) =
    (bellBasisKet n x).vec (a₁, a₂) * star ((bellBasisKet n x).vec (b₁, b₂)) * (ρ.m b₁ a₁ * σ.m b₂ a₂)
  rw [hket_swap x a₁ a₂, hket_swap x b₁ b₂, star_mul']
  calc (sgn * (bellBasisKet n x).vec (a₁, a₂)) * (star sgn * star ((bellBasisKet n x).vec (b₁, b₂))) *
          (σ.m b₂ a₂ * ρ.m b₁ a₁)
      = (sgn * star sgn) * ((bellBasisKet n x).vec (a₁, a₂) * star ((bellBasisKet n x).vec (b₁, b₂)) *
          (ρ.m b₁ a₁ * σ.m b₂ a₂)) := by ring
    _ = _ := by rw [hsgn_sq, one_mul]

/-- Uniform offset cell draw `(q : Fin S) → Fin (M_shot q)` using `0` quantum copies! -/
def offsetCellsProto {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    (S : ℕ) → (M_s : Fin S → ℕ) → (∀ q, 0 < M_s q) →
      AdaptiveBatchProtocol d (∀ q : Fin S, Fin (M_s q)) B
  | 0, _, _ => .halt (fun q => Fin.elim0 q)
  | S + 1, M_s, hM =>
      have : Nonempty (Fin (M_s (Fin.last S))) := ⟨⟨0, hM (Fin.last S)⟩⟩
      protoBind (offsetCellsProto S (fun q => M_s q.castSucc) (fun q => hM q.castSucc)) fun pref =>
        protoMap (fun last => Fin.snoc pref last)
          (protoConstRand (hM (Fin.last S)) (unifProb (α := Fin (M_s (Fin.last S)))))

lemma offsetCellsProto_copies {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q)
      (τ : AdaptiveBatchProtocol.Transcript (offsetCellsProto (d := d) (B := B) S M_s hM)),
      AdaptiveBatchProtocol.transcriptCopies τ = 0
  | 0, _, _, _ => rfl
  | S + 1, M_s, hM, τ => by
      dsimp only [offsetCellsProto] at τ ⊢
      rw [protoBind_transcriptCopies,
        offsetCellsProto_copies S _ _ _, protoMap_transcriptCopies, protoConstRand_copies]

lemma offsetCellsProto_outputLaw {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q)
      (sup : AdaptiveBatchProtocol.BatchSupply d B) (c : ∀ q : Fin S, Fin (M_s q)),
      (AdaptiveBatchProtocol.outputLaw (offsetCellsProto (d := d) (B := B) S M_s hM) sup c : ℝ) =
        ∏ q : Fin S, (1 / (M_s q : ℝ))
  | 0, _, _, _, c => by
      have hc : c = (fun q => Fin.elim0 q) := funext fun q => Fin.elim0 q
      subst hc
      rw [AdaptiveBatchProtocol.outputLaw, probMap_apply, Fin.prod_univ_zero]
      simp only [Finset.sum_filter]
      change ∑ τ : PUnit, (if (fun q : Fin 0 => Fin.elim0 q) = (fun q => Fin.elim0 q) then
        (ProbDistribution.constant PUnit.unit τ : ℝ) else 0) = 1
      simp only [↓reduceIte, Fintype.sum_unique, probConst_self]
  | S + 1, M_s, hM, sup, c => by
      classical
      have : Nonempty (Fin (M_s (Fin.last S))) := ⟨⟨0, hM (Fin.last S)⟩⟩
      have h1 : (AdaptiveBatchProtocol.outputLaw (offsetCellsProto (d := d) (B := B) (S + 1) M_s hM) sup c : ℝ) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw (offsetCellsProto (S + 1) M_s hM) sup)
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = c) := by
        simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent]
      rw [h1, offsetCellsProto, protoBind_probEvent_out (E := fun y => y = c)]
      let cInit : ∀ q : Fin S, Fin (M_s q.castSucc) := fun q => c q.castSucc
      have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript
            (offsetCellsProto (d := d) (B := B) S (fun q => M_s q.castSucc) (fun q => hM q.castSucc)),
          probEvent (AdaptiveBatchProtocol.transcriptLaw
            (protoMap (fun last => Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁) last)
              (protoConstRand (hM (Fin.last S)) (unifProb (α := Fin (M_s (Fin.last S)))))) sup)
            (fun τ₂ => AdaptiveBatchProtocol.transcriptOut τ₂ = c) =
          (if AdaptiveBatchProtocol.transcriptOut τ₁ = cInit then (1 : ℝ) else 0) *
            (1 / (M_s (Fin.last S) : ℝ)) := by
        intro τ₁
        rw [protoMap_probEvent_out (E := fun y => y = c)]
        by_cases hpre : AdaptiveBatchProtocol.transcriptOut τ₁ = cInit
        · simp only [hpre, ↓reduceIte, one_mul]
          have hiff : ∀ last : Fin (M_s (Fin.last S)), Fin.snoc cInit last = c ↔ last = c (Fin.last S) := fun last => by
            constructor
            · intro h; have := congrFun h (Fin.last S); simpa [Fin.snoc] using this
            · rintro rfl; funext q; refine Fin.lastCases ?_ ?_ q <;> simp [Fin.snoc, cInit]
          have heq := protoConstRand_outputLaw (d := d) (B := B) (hM (Fin.last S))
            (unifProb (α := Fin (M_s (Fin.last S)))) sup
          have he := congrArg (fun p => (p (c (Fin.last S)) : ℝ)) heq
          have hun : (unifProb (α := Fin (M_s (Fin.last S))) (c (Fin.last S)) : ℝ) = 1 / (M_s (Fin.last S) : ℝ) := by
            change (Fintype.card (Fin (M_s (Fin.last S))) : ℝ)⁻¹ = _; simp [one_div]
          rw [hun] at he
          simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent, hiff] using he
        · simp only [hpre, ↓reduceIte, zero_mul]
          have hne : ∀ last : Fin (M_s (Fin.last S)), Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁) last ≠ c :=
            fun last heq => hpre (funext fun q => by have := congrFun heq q.castSucc; simpa [Fin.snoc, cInit] using this)
          simp [probEvent, hne]
      simp_rw [hinner]
      rw [probExpect_mul_const]
      have hpref : probExpect (AdaptiveBatchProtocol.transcriptLaw
            (offsetCellsProto (d := d) (B := B) S (fun q => M_s q.castSucc) (fun q => hM q.castSucc)) sup)
          (fun τ₁ => if AdaptiveBatchProtocol.transcriptOut τ₁ = cInit then (1 : ℝ) else 0) =
          (AdaptiveBatchProtocol.outputLaw (offsetCellsProto S (fun q => M_s q.castSucc) (fun q => hM q.castSucc))
            sup cInit : ℝ) := by
        rw [← probEvent_eq_expect]
        simp only [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent, Finset.sum_filter]
      rw [hpref, offsetCellsProto_outputLaw S _ _ sup cInit, Fin.prod_univ_castSucc]

/-- Build an `AdaptiveBatchProtocol` executing a dependent path of `K` adaptive steps whose
    step-`k` protocol depends on the prefix `DepPrefix α k`. -/
def depPathBatchProto {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepProto : ∀ k : ℕ, DepPrefix α k → AdaptiveBatchProtocol d (α k) B) :
    (K : ℕ) → AdaptiveBatchProtocol d (DepPrefix α K) B
  | 0 => .halt ()
  | K + 1 =>
      protoBind (depPathBatchProto α stepProto K) fun pref =>
        protoMap (fun out => (pref, out)) (stepProto K pref)

lemma depPathBatchProto_copies_le {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepProto : ∀ k : ℕ, DepPrefix α k → AdaptiveBatchProtocol d (α k) B)
    (C : ℕ → ℕ)
    (hC : ∀ k pref τ, AdaptiveBatchProtocol.transcriptCopies (P := stepProto k pref) τ ≤ C k) :
    ∀ (K : ℕ) (τ : AdaptiveBatchProtocol.Transcript (depPathBatchProto α stepProto K)),
      AdaptiveBatchProtocol.transcriptCopies τ ≤ ∑ k ∈ Finset.range K, C k
  | 0, _ => by simp [depPathBatchProto, AdaptiveBatchProtocol.transcriptCopies]
  | K + 1, τ => by
      rw [Finset.sum_range_succ]
      refine transcriptCopies_le_nat_of_proto_eq (P₁ := depPathBatchProto α stepProto (K + 1))
        (P₂ := protoBind (depPathBatchProto α stepProto K)
          (fun pref => protoMap (β := DepPrefix α (K + 1)) (fun out => (pref, out)) (stepProto K pref))) rfl _ ?_ τ
      exact protoBind_transcriptCopies_le _ _ (depPathBatchProto_copies_le α stepProto C hC K)
        (fun pref τ' => (protoMap_transcriptCopies (β := DepPrefix α (K + 1)) (fun out => (pref, out)) (stepProto K pref) τ').le.trans (hC K pref _))

lemma depPathBatchProto_outputLaw {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (stepProto : ∀ k : ℕ, DepPrefix α k → AdaptiveBatchProtocol d (α k) B)
    (kern : ∀ k : ℕ, DepPrefix α k → ProbDistribution (α k))
    (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (hmatch : ∀ k pref, AdaptiveBatchProtocol.outputLaw (stepProto k pref) sup = kern k pref) :
    ∀ K : ℕ, AdaptiveBatchProtocol.outputLaw (depPathBatchProto α stepProto K) sup = depPathLaw kern K
  | 0 => by
      ext h; cases h
      change (probMap AdaptiveBatchProtocol.transcriptOut
        (AdaptiveBatchProtocol.transcriptLaw (.halt ()) sup) () : ℝ) = (ProbDistribution.constant () () : ℝ)
      rw [probMap_apply]
      simp only [Finset.sum_filter]
      change ∑ τ : PUnit, (if (() : Unit) = () then (ProbDistribution.constant PUnit.unit τ : ℝ) else 0) = _
      simp only [↓reduceIte, Fintype.sum_unique, probConst_self]
  | K + 1 => by
      classical
      ext ⟨pref, out⟩
      change (AdaptiveBatchProtocol.outputLaw (protoBind (depPathBatchProto α stepProto K) fun pref =>
          protoMap (fun out => (pref, out)) (stepProto K pref)) sup (pref, out) : ℝ) = _
      have h1 : (AdaptiveBatchProtocol.outputLaw (protoBind (depPathBatchProto α stepProto K) fun pref =>
          protoMap (fun out => (pref, out)) (stepProto K pref)) sup (pref, out) : ℝ) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw (protoBind (depPathBatchProto α stepProto K) fun pref =>
            protoMap (fun out => (pref, out)) (stepProto K pref)) sup)
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = (pref, out)) := by
        rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]; rfl
      rw [h1, protoBind_probEvent_out (E := fun y => y = (pref, out))]
      have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (depPathBatchProto α stepProto K),
          probEvent (AdaptiveBatchProtocol.transcriptLaw
            (protoMap (fun o => (AdaptiveBatchProtocol.transcriptOut τ₁, o))
              (stepProto K (AdaptiveBatchProtocol.transcriptOut τ₁))) sup)
            (fun τ₂ => AdaptiveBatchProtocol.transcriptOut τ₂ = (pref, out)) =
          (if AdaptiveBatchProtocol.transcriptOut τ₁ = pref then (1 : ℝ) else 0) *
            (kern K pref out : ℝ) := by
        intro τ₁
        rw [protoMap_probEvent_out (E := fun y => y = (pref, out))]
        by_cases hpre : AdaptiveBatchProtocol.transcriptOut τ₁ = pref
        · simp only [hpre, ↓reduceIte, one_mul]
          rw [probEvent_eq_of_proto_eq (congrArg (stepProto K) hpre) sup (fun o => (pref, o) = (pref, out))]
          have hiff : ∀ o : α K, (pref, o) = (pref, out) ↔ o = out := fun o => by simp
          have he := congrArg (fun p => (p out : ℝ)) (hmatch K pref)
          simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent, hiff] using he
        · simp only [hpre, ↓reduceIte, zero_mul]
          have hne : ∀ o : α K, (AdaptiveBatchProtocol.transcriptOut τ₁, o) ≠ (pref, out) :=
            fun o heq => hpre (congrArg Prod.fst heq)
          simp [probEvent, hne]
      simp_rw [hinner]
      rw [probExpect_mul_const]
      have hpref : probExpect (AdaptiveBatchProtocol.transcriptLaw (depPathBatchProto α stepProto K) sup)
          (fun τ₁ => if AdaptiveBatchProtocol.transcriptOut τ₁ = pref then (1 : ℝ) else 0) =
          (AdaptiveBatchProtocol.outputLaw (depPathBatchProto α stepProto K) sup pref : ℝ) := by
        rw [← probEvent_eq_expect]; simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent]
      rw [hpref, depPathBatchProto_outputLaw α stepProto kern sup hmatch K]
      rfl

/-! ### 2.2 Bridge from `condExpectSq` to `signFullMean` for `hnoise_cond` -/

/-- Exact bridge: for any `Q : ProbDistribution (Fin S → Bool)` obtained as `probMap φ P_src`,
    `E_Q[(signFullMean Q q Y_{-q})^2] = condExpectSq P_src (fun a => signVal (φ a q)) (fun a j => φ a j.1)`. -/
lemma signFullMean_sq_eq_condExpectSq {α : Type*} [Fintype α] {S : ℕ}
    (P_src : ProbDistribution α) (φ : α → Fin S → Bool) (q : Fin S) :
    let Q := probMap φ P_src
    probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2) =
      condExpectSq P_src (fun a => signVal (φ a q)) (fun a (j : {j : Fin S // j ≠ q}) => φ a j.1) := by
  classical
  intro Q
  -- Compare `signFullMean Q q y_rest` with `condMean P_src (fun a => signVal (φ a q)) (fun a j => φ a j.1) y_rest`
  let Z : α → ({j : Fin S // j ≠ q} → Bool) := fun a j => φ a j.1
  let f : α → ℝ := fun a => signVal (φ a q)
  have hcm_eq : ∀ (y_rest : {j : Fin S // j ≠ q} → Bool),
      signFullMean Q q y_rest = condMean P_src f Z y_rest := by
    intro y_rest
    let y0 : Fin S → Bool := fun j => if h : j = q then false else y_rest ⟨j, h⟩
    let y1 : Fin S → Bool := fun j => if h : j = q then true else y_rest ⟨j, h⟩
    have hsplit : ∀ a : α, (Z a = y_rest) ↔ (φ a = y0 ∨ φ a = y1) := fun a => by
      constructor
      · intro hz
        cases hq : φ a q with
        | false =>
            left; funext j; by_cases hj : j = q
            · subst hj; simp [y0, hq]
            · simp only [y0, dite_eq_right hj]; exact congrFun hz ⟨j, hj⟩
        | true =>
            right; funext j; by_cases hj : j = q
            · subst hj; simp [y1, hq]
            · simp only [y1, dite_eq_right hj]; exact congrFun hz ⟨j, hj⟩
      · rintro (h0 | h1)
        · funext ⟨j, hj⟩; simp [Z, h0, y0, hj]
        · funext ⟨j, hj⟩; simp [Z, h1, y1, hj]
    have hdisj : y0 ≠ y1 := fun h => by have := congrFun h q; simp [y0, y1] at this
    have hp0 : (Q y0 : ℝ) = ∑ a ∈ Finset.univ.filter (fun a => φ a = y0), (P_src a : ℝ) := by
      simp [Q, probMap_apply]
    have hp1 : (Q y1 : ℝ) = ∑ a ∈ Finset.univ.filter (fun a => φ a = y1), (P_src a : ℝ) := by
      simp [Q, probMap_apply]
    have hden : probEvent P_src (fun a => Z a = y_rest) = (Q y0 : ℝ) + (Q y1 : ℝ) := by
      rw [hp0, hp1, ← Finset.sum_union (Finset.disjoint_filter.mpr fun a _ h0 h1 => hdisj (h0.symm.trans h1))]
      unfold probEvent
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, hsplit]
    have hnum : ∑ a ∈ Finset.univ.filter (fun a => Z a = y_rest), (P_src a : ℝ) * f a =
        (Q y1 : ℝ) - (Q y0 : ℝ) := by
      have hfil : Finset.univ.filter (fun a => Z a = y_rest) =
          Finset.univ.filter (fun a => φ a = y0) ∪ Finset.univ.filter (fun a => φ a = y1) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, hsplit]
      rw [hfil, Finset.sum_union (Finset.disjoint_filter.mpr fun a _ h0 h1 => hdisj (h0.symm.trans h1))]
      have hs0 : ∑ a ∈ Finset.univ.filter (fun a => φ a = y0), (P_src a : ℝ) * f a = -(Q y0 : ℝ) := by
        rw [hp0, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hfa : f a = -1 := by
          have := congrFun (Finset.mem_filter.mp ha).2 q
          simp [f, this, y0, signVal]
        rw [hfa]; ring
      have hs1 : ∑ a ∈ Finset.univ.filter (fun a => φ a = y1), (P_src a : ℝ) * f a = (Q y1 : ℝ) := by
        rw [hp1]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hfa : f a = 1 := by
          have := congrFun (Finset.mem_filter.mp ha).2 q
          simp [f, this, y1, signVal]
        rw [hfa]; ring
      rw [hs0, hs1]; ring
    unfold signFullMean condMean
    dsimp only [y0, y1] at hden hnum ⊢
    rw [hden, hnum]
  have hmap := probExpect_map φ P_src (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2)
  change probExpect Q _ = _
  rw [hmap]
  unfold probExpect condExpectSq
  rw [← Finset.sum_fiberwise Finset.univ Z]
  refine Finset.sum_congr rfl fun y_rest _ => ?_
  have hfib : ∑ a ∈ Finset.univ.filter (fun a => Z a = y_rest),
      (P_src a : ℝ) * (signFullMean Q q (fun r' => φ a r'.1)) ^ 2 =
      ∑ a ∈ Finset.univ.filter (fun a => Z a = y_rest),
      (P_src a : ℝ) * (condMean P_src f Z y_rest) ^ 2 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hza : Z a = y_rest := (Finset.mem_filter.mp ha).2
    have hfun : (fun r' : {j : Fin S // j ≠ q} => φ a r'.1) = y_rest := hza
    rw [hfun, hcm_eq y_rest]
  rw [hfib, ← Finset.sum_mul]
  rfl

open Classical in
/-- Conditional expectation squared under a product of independent distributions is unaffected by
    conditioning on the other independent coordinates! -/
lemma condExpectSq_prodPi_indep {G : ℕ} {α : Fin G → Type} [∀ g, Fintype (α g)]
    (Ps : ∀ g : Fin G, ProbDistribution (α g)) (g₀ : Fin G)
    {β : Type} [Fintype β] [DecidableEq β]
    (f : α g₀ → ℝ) (Z : α g₀ → β) :
    let P_all := probProdPi Ps
    let Z_all : (∀ g, α g) → β × (∀ g : {g : Fin G // g ≠ g₀}, α g.1) :=
      fun xs => (Z (xs g₀), fun g => xs g.1)
    condExpectSq P_all (fun xs => f (xs g₀)) Z_all = condExpectSq (Ps g₀) f Z := by
  intro P_all Z_all
  -- Factorization of `(∀ g, α g) ≃ α g₀ × (∀ g ≠ g₀, α g)`
  let e : (∀ g : Fin G, α g) ≃ α g₀ × (∀ g : {g : Fin G // g ≠ g₀}, α g.1) :=
    { toFun := fun xs => (xs g₀, fun g => xs g.1)
      invFun := fun p g => if h : g = g₀ then h ▸ p.1 else p.2 ⟨g, h⟩
      left_inv := fun xs => funext fun g => by
        by_cases h : g = g₀
        · subst h; simp
        · simp [dite_eq_right h]
      right_inv := fun ⟨x₀, rest⟩ => Prod.ext (by simp) (funext fun ⟨g, hg⟩ => by simp [dite_eq_right hg]) }
  let P_rest : (∀ g : {g : Fin G // g ≠ g₀}, α g.1) → ℝ :=
    fun rest => ∏ g : {g : Fin G // g ≠ g₀}, (Ps g.1 (rest g) : ℝ)
  have hP_factor : ∀ xs : ∀ g, α g, (P_all xs : ℝ) = (Ps g₀ (xs g₀) : ℝ) * P_rest (fun g => xs g.1) := by
    intro xs
    simp only [P_all, probProdPi_apply, P_rest]
    rw [← Finset.mul_prod_erase Finset.univ (fun g => (Ps g (xs g) : ℝ)) (Finset.mem_univ g₀)]
    congr 1
    let eSub : {g : Fin G // g ≠ g₀} ≃ {g : Fin G // g ∈ Finset.univ.erase g₀} :=
      { toFun := fun ⟨g, hg⟩ => ⟨g, Finset.mem_erase.mpr ⟨hg, Finset.mem_univ _⟩⟩
        invFun := fun ⟨g, hg⟩ => ⟨g, (Finset.mem_erase.mp hg).1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Finset.prod_coe_sort (Finset.univ.erase g₀)]
    exact (Equiv.prod_comp eSub (fun g : {g : Fin G // g ∈ Finset.univ.erase g₀} => (Ps g.1 (xs g.1) : ℝ))).symm
  have hP_rest_sum : ∑ rest : (∀ g : {g : Fin G // g ≠ g₀}, α g.1), P_rest rest = 1 := by
    have h1 : ∑ xs : (∀ g, α g), (P_all xs : ℝ) = 1 := P_all.normalized
    rw [← Equiv.sum_comp e.symm] at h1
    rw [Fintype.sum_prod_type] at h1
    have hterm : ∀ x₀ rest, (P_all (e.symm (x₀, rest)) : ℝ) = (Ps g₀ x₀ : ℝ) * P_rest rest := fun x₀ rest => by
      rw [hP_factor]
      have he1 : e.symm (x₀, rest) g₀ = x₀ := by simp [e]
      have he2 : (fun g : {g : Fin G // g ≠ g₀} => e.symm (x₀, rest) g.1) = rest := funext fun ⟨g, hg⟩ => by
        simp [e, dite_eq_right hg]
      rw [he1, he2]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, (Ps g₀).normalized, one_mul] at h1
    exact h1
  -- Show `condMean P_all (f ∘ eval g₀) Z_all (b, rest) = condMean (Ps g₀) f Z b` whenever `P_rest rest > 0`
  have hcm_eq : ∀ (b : β) (rest : ∀ g : {g : Fin G // g ≠ g₀}, α g.1),
      0 < P_rest rest → condMean P_all (fun xs => f (xs g₀)) Z_all (b, rest) = condMean (Ps g₀) f Z b := by
    intro b rest hpr
    have hden : probEvent P_all (fun xs => Z_all xs = (b, rest)) =
        probEvent (Ps g₀) (fun x₀ => Z x₀ = b) * P_rest rest := by
      unfold probEvent
      simp only [Finset.sum_filter]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hsub : ∀ x₀ r', (if Z_all (e.symm (x₀, r')) = (b, rest) then (P_all (e.symm (x₀, r')) : ℝ) else 0) =
          (if Z x₀ = b ∧ r' = rest then (Ps g₀ x₀ : ℝ) * P_rest r' else 0) := fun x₀ r' => by
        have he1 : e.symm (x₀, r') g₀ = x₀ := by simp [e]
        have he2 : (fun g : {g : Fin G // g ≠ g₀} => e.symm (x₀, r') g.1) = r' := funext fun ⟨g, hg⟩ => by
          simp [e, dite_eq_right hg]
        rw [hP_factor, he1, he2]
        simp [Z_all, Prod.mk.injEq, he1, he2]
      simp_rw [hsub]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₀ _ => ?_
      rw [Finset.sum_eq_single rest]
      · by_cases hZ : Z x₀ = b <;> simp [hZ]
      · intro r' _ hne; simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hnum : ∑ xs ∈ Finset.univ.filter (fun xs => Z_all xs = (b, rest)), (P_all xs : ℝ) * f (xs g₀) =
        (∑ x₀ ∈ Finset.univ.filter (fun x₀ => Z x₀ = b), (Ps g₀ x₀ : ℝ) * f x₀) * P_rest rest := by
      simp only [Finset.sum_filter]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hsub : ∀ x₀ r', (if Z_all (e.symm (x₀, r')) = (b, rest) then (P_all (e.symm (x₀, r')) : ℝ) * f (e.symm (x₀, r') g₀) else 0) =
          (if Z x₀ = b ∧ r' = rest then (Ps g₀ x₀ : ℝ) * f x₀ * P_rest r' else 0) := fun x₀ r' => by
        have he1 : e.symm (x₀, r') g₀ = x₀ := by simp [e]
        have he2 : (fun g : {g : Fin G // g ≠ g₀} => e.symm (x₀, r') g.1) = r' := funext fun ⟨g, hg⟩ => by
          simp [e, dite_eq_right hg]
        rw [hP_factor, he1, he2]
        simp only [Z_all, Prod.mk.injEq, he1, he2]
        split_ifs
        · ring
        · rfl
      simp_rw [hsub]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₀ _ => ?_
      rw [Finset.sum_eq_single rest]
      · by_cases hZ : Z x₀ = b <;> simp [hZ]
      · intro r' _ hne; simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    unfold condMean
    rw [hden, hnum]
    by_cases h0 : probEvent (Ps g₀) (fun x₀ => Z x₀ = b) = 0
    · simp [h0]
    · have hne : probEvent (Ps g₀) (fun x₀ => Z x₀ = b) * P_rest rest ≠ 0 := mul_ne_zero h0 hpr.ne'
      rw [ite_eq_right hne, ite_eq_right h0, mul_div_mul_right _ _ hpr.ne']
  unfold condExpectSq
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hterm : ∀ rest,
      probEvent P_all (fun xs => Z_all xs = (b, rest)) *
        (condMean P_all (fun xs => f (xs g₀)) Z_all (b, rest)) ^ 2 =
      (probEvent (Ps g₀) (fun x₀ => Z x₀ = b) * (condMean (Ps g₀) f Z b) ^ 2) * P_rest rest := fun rest => by
    have hden_r : probEvent P_all (fun xs => Z_all xs = (b, rest)) =
        probEvent (Ps g₀) (fun x₀ => Z x₀ = b) * P_rest rest := by
      unfold probEvent; simp only [Finset.sum_filter]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hsub : ∀ x₀ r', (if Z_all (e.symm (x₀, r')) = (b, rest) then (P_all (e.symm (x₀, r')) : ℝ) else 0) =
          (if Z x₀ = b ∧ r' = rest then (Ps g₀ x₀ : ℝ) * P_rest r' else 0) := fun x₀ r' => by
        have he1 : e.symm (x₀, r') g₀ = x₀ := by simp [e]
        have he2 : (fun g : {g : Fin G // g ≠ g₀} => e.symm (x₀, r') g.1) = r' := funext fun ⟨g, hg⟩ => by
          simp [e, dite_eq_right hg]
        rw [hP_factor, he1, he2]
        simp only [Z_all, Prod.mk.injEq, he1, he2]
      simp_rw [hsub]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₀ _ => ?_
      rw [Finset.sum_eq_single rest]
      · by_cases hZ : Z x₀ = b <;> simp [hZ]
      · intro r' _ hne; simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hden_r]
    have hpr_nn : 0 ≤ P_rest rest := Finset.prod_nonneg fun g _ => prob_nonneg (Ps g.1) (rest g)
    by_cases hpr : 0 < P_rest rest
    · rw [hcm_eq b rest hpr]; ring
    · have hp0 : P_rest rest = 0 := le_antisymm (not_lt.mp hpr) hpr_nn
      rw [hp0]; ring
  simp_rw [hterm, ← Finset.mul_sum, hP_rest_sum, mul_one]

/-! ### 2.3 Canonical Pauli-Schedule Constants & Slot-Count Selector -/

/-- Canonical small powers-of-two constants for `prop_one_transition`, `lem_retry_tree`,
    `prop_pauli_run`, and `prop_pair_nocap` (`sec_pauli_core.tex:22–23, 141–147`). -/
def pauliEta0 : ℝ := 1 / 2048
def pauliC1 : ℝ := 1 / 65536
def pauliAStar : ℝ := 256
def pauliZeta : ℝ := (2 : ℝ) ^ (-6200 : ℤ)

lemma pauliEta0_pos : 0 < pauliEta0 := by unfold pauliEta0; norm_num
lemma pauliEta0_le : pauliEta0 ≤ 1 / 128 := by unfold pauliEta0; norm_num
lemma pauliC1_pos : 0 < pauliC1 := by unfold pauliC1; norm_num
lemma pauliC1_le : pauliC1 ≤ pauliEta0 / 16 := by unfold pauliC1 pauliEta0; norm_num
lemma pauliZeta_pos : 0 < pauliZeta := by unfold pauliZeta; positivity

lemma pauliZeta_bound :
    (192 * Real.exp 1 * pauliZeta) ^ ((1 : ℝ) / 12) ≤ (2 : ℝ) ^ (-2 * pauliAStar - 2) := by
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : 192 * Real.exp 1 * pauliZeta ≤ (2 : ℝ) ^ (-6168 : ℤ) := by
    have h576 : 192 * Real.exp 1 ≤ (2 : ℝ) ^ (10 : ℤ) := by norm_num; linarith
    have hmul := mul_le_mul_of_nonneg_right h576 pauliZeta_pos.le
    calc 192 * Real.exp 1 * pauliZeta ≤ (2 : ℝ) ^ (10 : ℤ) * (2 : ℝ) ^ (-6200 : ℤ) := hmul
      _ = (2 : ℝ) ^ (-6190 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      _ ≤ (2 : ℝ) ^ (-6168 : ℤ) := by
          exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  have hpow := Real.rpow_le_rpow (by have := pauliZeta_pos; positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 12)
  have hrhs : ((2 : ℝ) ^ (-6168 : ℤ)) ^ ((1 : ℝ) / 12) = (2 : ℝ) ^ (-2 * pauliAStar - 2) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; unfold pauliAStar; norm_num
  exact hpow.trans_eq hrhs

/-- Universal Holevo constant covering BOTH doublings (`ln 2 / (4 ζ)`) and jumps (`32 ln 2 / c₁^2`). -/
def pauliCHol : ℝ := max (Real.log 2 / (4 * pauliZeta)) (32 * Real.log 2 / pauliC1 ^ 2)

/-- Universal batch multiplier `Λ` for single-copy CountSketch transitions (`prop:one-transition`). -/
def pauliLambda : ℝ := max (feedbackGeneralLambda 8 1 2 pauliCHol) ((2 : ℝ) ^ 36)

/-- Rotation parameter `r(a) = 2^18 * ⌈1 / a⌉^2` (gives `48 / r < a^2 / 4000` and `φ^2 ≤ 1 / (16384 r)`). -/
def pauliR (a : ℝ) : ℕ := max 1 (2 ^ 18 * (Nat.ceil (1 / a)) ^ 2)

/-- Round the universal batch multiplier once, independently of the data and precision. -/
def pauliS (a : ℝ) : ℕ := rotStep (pauliR a) 1
def pauliB (a : ℝ) : ℕ := max 1 (Nat.ceil pauliLambda * pauliS a)
def pauliN (a : ℝ) : ℕ := pauliS a * pauliB a

/-- Bell comparison / final reading shot count `V(a, E) = max 1 ⌈4096 E / (c₁ a^2)^2⌉`. -/
def pauliV (a : ℝ) (E : ℕ) : ℕ := max 1 (Nat.ceil ((4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2))

/-- Least power of 4 `L = 4^m ≥ 1` satisfying `m * u^2 / L ≤ 32 * pauliZeta * k`. -/
def pauliSlotCount (m k : ℕ) (u : ℝ) : ℕ :=
  if hk : 1 ≤ k then
    have hex : ∃ e : ℕ, (m : ℝ) * u ^ 2 / ((4 ^ e : ℕ) : ℝ) ≤ 32 * pauliZeta * (k : ℝ) := by
      have hden_pos : 0 < 32 * pauliZeta * (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have := pauliZeta_pos; positivity
      obtain ⟨e, he⟩ := exists_nat_gt ((m : ℝ) * u ^ 2 / (32 * pauliZeta * (k : ℝ)))
      refine ⟨e, ?_⟩
      have h4e : (e : ℝ) ≤ ((4 ^ e : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le le_rfl
      have hpos4 : (0 : ℝ) < ((4 ^ e : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hpos4]
      have hlt := (div_lt_iff₀ hden_pos).mp he
      nlinarith
    4 ^ (Nat.find hex)
  else 1

lemma pauliSlotCount_spec {m k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    1 ≤ pauliSlotCount m k u ∧
    IsLeastPowFourSlotCount (m : ℝ) u pauliZeta k (pauliSlotCount m k u) := by
  unfold pauliSlotCount
  rw [dite_eq_left hk]
  set hex : ∃ e : ℕ, (m : ℝ) * u ^ 2 / ((4 ^ e : ℕ) : ℝ) ≤ 32 * pauliZeta * (k : ℝ) := by
    have hden_pos : 0 < 32 * pauliZeta * (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have := pauliZeta_pos; positivity
    obtain ⟨e, he⟩ := exists_nat_gt ((m : ℝ) * u ^ 2 / (32 * pauliZeta * (k : ℝ)))
    refine ⟨e, ?_⟩
    have h4e : (e : ℝ) ≤ ((4 ^ e : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
    have hpos4 : (0 : ℝ) < ((4 ^ e : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos4]
    have hlt := (div_lt_iff₀ hden_pos).mp he
    nlinarith
  refine ⟨Nat.one_le_pow _ 4 (by norm_num), Nat.find hex, rfl, Nat.find_spec hex, fun e' he' => ?_⟩
  exact lt_of_not_ge (Nat.find_min hex he')

/-- Key arithmetic bounds on `pauliR`, `pauliS`, `pauliB`, `pauliN`, `pauliV` when `a = 2^(-aExp) ≤ 1/8`. -/
lemma pauliParams_bounds {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ))) :
    1 ≤ pauliR a ∧
    (pauliR a : ℝ) = (2 : ℝ) ^ 18 / a ^ 2 ∧
    (pauliC1 * a) ^ 2 ≤ 1 / (8192 * (1 + 1) * (pauliR a : ℝ)) ∧
    pauliLambda * (pauliS a : ℝ) ≤ (pauliB a : ℝ) ∧
    2 * pauliV a 1 ≤ pauliN a ∧
    (pauliN a : ℝ) ≤ (2 ^ 55 * pauliLambda) * a⁻¹ ^ 4 ∧
    ∀ E : ℕ, 1 ≤ E → (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤ (pauliV a E : ℝ) ∧
      (pauliV a E : ℝ) ≤ (8192 / pauliC1 ^ 2) * (E : ℝ) * a⁻¹ ^ 4 := by
  obtain ⟨e, ha_eq⟩ := ha_pow
  have h1a_eq : 1 / a = ((2 ^ e : ℕ) : ℝ) := by
    rw [ha_eq, one_div, _root_.zpow_neg, inv_inv, zpow_natCast]; push_cast; rfl
  have hceil_eq : Nat.ceil (1 / a) = 2 ^ e := by
    rw [h1a_eq, Nat.ceil_natCast]
  have hR_eq : (pauliR a : ℝ) = (2 : ℝ) ^ 18 / a ^ 2 := by
    unfold pauliR
    rw [hceil_eq]
    have hpos : 1 ≤ 2 ^ 18 * (2 ^ e) ^ 2 := Nat.mul_pos (by norm_num) (pow_pos (by positivity) 2)
    rw [max_eq_right hpos]
    push_cast
    rw [ha_eq, _root_.zpow_neg, zpow_natCast, div_eq_mul_inv, inv_pow, inv_inv]
    norm_num
  have hR1 : 1 ≤ pauliR a := le_max_left _ _
  have hphi_sq : (pauliC1 * a) ^ 2 ≤ 1 / (8192 * (1 + 1) * (pauliR a : ℝ)) := by
    rw [hR_eq]
    unfold pauliC1
    have ha2 : a ^ 2 ≠ 0 := (sq_pos_of_pos ha_pos).ne'
    field_simp [ha2]; norm_num
  have hB_ge : pauliLambda * (pauliS a : ℝ) ≤ (pauliB a : ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.le_ceil pauliLambda) (Nat.cast_nonneg (pauliS a))).trans (by
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr (le_max_right _ _))
  have hs_bds := rotStep_bounds hR1 zero_lt_one le_rfl
  have hs_ge : 128 * (pauliR a : ℝ) ≤ (pauliS a : ℝ) := by
    have h := hs_bds.2.1; simp only [div_one] at h
    change _ ≤ (rotStep (pauliR a) 1 : ℝ); linarith
  have hs_le : (pauliS a : ℝ) ≤ 512 * (pauliR a : ℝ) := by
    simpa [pauliS, div_one] using hs_bds.2.2
  have hLam_ge : (2 : ℝ) ^ 36 ≤ pauliLambda := le_max_right _ _
  have hLam_pos : 0 < pauliLambda := lt_of_lt_of_le (by positivity) hLam_ge
  have hV_spec : ∀ E : ℕ, 1 ≤ E →
      (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤ (pauliV a E : ℝ) ∧
      (pauliV a E : ℝ) ≤ (8192 / pauliC1 ^ 2) * (E : ℝ) * a⁻¹ ^ 4 := by
    intro E hE
    have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
    have hlb : (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤ (pauliV a E : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
    refine ⟨hlb, ?_⟩
    have hbig : (1 : ℝ) ≤ (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 := by
      have ha4 : ((pauliC1 * a) * a) ^ 2 ≤ 1 := by
        have ha1 : a ≤ 1 := by linarith
        have ha2 : a ^ 2 ≤ 1 := by nlinarith
        unfold pauliC1; nlinarith [sq_nonneg a]
      rw [one_le_div (by have := pauliC1_pos; positivity)]; linarith
    have hceil_le : (pauliV a E : ℝ) ≤ (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 + 1 := by
      unfold pauliV
      have hge1 : 1 ≤ Nat.ceil ((4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
      rw [max_eq_right hge1]
      exact (Nat.ceil_lt_add_one (by linarith)).le
    have hsimp : (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 =
        (4096 / pauliC1 ^ 2) * (E : ℝ) * a⁻¹ ^ 4 := by
      have hc1 : pauliC1 ≠ 0 := pauliC1_pos.ne'
      field_simp [hc1, ha_pos.ne']
    rw [hsimp] at hbig hceil_le
    have h2 : 2 * ((4096 / pauliC1 ^ 2) * (E : ℝ) * a⁻¹ ^ 4) = (8192 / pauliC1 ^ 2) * (E : ℝ) * a⁻¹ ^ 4 := by ring
    linarith
  have h2V1_le_N : 2 * pauliV a 1 ≤ pauliN a := by
    have hV1 := (hV_spec 1 le_rfl).2
    have hN_ge : pauliLambda * (128 * (pauliR a : ℝ)) ^ 2 ≤ (pauliN a : ℝ) := by
      have h1 : (pauliN a : ℝ) = (pauliS a : ℝ) * (pauliB a : ℝ) := by unfold pauliN; push_cast; rfl
      rw [h1]
      calc pauliLambda * (128 * (pauliR a : ℝ)) ^ 2
          = (128 * (pauliR a : ℝ)) * (pauliLambda * (128 * (pauliR a : ℝ))) := by ring
        _ ≤ (pauliS a : ℝ) * (pauliLambda * (pauliS a : ℝ)) := by
            refine mul_le_mul hs_ge (mul_le_mul_of_nonneg_left hs_ge hLam_pos.le) (by positivity) (by positivity)
        _ ≤ (pauliS a : ℝ) * (pauliB a : ℝ) :=
            mul_le_mul_of_nonneg_left hB_ge (by positivity)
    have hreal : (2 * pauliV a 1 : ℝ) ≤ (pauliN a : ℝ) := by
      rw [hR_eq] at hN_ge
      have h4 : (2 : ℝ) ^ 36 * (128 * ((2 : ℝ) ^ 18 / a ^ 2)) ^ 2 = (2 : ℝ) ^ 86 * a⁻¹ ^ 4 := by
        field_simp [ha_pos.ne']; ring
      have hge2 : (2 : ℝ) ^ 86 * a⁻¹ ^ 4 ≤ (pauliN a : ℝ) := by
        calc (2 : ℝ) ^ 86 * a⁻¹ ^ 4
            = (2 : ℝ) ^ 36 * (128 * ((2 : ℝ) ^ 18 / a ^ 2)) ^ 2 := h4.symm
          _ ≤ pauliLambda * (128 * ((2 : ℝ) ^ 18 / a ^ 2)) ^ 2 :=
              mul_le_mul_of_nonneg_right hLam_ge (by positivity)
          _ ≤ (pauliN a : ℝ) := hN_ge
      have hV1_num : 2 * ((8192 / pauliC1 ^ 2) * (1 : ℝ) * a⁻¹ ^ 4) ≤ (2 : ℝ) ^ 86 * a⁻¹ ^ 4 := by
        unfold pauliC1; nlinarith [show (0 : ℝ) ≤ a⁻¹ ^ 4 by positivity]
      linarith
    exact_mod_cast hreal
  have hN_ub : (pauliN a : ℝ) ≤ (2 ^ 55 * pauliLambda) * a⁻¹ ^ 4 := by
    have h1 : (pauliN a : ℝ) = (pauliS a : ℝ) * (pauliB a : ℝ) := by unfold pauliN; push_cast; rfl
    have hB_le : (pauliB a : ℝ) ≤ 2 * pauliLambda * (pauliS a : ℝ) := by
      unfold pauliB
      have hbig : (1 : ℝ) ≤ pauliLambda * (pauliS a : ℝ) := by
        have hs1 : (1 : ℝ) ≤ (pauliS a : ℝ) := by exact_mod_cast hs_bds.1
        nlinarith
      have hmul : (Nat.ceil pauliLambda : ℝ) * (pauliS a : ℝ) ≤
          2 * pauliLambda * (pauliS a : ℝ) :=
        mul_le_mul_of_nonneg_right (by
          linarith only [hLam_ge, (Nat.ceil_lt_add_one hLam_pos.le).le]) (Nat.cast_nonneg _)
      rw [Nat.cast_max, Nat.cast_mul, Nat.cast_one]
      exact max_le (by linarith only [hbig]) hmul
    rw [h1]
    calc (pauliS a : ℝ) * (pauliB a : ℝ)
        ≤ (pauliS a : ℝ) * (2 * pauliLambda * (pauliS a : ℝ)) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = 2 * pauliLambda * (pauliS a : ℝ) ^ 2 := by ring
      _ ≤ 2 * pauliLambda * (512 * (pauliR a : ℝ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs_le 2) (by positivity)
      _ = 2 * pauliLambda * (512 * ((2 : ℝ) ^ 18 / a ^ 2)) ^ 2 := by rw [hR_eq]
      _ = (2 ^ 55 * pauliLambda) * a⁻¹ ^ 4 := by field_simp [ha_pos.ne']; ring
  exact ⟨hR1, hR_eq, hphi_sq, hB_ge, h2V1_le_N, hN_ub, hV_spec⟩

end OneTransition

/-! ### 2.4 Concrete Single-Copy CountSketch Transition Protocol & Proposition E.1 (`prop_one_transition`) -/

/-- Pauli feedback field `F(cHat) = (32 u^2) • ∑_i cHat_i • singleTestOp (P_pos i)`
    (`sec_pauli_core.tex:59`). -/
def pauliFeedbackField {n m : ℕ} (P_pos : Fin m → PauliString n) (u : ℝ) (cHat : Fin m → ℝ) :
    HermitianMat (QubitVec n) ℂ :=
  (32 * u ^ 2) • ∑ i : Fin m, cHat i • singleTestOp (P_pos i)

lemma pauliFeedbackField_mem_pauliAlg {n M m : ℕ}
    (P_all : Fin M → PauliString n) (P_pos : Fin m → PauliString n)
    (hP_pos : ∀ i : Fin m, ∃ j : Fin M, P_pos i = P_all j)
    (u : ℝ) (cHat : Fin m → ℝ) :
    (pauliFeedbackField P_pos u cHat).mat ∈ pauliAlg P_all := by
  have hsmul_alg : ∀ (r : ℝ) (A : Matrix (QubitVec n) (QubitVec n) ℂ),
      A ∈ pauliAlg P_all → r • A ∈ pauliAlg P_all := fun r A hA => by
    rw [show r • A = (r : ℂ) • A from by ext a b; simp [Complex.real_smul]]
    exact Subalgebra.smul_mem (pauliAlg P_all) hA (r : ℂ)
  unfold pauliFeedbackField
  rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
  refine hsmul_alg _ _ (Subalgebra.sum_mem (pauliAlg P_all) fun i _ => ?_)
  rw [HermitianMat.mat_smul]
  refine hsmul_alg _ _ ?_
  rcases hP_pos i with ⟨j, hj⟩
  change ((1 / 2 : ℝ) • pauliHerm (P_pos i)).mat ∈ pauliAlg P_all
  rw [hj, HermitianMat.mat_smul, pauliHerm_mat]
  exact hsmul_alg _ _ (Algebra.subset_adjoin ⟨j, rfl⟩)

/-- Sum of squares of `singleTestOp (P_pos i)` equals `(m / 4) I`. -/
lemma sum_singleTestOp_sq {n m : ℕ} (P_pos : Fin m → PauliString n) :
    ∑ i : Fin m, (singleTestOp (P_pos i)) ^ 2 = ((m : ℝ) / 4) • (1 : HermitianMat (QubitVec n) ℂ) := by
  simp_rw [singleTestOp_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1; ring

/-- Bundle of `G` saved input groups at strength `t` supplying `m` active positions. -/
structure SavedGroupBundle (n m G : ℕ) where
  P_pos : Fin m → PauliString n
  t : ℝ
  ht : 0 < t
  k : ℕ
  hk : 1 ≤ k
  mGrp : Fin G → ℕ
  circ : ∀ g : Fin G, PauliSavedCircuit n (mGrp g)
  hcirc_u : ∀ g : Fin G, (circ g).u = t
  hcirc_k : ∀ g : Fin G, (circ g).k = k
  grp : Fin m → Fin G
  posInGrp : ∀ i : Fin m, Fin (mGrp (grp i))
  hpos_P : ∀ i : Fin m, (circ (grp i)).P_pos (posInGrp i) = P_pos i
  hpos_inj : ∀ {i₁ i₂ : Fin m} (hg : grp i₁ = grp i₂),
    hg ▸ posInGrp i₁ = posInGrp i₂ → i₁ = i₂

open Classical in
/-- Classical description of a `FeedbackProtocol` for one single-copy CountSketch transition `t → u`
    from a `SavedGroupBundle` (`sec_pauli_core.tex:95–107`). -/
def transitionFeedbackProto {n m G : ℕ} (a u : ℝ) (hu : 0 < u)
    (bun : SavedGroupBundle n m G) (d0 : Fin m → ℝ) (hd0 : ∀ i, |d0 i| ≤ 2)
    (ρ : MState (QubitVec n)) :
    FeedbackProtocol (pauliR a) 1 m (pauliB a) 1 :=
  let L_u := pauliSlotCount m bun.k u
  have hL_u : 1 ≤ L_u := (pauliSlotCount_spec bun.hk u).1
  let lam_u := 2 * u / Real.sqrt (L_u : ℝ)
  let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (bun.circ (bun.grp i)).L else L_u
  have hN_fn : ∀ k' i, 0 < N_fn k' i := fun k' i => by
    dsimp only [N_fn]; split_ifs
    · exact (bun.circ (bun.grp i)).hL
    · exact hL_u
  let u_fn : Fin (1 * rotStep (pauliR a) 1 + 1) → ℝ := fun k' => if k'.val = 0 then bun.t else u
  have hu_fn : ∀ k', 0 < u_fn k' := fun k' => by dsimp only [u_fn]; split_ifs; exact bun.ht; exact hu
  let M_fn : ℕ → Fin m → ℕ := fun k' i =>
    let u_k := if k' = 0 then bun.t else u
    max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
  let R_pos : Fin m → HermitianMat (QubitVec n) ℂ := fun i => singleTestOp (bun.P_pos i)
  { N_cnt := N_fn
    hN_cnt := hN_fn
    M_cell := M_fn
    hM_cell := fun _ _ => le_max_left 1 _
    u := u_fn
    hu_pos := hu_fn
    d_mult := fun k' i => if k'.val = 0 then d0 i else 1
    hd_mult_pos := fun j hj i => by simp [hj.ne']
    hd_mult_bound := fun k' i => by split_ifs; exact hd0 i; norm_num
    shotLaw := fun k' y_past =>
      if hk0 : k'.val = 0 then
        -- Independent fresh shot of each saved group `g : Fin G`, projected to selected coordinates
        let e0 : (Σ i : Fin m, Fin (N_fn k'.val i)) ≃ Fin (∑ i : Fin m, N_fn k'.val i) :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
        let P_grps : ProbDistribution (∀ g : Fin G, Fin (bun.circ g).L → SlotOutcome (bun.mGrp g) (bun.circ g).k) :=
          probProdPi fun g => AdaptiveBatchProtocol.outputLaw (bun.circ g).readoutProto (AdaptiveBatchProtocol.iidSupply ρ)
        let extract0 : (∀ g : Fin G, Fin (bun.circ g).L → SlotOutcome (bun.mGrp g) (bun.circ g).k) →
            (Fin (∑ i : Fin m, N_fn k'.val i) → Bool) := fun trajs q =>
          let it := e0.symm q
          let slotIdx : Fin (bun.circ (bun.grp it.1)).L := ⟨it.2.val, by
            have hlt := it.2.isLt; simp only [N_fn, hk0, ↓reduceIte] at hlt; exact hlt⟩
          boolToQubit.symm (slotSignBit (trajs (bun.grp it.1) slotIdx) (bun.posInGrp it.1))
        probMap extract0 P_grps
      else
        -- Single-copy CountSketch readout `multiSlotLaw` at strength `u` with feedback field `F_k'`
        let y_ext : Fin (1 * rotStep (pauliR a) 1 + 1) → Fin m → ℝ :=
          fun j i => if hj : j.val < k'.val then y_past ⟨j.val, hj⟩ i else 0
        let cHat := pathPred (rotp (pauliR a) 1 1) y_ext k'
        let F_k := pauliFeedbackField bun.P_pos u cHat
        let e_pos : (Σ i : Fin m, Fin (N_fn k'.val i)) ≃ Fin (∑ i : Fin m, N_fn k'.val i) :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
        let extract_pos : (Fin L_u → SlotOutcome m bun.k) → (Fin (∑ i : Fin m, N_fn k'.val i) → Bool) :=
          fun traj q =>
            let it := e_pos.symm q
            let slotIdx : Fin L_u := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [N_fn, hk0, ↓reduceIte] at hlt; exact hlt⟩
            boolToQubit.symm (slotSignBit (traj slotIdx) it.1)
        probMap extract_pos (multiSlotLaw F_k R_pos lam_u bun.hk L_u ρ) }

/-- Extract the normalized `π`-weight distribution over `j : Fin (g * rotStep r γ)` on the circular
    rotation schedule (`g ≥ 1`, `g ≤ r`, `0 < γ ≤ 1`). -/
lemma piWeight_nonneg_and_sum {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let s := rotStep r γ
    let T := g * s
    let denom := rotP r g γ ⟨T, Nat.lt_succ_self T⟩ ⟨g, Nat.lt_succ_self g⟩
    0 < denom ∧
    (∀ j : Fin T, 0 ≤ rotp r g γ j.succ ⟨g, Nat.lt_succ_self g⟩ / denom) ∧
    (∑ j : Fin T, rotp r g γ j.succ ⟨g, Nat.lt_succ_self g⟩ / denom) = 1 := by
  intro s T denom
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs_pos : 0 < s := (rotStep_bounds hr1 hγ0 hγ1).1
  have hT_pos : 0 < T := Nat.mul_pos (by omega) hs_pos
  have hstep_nn : ∀ j : Fin T, 0 ≤ rotp r g γ j.succ ⟨g, Nat.lt_succ_self g⟩ := fun j => by
    obtain ⟨hq_lt, _, _, _, _, _, hcoord, _, hpos2⟩ :=
      rotp_step_coords hg hgr hγ0 hγ1 j.succ (Nat.succ_pos j.val)
    rw [hcoord ⟨g, Nat.lt_succ_self g⟩]
    have hneq : g ≠ (j.succ.val - 1) / rotStep r γ := by omega
    simp only [hneq, ↓reduceIte]
    split_ifs
    · exact hpos2.le
    · exact le_rfl
  have hcum : ∑ j : Fin T, rotp r g γ j.succ ⟨g, Nat.lt_succ_self g⟩ = denom := by
    have hc := congrFun (rotP_eq_cumWeight r g γ ⟨T, Nat.lt_succ_self T⟩) ⟨g, Nat.lt_succ_self g⟩
    have hfil : Finset.univ.filter (· ≤ (⟨T, Nat.lt_succ_self T⟩ : Fin (T + 1))) = Finset.univ := by
      ext k; simp [Fin.le_iff_val_le_val, Nat.le_of_lt_succ k.isLt]
    rw [cumWeight, hfil, Fin.sum_univ_succ] at hc
    have h0 : rotp r g γ 0 ⟨g, Nat.lt_succ_self g⟩ = 0 := by
      rw [rotp_zero_coord]; simp [show g ≠ 0 by omega]
    rw [h0, zero_add] at hc
    exact hc
  have hden_pos : 0 < denom := by
    rw [← hcum]
    let jLast : Fin T := ⟨T - 1, Nat.sub_lt hT_pos zero_lt_one⟩
    have hlast_pos : 0 < rotp r g γ jLast.succ ⟨g, Nat.lt_succ_self g⟩ := by
      obtain ⟨hq_lt, _, _, _, _, _, hcoord, _, hpos2⟩ :=
        rotp_step_coords hg hgr hγ0 hγ1 jLast.succ (Nat.succ_pos jLast.val)
      rw [hcoord ⟨g, Nat.lt_succ_self g⟩]
      have hq_eq : (jLast.succ.val - 1) / rotStep r γ = g - 1 := by
        have hval : jLast.succ.val - 1 = rotStep r γ * (g - 1) + (rotStep r γ - 1) := by
          have hv : jLast.succ.val - 1 = T - 1 := rfl
          rw [hv]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0) with ⟨g', rfl⟩
          dsimp only [T, s]
          rw [Nat.succ_sub_one, Nat.succ_mul, mul_comm g']
          omega
        rw [hval, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt (by omega), add_zero]
      have h1 : ¬ (g = (jLast.succ.val - 1) / rotStep r γ) := by omega
      have h2 : g = (jLast.succ.val - 1) / rotStep r γ + 1 := by omega
      rw [ite_eq_right h1, ite_eq_left h2]
      exact hpos2
    exact Finset.sum_pos' (fun j _ => hstep_nn j) ⟨jLast, Finset.mem_univ _, hlast_pos⟩
  refine ⟨hden_pos, fun j => div_nonneg (hstep_nn j) hden_pos.le, ?_⟩
  rw [← Finset.sum_div, hcum, div_self hden_pos.ne']

/-- Output of one single-copy CountSketch transition attempt `t → u`. -/
structure TransitionAttemptOut (n m : ℕ) where
  outCircuit : PauliSavedCircuit n m
  zNew : Fin m → ℝ
  passed : Fin m → Bool

/-- Helper abbreviations matching `transitionFeedbackProto.StepOut` definitionally (`rfl`). -/
abbrev oneTransitionN {n m G : ℕ} (u : ℝ) (bun : SavedGroupBundle n m G) (k' : ℕ) (i : Fin m) : ℕ :=
  if k' = 0 then (bun.circ (bun.grp i)).L else pauliSlotCount m bun.k u

abbrev oneTransitionS {n m G : ℕ} (u : ℝ) (bun : SavedGroupBundle n m G) (k' : ℕ) : ℕ :=
  ∑ i : Fin m, oneTransitionN u bun k' i

abbrev oneTransitionShotEquiv {n m G : ℕ} (u : ℝ) (bun : SavedGroupBundle n m G) (k' : ℕ) :
    (Σ i : Fin m, Fin (oneTransitionN u bun k' i)) ≃ Fin (oneTransitionS u bun k') :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])

abbrev oneTransitionM {n m G : ℕ} (u : ℝ) (bun : SavedGroupBundle n m G) (k' : ℕ)
    (q : Fin (oneTransitionS u bun k')) : ℕ :=
  max 1 (Nat.ceil (Real.sqrt (oneTransitionN u bun k' ((oneTransitionShotEquiv u bun k').symm q).1 : ℝ) /
    (if k' = 0 then bun.t else u)))

/-- Step value type for `oneTransitionProto` (definitionally identical to `transitionFeedbackProto.StepOut`). -/
abbrev oneTransitionStepV {n m G : ℕ} (a u : ℝ) (bun : SavedGroupBundle n m G) (k' : ℕ) : Type :=
  Fin (if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a) →
    ∀ q : Fin (oneTransitionS u bun k'), Bool × Fin (oneTransitionM u bun k' q)

/-- Single-step training protocol for `oneTransitionProto`. -/
def oneTransitionStepProto {n m G : ℕ} (a u : ℝ) (_hu : 0 < u)
    (bun : SavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ) :
    ∀ k' : ℕ, DepPrefix (oneTransitionStepV a u bun) k' →
      AdaptiveBatchProtocol (QubitVec n) (oneTransitionStepV a u bun k') 2 :=
  let : Nonempty (Fin (4 * bun.k)) := ⟨⟨0, by have := bun.hk; omega⟩⟩
  let r := pauliR a
  let s := 1 * rotStep r 1
  let B := pauliB a
  let L_u := pauliSlotCount m bun.k u
  have hL_u : 1 ≤ L_u := (pauliSlotCount_spec bun.hk u).1
  let lam_u := 2 * u / Real.sqrt (L_u : ℝ)
  let R_pos : Fin m → HermitianMat (QubitVec n) ℂ := fun i => singleTestOp (bun.P_pos i)
  let d0 : Fin m → ℝ := fun i => p_pos i / z_prev i
  let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (bun.circ (bun.grp i)).L else L_u
  let M_fn : ℕ → Fin m → ℕ := fun k' i =>
    let u_k := if k' = 0 then bun.t else u
    max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
  let S_fn : ℕ → ℕ := fun k' => ∑ i : Fin m, N_fn k' i
  let eShot : ∀ k' : ℕ, (Σ i : Fin m, Fin (N_fn k' i)) ≃ Fin (S_fn k') := fun k' =>
    Fintype.equivFinOfCardEq (by simp [S_fn, Fintype.card_sigma, Fintype.card_fin])
  let M_shot : ∀ k' : ℕ, Fin (S_fn k') → ℕ := fun k' q => M_fn k' ((eShot k').symm q).1
  have hM_shot : ∀ k' q, 0 < M_shot k' q := fun _ _ => le_max_left 1 _
  let ShotV : ℕ → Type := fun k' => ∀ q : Fin (S_fn k'), Bool × Fin (M_shot k' q)
  let B_fn : ℕ → ℕ := fun k' => if k' = 0 then rotStep r 1 * B else B
  let readoutStep : ∀ k' : ℕ, k' < s + 1 → oneTransitionStepV a u bun k' → Fin m → ℝ := fun k' _ out i =>
    let d_ki := if k' = 0 then d0 i else 1
    let u_k := if k' = 0 then bun.t else u
    (d_ki / (2 * u_k * (B_fn k' : ℝ))) *
      ∑ l : Fin (B_fn k'), (1 / Real.sqrt (N_fn k' i : ℝ)) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin (S_fn k') => ((eShot k').symm q).1 = i),
          (signVal (out l q).1 + cellMidpoint (M_shot k' q) (out l q).2)
  fun k' pref =>
    if hk0 : k' = 0 then
      let oneShot : AdaptiveBatchProtocol (QubitVec n) (ShotV k') 2 :=
        protoBind (protoDepSeq G fun g => (bun.circ g).readoutProto) fun trajs =>
          protoMap (fun cells q =>
            let it := (eShot k').symm q
            let slotIdx : Fin (bun.circ (bun.grp it.1)).L := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [N_fn, hk0, ↓reduceIte] at hlt; exact hlt⟩
            (boolToQubit.symm (slotSignBit (trajs (bun.grp it.1) slotIdx) (bun.posInGrp it.1)), cells q))
            (offsetCellsProto (S_fn k') (M_shot k') (hM_shot k'))
      protoRepeat (B_fn k') oneShot
    else if hk_lt : k' < s + 1 then
      let y_ext : Fin (1 * rotStep r 1 + 1) → Fin m → ℝ := fun j i =>
        if hj : j.val < k' then readoutStep j.val (by omega) (depGet j.val hj pref) i else 0
      let cHat := pathPred (rotp r 1 1) y_ext ⟨k', by simpa [s, pauliS] using hk_lt⟩
      let F_k := pauliFeedbackField bun.P_pos u cHat
      let oneShot : AdaptiveBatchProtocol (QubitVec n) (ShotV k') 2 :=
        protoBind (singleCopyStep (multiSlotPOVM F_k R_pos lam_u bun.hk L_u)) fun traj =>
          protoMap (fun cells q =>
            let it := (eShot k').symm q
            let slotIdx : Fin L_u := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [N_fn, hk0, ↓reduceIte] at hlt; exact hlt⟩
            (boolToQubit.symm (slotSignBit (traj slotIdx) it.1), cells q))
            (offsetCellsProto (S_fn k') (M_shot k') (hM_shot k'))
      protoRepeat (B_fn k') oneShot
    else
      protoRepeat (B_fn k') (protoMap (fun cells q => (false, cells q))
        (offsetCellsProto (S_fn k') (M_shot k') (hM_shot k')))

/-- Saved output circuit constructed from a training prefix in `oneTransitionProto`. -/
def oneTransitionBuildCircuit {n m G : ℕ} (a u : ℝ) (hu : 0 < u)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (bun : SavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (h : DepPrefix (oneTransitionStepV a u bun) (1 * rotStep (pauliR a) 1 + 1)) :
    PauliSavedCircuit n m :=
  let r := pauliR a
  let s := 1 * rotStep r 1
  let B := pauliB a
  let L_u := pauliSlotCount m bun.k u
  have hL_u : 1 ≤ L_u := (pauliSlotCount_spec bun.hk u).1
  let d0 : Fin m → ℝ := fun i => p_pos i / z_prev i
  let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (bun.circ (bun.grp i)).L else L_u
  let M_fn : ℕ → Fin m → ℕ := fun k' i =>
    let u_k := if k' = 0 then bun.t else u
    max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
  let S_fn : ℕ → ℕ := fun k' => ∑ i : Fin m, N_fn k' i
  let eShot : ∀ k' : ℕ, (Σ i : Fin m, Fin (N_fn k' i)) ≃ Fin (S_fn k') := fun k' =>
    Fintype.equivFinOfCardEq (by simp [S_fn, Fintype.card_sigma, Fintype.card_fin])
  let M_shot : ∀ k' : ℕ, Fin (S_fn k') → ℕ := fun k' q => M_fn k' ((eShot k').symm q).1
  let B_fn : ℕ → ℕ := fun k' => if k' = 0 then rotStep r 1 * B else B
  let readoutStep : ∀ k' : ℕ, k' < s + 1 → oneTransitionStepV a u bun k' → Fin m → ℝ := fun k' _ out i =>
    let d_ki := if k' = 0 then d0 i else 1
    let u_k := if k' = 0 then bun.t else u
    (d_ki / (2 * u_k * (B_fn k' : ℝ))) *
      ∑ l : Fin (B_fn k'), (1 / Real.sqrt (N_fn k' i : ℝ)) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin (S_fn k') => ((eShot k').symm q).1 = i),
          (signVal (out l q).1 + cellMidpoint (M_shot k' q) (out l q).2)
  have hr1 : 1 ≤ r := (pauliParams_bounds ha_pos ha_le ha_pow).1
  have hs_pos : 0 < s := by simpa [s] using (rotStep_bounds hr1 zero_lt_one le_rfl).1
  have hpi := piWeight_nonneg_and_sum (r := r) (g := 1) (γ := 1) le_rfl hr1 zero_lt_one le_rfl
  let wPi : ProbDistribution (Fin s) :=
    ProbDistribution.mk'
      (fun j : Fin s =>
        rotp r 1 1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨1, by omega⟩ /
        rotP r 1 1 ⟨1 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨1, by omega⟩)
      (fun j => hpi.2.1 j)
      hpi.2.2
  { P_pos := bun.P_pos
    u := u
    hu := hu
    k := bun.k
    hk := bun.hk
    L := L_u
    hL := hL_u
    nMix := s
    hnMix := hs_pos
    weights := wPi
    fields := fun j =>
      let y_ext : Fin (1 * rotStep r 1 + 1) → Fin m → ℝ := fun k' i =>
        if hk' : k'.val < j.val + 1 then
          readoutStep k'.val (by have hj : j.val < s := j.isLt; dsimp only [s] at hj; omega)
            (depGet k'.val (by have hj : j.val < s := j.isLt; dsimp only [s, r] at hj; omega) h) i
        else 0
      pauliFeedbackField bun.P_pos u
        (pathPred (rotp r 1 1) y_ext ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) }

/-- State-independent `AdaptiveBatchProtocol` implementing one CountSketch transition attempt
    `t → u` (`sec_pauli_core.tex:95–107`): step 0 takes `N` fresh shots of each input group,
    steps `1..s` run `multiSlotPOVM`, then `V(E)` Bell comparisons compare the saved mixture
    `outCircuit.replayState ρ` against fresh `ρ`! -/
def oneTransitionProto {n m G : ℕ} (a u : ℝ) (hu : 0 < u) (E : ℕ)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (bun : SavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ) :
    AdaptiveBatchProtocol (QubitVec n) (TransitionAttemptOut n m) 2 :=
  let s := 1 * rotStep (pauliR a) 1
  protoBind (depPathBatchProto (oneTransitionStepV a u bun)
      (oneTransitionStepProto a u hu bun p_pos z_prev) (s + 1)) fun h =>
    let C_out := oneTransitionBuildCircuit a u hu ha_pos ha_le ha_pow bun p_pos z_prev h
    let V_E := pauliV a E
    protoMap (fun bellOuts : Fin V_E → (Fin n → Qubit × Qubit) =>
      let zNew : Fin m → ℝ := fun i =>
        (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, bellPauliSign (bun.P_pos i) (bellOuts r') / 4
      { outCircuit := C_out
        zNew := zNew
        passed := fun i => decide (p_pos i / 2 ≤ |zNew i|) })
      (protoRepeat V_E C_out.bellCompareProto)

/-- Exact deterministic copy bound for `oneTransitionProto`:
    `∀ τ, transcriptCopies τ ≤ G * pauliN a + pauliN a + 2 * pauliV a E`. -/
lemma oneTransitionProto_copies_le {n m G : ℕ} (a u : ℝ) (hu : 0 < u) (E : ℕ)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (bun : SavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (τ : AdaptiveBatchProtocol.Transcript (oneTransitionProto a u hu E ha_pos ha_le ha_pow bun p_pos z_prev)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ G * pauliN a + pauliN a + 2 * pauliV a E := by
  let : Nonempty (Fin (4 * bun.k)) := ⟨⟨0, by have := bun.hk; omega⟩⟩
  unfold oneTransitionProto at τ ⊢
  refine protoBind_transcriptCopies_le (C₁ := G * pauliN a + pauliN a) (C₂ := 2 * pauliV a E) _ _ ?_ ?_ τ
  · intro τ₁
    have hsum := depPathBatchProto_copies_le (oneTransitionStepV a u bun)
      (oneTransitionStepProto a u hu bun p_pos z_prev)
      (fun k' => if k' = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a)
      (fun k' pref => by
        unfold oneTransitionStepProto
        dsimp only
        by_cases hk0 : k' = 0
        · subst hk0
          simp only [↓reduceIte]
          intro τ
          refine protoRepeat_copies_le (rotStep (pauliR a) 1 * pauliB a) _ (C := G) (fun τs' => ?_) τ
          refine (protoBind_transcriptCopies_le (C₁ := G) (C₂ := 0) _ _ (fun τg => ?_) (fun _ τc => ?_) τs').trans_eq (by omega)
          · have h := protoDepSeq_copies_le G (fun g => (bun.circ g).readoutProto) (fun _ => 1)
              (fun g τ0 => ((bun.circ g).readoutProto_copies τ0).le) τg
            simpa using h
          · rw [protoMap_transcriptCopies, offsetCellsProto_copies]
        · by_cases hk_lt : k' < 1 * rotStep (pauliR a) 1 + 1
          · rw [dite_eq_right hk0, dite_eq_left hk_lt]
            intro τ
            have hrep := protoRepeat_copies_le (if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a) _ (C := 1) (fun τs' =>
              (protoBind_transcriptCopies_le (C₁ := 1) (C₂ := 0) _ _ (fun τg => (singleCopyStep_copies _ τg).le)
                (fun _ τc => by rw [protoMap_transcriptCopies, offsetCellsProto_copies]) τs').trans_eq (by omega)) τ
            simpa [ite_eq_right hk0] using hrep
          · rw [dite_eq_right hk0, dite_eq_right hk_lt]
            intro τ
            have hrep := protoRepeat_copies_le (if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a) _ (C := 0) (fun τs' => by
              rw [protoMap_transcriptCopies, offsetCellsProto_copies]) τ
            exact hrep.trans (by simp)) (1 * rotStep (pauliR a) 1 + 1) τ₁
    have hsum_eq : ∑ k' ∈ Finset.range (1 * rotStep (pauliR a) 1 + 1),
        (if k' = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a) =
        G * pauliN a + pauliN a := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Nat.one_mul, pauliN, pauliS]
      ring
    rwa [hsum_eq] at hsum
  · intro h τ₂
    rw [protoMap_transcriptCopies]
    exact (protoRepeat_copies_le (pauliV a E) _ (C := 2) (fun τb => (PauliSavedCircuit.bellCompareProto_copies _ τb).le) _).trans_eq (by ring)

set_option maxHeartbeats 800000 in
/-- Deterministic structural fields of `oneTransitionProto` output along every transcript. -/
lemma oneTransitionProto_out_fields {n m G : ℕ} (a u : ℝ) (hu : 0 < u) (E : ℕ)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (bun : SavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (τ : AdaptiveBatchProtocol.Transcript (oneTransitionProto a u hu E ha_pos ha_le ha_pow bun p_pos z_prev)) :
    let out := AdaptiveBatchProtocol.transcriptOut τ
    out.outCircuit.u = u ∧
    out.outCircuit.k = bun.k ∧
    out.outCircuit.L = pauliSlotCount m bun.k u ∧
    out.outCircuit.P_pos = bun.P_pos ∧
    (∀ q : Fin m, out.passed q = decide (p_pos q / 2 ≤ |out.zNew q|)) ∧
    (∀ q₁ q₂ : Fin m, bun.P_pos q₁ = bun.P_pos q₂ → p_pos q₁ = p_pos q₂ → out.passed q₁ = out.passed q₂) := by
  unfold oneTransitionProto at τ ⊢
  obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨τ₃, heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
  dsimp only at heq heq2 ⊢
  rw [heq, heq2]
  refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun q₁ q₂ hP hp => ?_⟩
  dsimp only; exact decide_eq_decide.mpr (by rw [hP, hp])

open Classical in
/-- **Saved-circuit readout bias, slot-prediction bound (`≤ 4 u^2` per position), and sub-Gaussian tail:**
    Averaging `hashed_readout_and_field`, `hashed_slot_prediction_and_subgaussian`, and
    `hashedYOut_subgaussian_mixture` over any `C : PauliSavedCircuit n m`. -/
lemma savedCircuit_readout_properties {n m : ℕ} (C : PauliSavedCircuit n m)
    (hu_le : C.u ≤ 1 / 2)
    (hlog : Real.logb 2 (1 / C.u) ≤ pauliAStar * (C.k : ℝ))
    (hswitch : (m : ℝ) * C.u ^ 2 / (C.L : ℝ) ≤ 32 * pauliZeta * (C.k : ℝ))
    (ρ : MState (QubitVec n)) :
    let P_out := AdaptiveBatchProtocol.outputLaw C.readoutProto (AdaptiveBatchProtocol.iidSupply ρ)
    let σ := C.replayState ρ
    (∀ i : Fin m,
      |probExpect P_out (fun traj => hashedYOut C.L traj i) / (2 * C.u) - σ.exp_val (C.tests i)| ≤ C.u ^ 2) ∧
    (∀ i : Fin m,
      ∑ t : Fin C.L, condExpectSq P_out (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) ≤ 4 * C.u ^ 2) ∧
    (∀ (i : Fin m) (s : ℝ),
      probExpect P_out (fun traj => Real.exp (s * (hashedYOut C.L traj i -
        probExpect P_out (fun traj' => hashedYOut C.L traj' i)))) ≤ Real.exp (4 * s ^ 2 / 2)) := by
  intro P_out σ
  have hR_norm : ∀ i : Fin m, ‖(C.tests i).mat‖ ≤ 1 / 2 := fun i => singleTestOp_opNorm_le (C.P_pos i)
  have hsum_le : ∑ i : Fin m, (C.tests i) ^ 2 ≤ ((m : ℝ) / 4) • (1 : HermitianMat (QubitVec n) ℂ) := by
    unfold PauliSavedCircuit.tests; rw [sum_singleTestOp_sq]
  have hP_eq := C.readoutProto_outputLaw ρ
  let P_bind := probBind C.weights fun j => multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hmean_out : probExpect P_out (fun traj => hashedYOut C.L traj i) / (2 * C.u) =
        ∑ j : Fin C.nMix, (C.weights j : ℝ) *
          (probExpect (multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ) (fun traj => hashedYOut C.L traj i) / (2 * C.u)) := by
      dsimp only [P_out]; rw [hP_eq, probExpect_map, probExpect_bind]
      unfold probExpect; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hmean_rep : σ.exp_val (C.tests i) =
        ∑ j : Fin C.nMix, (C.weights j : ℝ) *
          (multiSlotReplay (C.fields j) C.tests C.lam C.L C.hL ρ).exp_val (C.tests i) := by
      change Complex.re ((C.replayState ρ).m * (C.tests i).mat).trace = _
      rw [PauliSavedCircuit.replayState, mixMState_mat, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; rfl
    rw [hmean_out, hmean_rep, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin C.nMix, ((C.weights j : ℝ) *
            (probExpect (multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ) (fun traj => hashedYOut C.L traj i) / (2 * C.u)) -
            (C.weights j : ℝ) * (multiSlotReplay (C.fields j) C.tests C.lam C.L C.hL ρ).exp_val (C.tests i))|
        ≤ ∑ j : Fin C.nMix, |(C.weights j : ℝ) *
            (probExpect (multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ) (fun traj => hashedYOut C.L traj i) / (2 * C.u)) -
            (C.weights j : ℝ) * (multiSlotReplay (C.fields j) C.tests C.lam C.L C.hL ρ).exp_val (C.tests i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin C.nMix, (C.weights j : ℝ) *
            |probExpect (multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ) (fun traj => hashedYOut C.L traj i) / (2 * C.u) -
              (multiSlotReplay (C.fields j) C.tests C.lam C.L C.hL ρ).exp_val (C.tests i)| := by
          refine Finset.sum_congr rfl fun j _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (prob_nonneg C.weights j)]
      _ ≤ ∑ j : Fin C.nMix, (C.weights j : ℝ) * C.u ^ 2 := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg C.weights j)
          have hr := (hashed_readout_and_field (C.fields j) C.tests C.hk C.hL
            (by unfold pauliAStar; norm_num) C.hu hlog pauliZeta_pos pauliZeta_bound
            (Nat.cast_nonneg m) hswitch rfl hR_norm hsum_le ρ).1 i
          have hq : (multiSlotReplay (C.fields j) C.tests (2 * C.u / Real.sqrt (C.L : ℝ)) C.L C.hL ρ).exp_val (C.tests i ^ 2) = 1 / 4 := by
            unfold PauliSavedCircuit.tests
            rw [singleTestOp_sq, MState.exp_val_smul, MState.exp_val_one, mul_one]
          have hsq4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [hq, hsq4] at hr
          dsimp only [PauliSavedCircuit.lam]
          linarith
      _ = C.u ^ 2 := by rw [← Finset.sum_mul, C.weights.normalized, one_mul]
  · intro i
    -- By `condExpectSq_comp_le`, hiding `j` decreases `condExpectSq` below the mixture average over `j`!
    have hpt : ∀ t : Fin C.L,
        condExpectSq P_out (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) ≤
          ∑ j : Fin C.nMix, (C.weights j : ℝ) *
            condExpectSq (multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ)
              (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) := by
      intro t
      classical
      have hmap_eq : condExpectSq P_out (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) =
          condExpectSq P_bind (fun p => slotSignOut (p.2 t) i) (fun p => otherSlotSigns t i p.2) := by
        have hcm : ∀ z, condMean P_out (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) z =
            condMean P_bind (fun p => slotSignOut (p.2 t) i) (fun p => otherSlotSigns t i p.2) z := by
          intro z; unfold condMean
          have hden : probEvent P_out (fun traj => otherSlotSigns t i traj = z) =
              probEvent P_bind (fun p => otherSlotSigns t i p.2 = z) := by
            rw [probEvent_eq_expect, probEvent_eq_expect, show P_out = probMap Prod.snd P_bind from hP_eq,
              probExpect_map]
          have hnum : ∑ traj ∈ Finset.univ.filter (fun traj => otherSlotSigns t i traj = z),
                (P_out traj : ℝ) * slotSignOut (traj t) i =
              ∑ p ∈ Finset.univ.filter (fun p => otherSlotSigns t i p.2 = z),
                (P_bind p : ℝ) * slotSignOut (p.2 t) i := by
            have := probExpect_map Prod.snd P_bind (fun traj =>
              if otherSlotSigns t i traj = z then slotSignOut (traj t) i else 0)
            rw [← hP_eq] at this
            simpa [probExpect, Finset.sum_filter] using this
          rw [hden, hnum]
        unfold condExpectSq
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hcm z]
        congr 1
        rw [probEvent_eq_expect, probEvent_eq_expect, show P_out = probMap Prod.snd P_bind from hP_eq,
          probExpect_map]
      rw [hmap_eq]
      have hcomp := condExpectSq_comp_le P_bind (fun p => slotSignOut (p.2 t) i)
        (fun p => (p.1, otherSlotSigns t i p.2)) Prod.snd
      refine hcomp.trans (le_of_eq ?_)
      have hden_pair : ∀ (j : Fin C.nMix) (z : {p : Fin C.L × Fin m // p ≠ (t, i)} → Qubit),
          probEvent P_bind (fun p => (p.1, otherSlotSigns t i p.2) = (j, z)) =
            (C.weights j : ℝ) * probEvent (multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ)
              (fun traj => otherSlotSigns t i traj = z) := by
        intro j z
        unfold probEvent; simp only [Finset.sum_filter]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
        · simp only [Prod.mk.injEq, true_and, Finset.mul_sum]
          refine Finset.sum_congr rfl fun traj _ => by dsimp only [P_bind]; rw [probBind_apply]; split_ifs <;> ring
        · intro j' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hcm_pair : ∀ (j : Fin C.nMix) (z : {p : Fin C.L × Fin m // p ≠ (t, i)} → Qubit),
          0 < (C.weights j : ℝ) →
          condMean P_bind (fun p => slotSignOut (p.2 t) i) (fun p => (p.1, otherSlotSigns t i p.2)) (j, z) =
            condMean (multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ)
              (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) z := by
        intro j z hwj; unfold condMean
        have hnum : ∑ p ∈ Finset.univ.filter (fun p => (p.1, otherSlotSigns t i p.2) = (j, z)),
              (P_bind p : ℝ) * slotSignOut (p.2 t) i =
            (C.weights j : ℝ) * ∑ traj ∈ Finset.univ.filter (fun traj => otherSlotSigns t i traj = z),
              (multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ traj : ℝ) * slotSignOut (traj t) i := by
          simp only [Finset.sum_filter]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
          · simp only [Prod.mk.injEq, true_and, Finset.mul_sum]
            refine Finset.sum_congr rfl fun traj _ => by dsimp only [P_bind]; rw [probBind_apply]; split_ifs <;> ring
          · intro j' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hden_pair j z, hnum]
        by_cases h0 : probEvent (multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ) (fun traj => otherSlotSigns t i traj = z) = 0
        · simp [h0]
        · rw [ite_eq_right (mul_ne_zero hwj.ne' h0), ite_eq_right h0, mul_div_mul_left _ _ hwj.ne']
      unfold condExpectSq
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hden_pair j z]
      by_cases hwj : 0 < (C.weights j : ℝ)
      · rw [hcm_pair j z hwj]; ring
      · have hw0 : (C.weights j : ℝ) = 0 := le_antisymm (not_lt.mp hwj) (prob_nonneg C.weights j)
        rw [hw0]; ring
    calc ∑ t : Fin C.L, condExpectSq P_out (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i)
        ≤ ∑ t : Fin C.L, ∑ j : Fin C.nMix, (C.weights j : ℝ) *
            condExpectSq (multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ)
              (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) := Finset.sum_le_sum fun t _ => hpt t
      _ = ∑ j : Fin C.nMix, (C.weights j : ℝ) *
            ∑ t : Fin C.L, condExpectSq (multiSlotLaw (C.fields j) C.tests C.lam C.hk C.L ρ)
              (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j : Fin C.nMix, (C.weights j : ℝ) * (4 * C.u ^ 2) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg C.weights j)
          exact (hashed_slot_prediction_and_subgaussian (C.fields j) C.tests C.hk C.hL C.hu hu_le
            rfl hR_norm hsum_le ρ).2.2.2.1 i
      _ = 4 * C.u ^ 2 := by rw [← Finset.sum_mul, C.weights.normalized, one_mul]
  · intro i s
    have hm := hashedYOut_subgaussian_mixture C.weights C.fields (fun _ => C.tests) (fun _ => ρ)
      C.hk C.hL C.hu hu_le rfl i (fun _ => hR_norm i) s
    have h1 : probExpect P_out (fun traj => hashedYOut C.L traj i) =
        probExpect P_bind (fun p => hashedYOut C.L p.2 i) := by
      dsimp only [P_out]; rw [hP_eq, probExpect_map]
    have h2 : probExpect P_out (fun traj => Real.exp (s * (hashedYOut C.L traj i -
          probExpect P_out (fun traj' => hashedYOut C.L traj' i)))) =
        probExpect P_bind (fun p => Real.exp (s * (hashedYOut C.L p.2 i -
          probExpect P_bind (fun p' => hashedYOut C.L p'.2 i)))) := by
      rw [h1]; dsimp only [P_out]; rw [hP_eq, probExpect_map]
    rw [h2]; exact hm

set_option maxHeartbeats 3200000 in
/-- **Proposition E.1 (`prop:one-transition`, `sec_pauli_core.tex:108–155`):**
    Unconditional, zero-oracle expected-miss bound `E[#misses] ≤ (m + D_in) / 32` for the concrete
    state-independent CountSketch protocol `oneTransitionProto` (`B ≤ 2`, copies
    `≤ (G + 1) * pauliN a + 2 * pauliV a E`), covering BOTH doublings (`u = 2 t`) and jumps
    (`u > 2 t` with `pauliC1^2 * d / 16 ≤ m * t^2`). -/
theorem prop_one_transition {n M m d G E : ℕ}
    (hn : 4 ≤ n) (hm : 1 ≤ m) (hG : 1 ≤ G) (hE : 1 ≤ E)
    (P_all : Fin M → PauliString n) (hrank : (pauliCommMatrix P_all).rank = 2 * d)
    (a t u : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (ht_pos : 0 < t) (ht_le : t ≤ u) (hu_le : u ≤ pauliC1 * a)
    (bun : SavedGroupBundle n m G) (hbun_t : bun.t = t)
    (hbun_P : ∀ i : Fin m, ∃ j : Fin M, bun.P_pos i = P_all j)
    (hn_lt_8k : (n : ℝ) < 8 * (bun.k : ℝ))
    (hlog_t : Real.logb 2 (1 / t) ≤ pauliAStar * (bun.k : ℝ))
    (hlog_u : Real.logb 2 (1 / u) ≤ pauliAStar * (bun.k : ℝ))
    (hgrp_switch : ∀ g : Fin G, (bun.mGrp g : ℝ) * t ^ 2 / ((bun.circ g).L : ℝ) ≤ 32 * pauliZeta * (bun.k : ℝ))
    (p_pos z_prev : Fin m → ℝ)
    (hpass_prev : ∀ i : Fin m, p_pos i / 2 ≤ |z_prev i|)
    (hmode : u = 2 * t ∨ (2 * t < u ∧ pauliC1 ^ 2 * (d : ℝ) / 16 ≤ (m : ℝ) * t ^ 2)) :
    let prot := oneTransitionProto a u (lt_of_lt_of_le ht_pos ht_le) E ha_pos ha_le ha_pow bun p_pos z_prev
    -- (1) Exact state-independent deterministic copy bound
    (∀ τ : AdaptiveBatchProtocol.Transcript prot,
      AdaptiveBatchProtocol.transcriptCopies τ ≤ G * pauliN a + pauliN a + 2 * pauliV a E) ∧
    -- (2) For EVERY unknown `n`-qubit state `ρ` meeting pilot accuracy on `p_pos`:
    ∀ (ρ : MState (QubitVec n)),
      let b : Fin m → ℝ := fun i => ρ.exp_val (singleTestOp (bun.P_pos i))
      let mbar_prev : Fin m → ℝ := fun i =>
        ((bun.circ (bun.grp i)).replayState ρ).exp_val (singleTestOp (bun.P_pos i))
      let D_in : ℝ := ∑ i : Fin m, excessCharge pauliEta0 a (z_prev i) (b i * mbar_prev i)
      (∀ i : Fin m, |p_pos i - (b i) ^ 2| ≤ pauliEta0 * a ^ 2 ∧ 2 * a ^ 2 ≤ p_pos i) →
      -- Expected misses `≤ (m + D_in) / 32`
      probExpect (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∑ i : Fin m, if (AdaptiveBatchProtocol.transcriptOut τ).passed i = false then (1 : ℝ) else 0) ≤
        ((m : ℝ) + D_in) / 32 ∧
      -- Conditional new comparison charge tail `≤ 2^{-100 E}` per position
      (∀ i : Fin m,
        probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => 0 < excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ).zNew i)
            (b i * ((AdaptiveBatchProtocol.transcriptOut τ).outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))) +
        probExpect (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ).zNew i)
            (b i * ((AdaptiveBatchProtocol.transcriptOut τ).outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))) ≤
          (2 : ℝ) ^ (-(100 * (E : ℝ)))) := by
  classical
  intro prot
  have hu : 0 < u := lt_of_lt_of_le ht_pos ht_le
  refine ⟨oneTransitionProto_copies_le a u hu E ha_pos ha_le ha_pow bun p_pos z_prev, ?_⟩
  intro ρ b mbar_prev D_in hpilot
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have hr1 : 1 ≤ pauliR a := hpb.1
  have hR_eq : (pauliR a : ℝ) = (2 : ℝ) ^ 18 / a ^ 2 := hpb.2.1
  have hu_le_half : u ≤ 1 / 2 := by
    have : pauliC1 * a ≤ 1 / 2 := by unfold pauliC1; linarith
    linarith
  have ht_le_half : t ≤ 1 / 2 := le_trans ht_le hu_le_half
  have hhd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2 := fun i => by
    have hp_pos : 0 < p_pos i := by linarith [(hpilot i).2, sq_pos_of_pos ha_pos]
    have hz_pos : 0 < |z_prev i| := lt_of_lt_of_le (by linarith) (hpass_prev i)
    rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hz_pos]
    linarith [hpass_prev i]
  -- Instantiate `transitionFeedbackProto` and prove its drift bound `E[‖mBar - b‖^2] ≤ a^2 (m + D_in) / 1000`
  let P_fb := transitionFeedbackProto a u hu bun (fun i => p_pos i / z_prev i) hhd0 ρ
  let r := pauliR a
  let s := 1 * rotStep r 1
  let B := pauliB a
  let L_u := pauliSlotCount m bun.k u
  have hL_spec := pauliSlotCount_spec (m := m) bun.hk u
  have hL_u : 1 ≤ L_u := hL_spec.1
  let lam_u := 2 * u / Real.sqrt (L_u : ℝ)
  let R_pos : Fin m → HermitianMat (QubitVec n) ℂ := fun i => singleTestOp (bun.P_pos i)
  have hR_norm : ∀ i : Fin m, ‖(R_pos i).mat‖ ≤ 1 / 2 := fun i => singleTestOp_opNorm_le (bun.P_pos i)
  have hsum_R_sq : ∑ i : Fin m, (R_pos i) ^ 2 ≤ ((m : ℝ) / 4) • (1 : HermitianMat (QubitVec n) ℂ) := by
    dsimp only [R_pos]; rw [sum_singleTestOp_sq]
  let V_fn : MState (QubitVec n) → ℝ := fun σ => (m : ℝ) / 4 - ∑ i : Fin m, (σ.exp_val (R_pos i)) ^ 2
  have hV_fn_nn : ∀ σ : MState (QubitVec n), 0 ≤ V_fn σ := fun σ => by
    dsimp only [V_fn]
    have hle : ∑ i : Fin m, (σ.exp_val (R_pos i)) ^ 2 ≤ (m : ℝ) / 4 := by
      calc ∑ i : Fin m, (σ.exp_val (R_pos i)) ^ 2
          ≤ ∑ _i : Fin m, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : |σ.exp_val (R_pos i)| ≤ 1 / 2 := by
              have hle1 := abs_exp_val_le_l2_opNorm σ (R_pos i)
              exact hle1.trans (hR_norm i)
            have hsq : (σ.exp_val (R_pos i)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
              (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
            linarith
        _ = (m : ℝ) / 4 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  -- Step replay states `σ_step j y_past = multiSlotReplay (F_j y_past) R_pos lam_u L_u hL_u ρ`
  let F_step : ∀ j : Fin (1 * rotStep r 1 + 1), (Fin j.val → Fin m → ℝ) → HermitianMat (QubitVec n) ℂ :=
    fun j y_past =>
      let y_ext : Fin (1 * rotStep r 1 + 1) → Fin m → ℝ :=
        fun k' i => if hk' : k'.val < j.val then y_past ⟨k'.val, hk'⟩ i else 0
      pauliFeedbackField bun.P_pos u (pathPred (rotp r 1 1) y_ext j)
  let σ_step : ∀ j : Fin (1 * rotStep r 1 + 1), (Fin j.val → Fin m → ℝ) → MState (QubitVec n) :=
    fun j y_past => if j.val = 0 then ρ else multiSlotReplay (F_step j y_past) R_pos lam_u L_u hL_u ρ
  let m_step : ∀ j : Fin (1 * rotStep r 1 + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ :=
    fun j y_past i => (σ_step j y_past).exp_val (R_pos i)
  let V_step : ∀ j : Fin (1 * rotStep r 1 + 1), (Fin j.val → Fin m → ℝ) → ℝ :=
    fun j y_past => V_fn (σ_step j y_past)
  -- Key identity: `V_fn σ + ∑_i (σ.exp_val (R_pos i))^2 = m / 4` for ALL `σ`!
  have hvar_const : ∀ σ : MState (QubitVec n),
      V_fn σ + ∑ i : Fin m, (σ.exp_val (R_pos i)) ^ 2 = (m : ℝ) / 4 := fun σ => by
    dsimp only [V_fn]; ring
  -- `hΔ_bound`: exact algebraic consequence of `hashed_readout_and_field` Part 2!
  have hΔ_bound : ∀ (j : Fin (1 * rotStep r 1 + 1)), 0 < j.val → ∀ (y_past : Fin j.val → Fin m → ℝ),
      let y_ext : Fin (1 * rotStep r 1 + 1) → Fin m → ℝ :=
        fun k' i => if hk' : k'.val < j.val then y_past ⟨k'.val, hk'⟩ i else 0
      let cHat := pathPred (rotp r 1 1) y_ext j
      let Δ_j := (V_step j y_past + ∑ i : Fin m, (m_step j y_past i - cHat i) ^ 2) -
        (V_fn ρ + ∑ i : Fin m, (b i - cHat i) ^ 2)
      let e_j := V_step j y_past - 0 + vecNormSq (fun i => m_step j y_past i - b i)
      Δ_j ≤ (1 : ℝ) * ((m : ℝ) + e_j) / 8 := by
    intro j hj y_past y_ext cHat Δ_j e_j
    have hσj : σ_step j y_past = multiSlotReplay (F_step j y_past) R_pos lam_u L_u hL_u ρ := by
      dsimp only [σ_step]; rw [ite_eq_right hj.ne']
    have hfield := (hashed_readout_and_field (F_step j y_past) R_pos bun.hk hL_u
      (by unfold pauliAStar; norm_num) hu hlog_u pauliZeta_pos pauliZeta_bound
      (Nat.cast_nonneg m) hL_spec.2.choose_spec.2.1 rfl hR_norm hsum_R_sq ρ).2
    have hΔ_eq : Δ_j = -(1 / (16 * u ^ 2)) * ((σ_step j y_past).exp_val (F_step j y_past) - ρ.exp_val (F_step j y_past)) := by
      have hv1 := hvar_const (σ_step j y_past)
      have hv2 := hvar_const ρ
      have hexp1 : ∑ i : Fin m, (m_step j y_past i - cHat i) ^ 2 =
          (∑ i : Fin m, (m_step j y_past i) ^ 2) - 2 * (∑ i : Fin m, cHat i * m_step j y_past i) +
            ∑ i : Fin m, (cHat i) ^ 2 := by
        simp_rw [sub_sq]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      have hexp2 : ∑ i : Fin m, (b i - cHat i) ^ 2 =
          (∑ i : Fin m, (b i) ^ 2) - 2 * (∑ i : Fin m, cHat i * b i) + ∑ i : Fin m, (cHat i) ^ 2 := by
        simp_rw [sub_sq]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      have hF_lin : ∀ τ : MState (QubitVec n), τ.exp_val (F_step j y_past) =
          (32 * u ^ 2) * ∑ i : Fin m, cHat i * τ.exp_val (R_pos i) := fun τ => by
        dsimp only [F_step, pauliFeedbackField]
        rw [τ.exp_val_smul]
        congr 1
        change Complex.re (τ.m * (∑ i : Fin m, cHat i • R_pos i).mat).trace = _
        rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by
          change τ.exp_val (cHat i • R_pos i) = _; exact τ.exp_val_smul _ _
      rw [hF_lin (σ_step j y_past), hF_lin ρ]
      have hu2_ne : u ^ 2 ≠ 0 := (sq_pos_of_pos hu).ne'
      dsimp only [Δ_j, V_step, m_step, b] at hv1 hv2 ⊢
      rw [hexp1, hexp2]
      field_simp [hu2_ne]
      linarith
    have hΔ_le : Δ_j ≤ (m : ℝ) / 16 := by
      rw [hΔ_eq, hσj]
      have habs : |-(1 / (16 * u ^ 2)) * ((multiSlotReplay (F_step j y_past) R_pos lam_u L_u hL_u ρ).exp_val (F_step j y_past) -
            ρ.exp_val (F_step j y_past))| ≤ (m : ℝ) / 16 := by
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (16 * u ^ 2))]
        calc (1 / (16 * u ^ 2)) * |(multiSlotReplay (F_step j y_past) R_pos lam_u L_u hL_u ρ).exp_val (F_step j y_past) -
              ρ.exp_val (F_step j y_past)|
            ≤ (1 / (16 * u ^ 2)) * (u ^ 2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hfield (by positivity)
          _ = (m : ℝ) / 16 := by field_simp [(sq_pos_of_pos hu).ne']
      exact (le_abs_self _).trans habs
    have hej_nn : 0 ≤ e_j := add_nonneg (sub_nonneg.mpr (hV_fn_nn _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  -- Readout `shotSignSum` equals `hashedYOut` for `P_fb` at every step!
  have hshotSign_pos : ∀ (k' : Fin (1 * rotStep r 1 + 1)) (hk' : 0 < k'.val)
      (traj : Fin L_u → SlotOutcome m bun.k) (i : Fin m),
      let e_pos : (Σ i' : Fin m, Fin (P_fb.N_cnt k'.val i')) ≃ Fin (P_fb.S_shot k'.val) :=
        P_fb.shotEquiv k'.val
      let hN_all : ∀ i' : Fin m, P_fb.N_cnt k'.val i' = L_u := fun i' => by
        dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hk'.ne'
      let y : Fin (P_fb.S_shot k'.val) → Bool := fun q =>
        let it := e_pos.symm q
        let slotIdx : Fin L_u := ⟨it.2.val, lt_of_lt_of_eq it.2.isLt (hN_all it.1)⟩
        boolToQubit.symm (slotSignBit (traj slotIdx) it.1)
      P_fb.shotSignSum k'.val y i = hashedYOut L_u traj i := by
    intro k' hk' traj i e_pos hN_all y
    unfold FeedbackProtocol.shotSignSum hashedYOut
    have hN_eq : P_fb.N_cnt k'.val i = L_u := hN_all i
    rw [hN_eq]
    refine congrArg₂ (· * ·) (by simp [one_div]) ?_
    let eSlot : Fin L_u ≃ {q : Fin (P_fb.S_shot k'.val) // P_fb.shotCoord k'.val q = i} :=
      { toFun := fun t => ⟨e_pos ⟨i, ⟨t.val, by rw [hN_eq]; exact t.isLt⟩⟩, by
          dsimp only [FeedbackProtocol.shotCoord, e_pos]; rw [Equiv.symm_apply_apply]⟩
        invFun := fun ⟨q, _⟩ => ⟨((e_pos.symm q).2).val, lt_of_lt_of_eq ((e_pos.symm q).2).isLt (hN_all _)⟩
        left_inv := fun t => by ext; dsimp only; rw [Equiv.symm_apply_apply]
        right_inv := fun ⟨q, hq⟩ => by
          ext; dsimp only
          have h1 : (e_pos.symm q).1 = i := hq
          have hsig : (⟨i, ⟨((e_pos.symm q).2).val, lt_of_lt_of_eq ((e_pos.symm q).2).isLt ((hN_all _).trans hN_eq.symm)⟩⟩ :
              Σ i' : Fin m, Fin (P_fb.N_cnt k'.val i')) = e_pos.symm q := by
            cases hsq : e_pos.symm q with
            | mk i' t' =>
              have hi' : i' = i := by simpa [hsq] using h1
              subst hi'; rfl
          simp [hsig] }
    rw [← Finset.sum_coe_sort (Finset.univ.filter fun q : Fin (P_fb.S_shot k'.val) => P_fb.shotCoord k'.val q = i)]
    let eSub : {q : Fin (P_fb.S_shot k'.val) // q ∈ Finset.univ.filter fun q => P_fb.shotCoord k'.val q = i} ≃
        {q : Fin (P_fb.S_shot k'.val) // P_fb.shotCoord k'.val q = i} :=
      { toFun := fun ⟨q, hq⟩ => ⟨q, (Finset.mem_filter.mp hq).2⟩
        invFun := fun ⟨q, hq⟩ => ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.sum_comp (eSlot.trans eSub.symm)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have he : e_pos.symm (e_pos ⟨i, ⟨t.val, by rw [hN_eq]; exact t.isLt⟩⟩) =
        ⟨i, ⟨t.val, by rw [hN_eq]; exact t.isLt⟩⟩ := Equiv.symm_apply_apply e_pos _
    dsimp only [eSub, eSlot, y, Equiv.trans_apply, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
    simp only [signVal_boolToQubit_symm, qubitSign_slotSignBit]
    have haux : ∀ (x : Σ i' : Fin m, Fin (P_fb.N_cnt k'.val i')),
        x = ⟨i, ⟨t.val, by rw [hN_eq]; exact t.isLt⟩⟩ →
        slotSignOut (traj ⟨x.2.val, lt_of_lt_of_eq x.2.isLt (hN_all x.1)⟩) x.1 = slotSignOut (traj t) i := by
      rintro ⟨i', t'⟩ hx; cases hx; rfl
    exact haux _ he
  -- `hβ_bound`: `C_β = 1` from `hashed_readout_and_field` Part 1!
  have hβ_bound : ∀ (j : Fin (1 * rotStep r 1 + 1)), 0 < j.val →
      let E_j : ℝ := (m : ℝ) + probExpect P_fb.stepLaw (fun h =>
        V_step j (P_fb.yPastOf h j) - 0 + vecNormSq (fun i => m_step j (P_fb.yPastOf h j) i - b i))
      probExpect P_fb.stepLaw (fun h =>
        vecNormSq (fun i => P_fb.hVal j (P_fb.yPastOf h j) i - m_step j (P_fb.yPastOf h j) i)) ≤
        (1 : ℝ) * (P_fb.u j) ^ 4 * E_j := by
    intro j hj E_j
    have hpt : ∀ h, vecNormSq (fun i => P_fb.hVal j (P_fb.yPastOf h j) i - m_step j (P_fb.yPastOf h j) i) ≤
        u ^ 4 * (m : ℝ) := fun h => by
      unfold vecNormSq
      calc ∑ i : Fin m, (P_fb.hVal j (P_fb.yPastOf h j) i - m_step j (P_fb.yPastOf h j) i) ^ 2
          ≤ ∑ _i : Fin m, (u ^ 2) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := (hashed_readout_and_field (F_step j (P_fb.yPastOf h j)) R_pos bun.hk hL_u
              (by unfold pauliAStar; norm_num) hu hlog_u pauliZeta_pos pauliZeta_bound
              (Nat.cast_nonneg m) hL_spec.2.choose_spec.2.1 rfl hR_norm hsum_R_sq ρ).1 i
            have hq : (multiSlotReplay (F_step j (P_fb.yPastOf h j)) R_pos lam_u L_u hL_u ρ).exp_val (R_pos i ^ 2) = 1 / 4 := by
              dsimp only [R_pos]; rw [singleTestOp_sq, MState.exp_val_smul, MState.exp_val_one, mul_one]
            have hsq4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [hq, hsq4] at h1
            have hhval : P_fb.hVal j (P_fb.yPastOf h j) i =
                probExpect (multiSlotLaw (F_step j (P_fb.yPastOf h j)) R_pos lam_u bun.hk L_u ρ)
                  (fun traj => hashedYOut L_u traj i) / (2 * u) := by
              unfold FeedbackProtocol.hVal
              have hu_j : P_fb.u j = u := by dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hj.ne'
              have hd_j : P_fb.d_mult j i = 1 := by dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hj.ne'
              have hN_j : ∀ i' : Fin m, P_fb.N_cnt j.val i' = L_u := fun i' => by
                dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hj.ne'
              have hlaw_j : P_fb.shotLaw j (P_fb.yPastOf h j) =
                  probMap (fun traj q =>
                    let it := (P_fb.shotEquiv j.val).symm q
                    let slotIdx : Fin L_u := ⟨it.2.val, lt_of_lt_of_eq it.2.isLt (hN_j it.1)⟩
                    boolToQubit.symm (slotSignBit (traj slotIdx) it.1))
                    (multiSlotLaw (F_step j (P_fb.yPastOf h j)) R_pos lam_u bun.hk L_u ρ) := by
                dsimp only [P_fb, transitionFeedbackProto, F_step]
                rw [dite_eq_right hj.ne']
                rfl
              rw [hu_j, hd_j, hlaw_j, probExpect_map]
              simp only [one_mul, div_eq_mul_inv]
              rw [mul_comm]
              congr 1
              exact Finset.sum_congr rfl fun traj _ => congrArg _ (hshotSign_pos j hj traj i)
            have hmstep : m_step j (P_fb.yPastOf h j) i =
                (multiSlotReplay (F_step j (P_fb.yPastOf h j)) R_pos lam_u L_u hL_u ρ).exp_val (R_pos i) := by
              dsimp only [m_step, σ_step]; rw [ite_eq_right hj.ne']
            rw [hhval, hmstep]
            have habs : |probExpect (multiSlotLaw (F_step j (P_fb.yPastOf h j)) R_pos lam_u bun.hk L_u ρ)
                (fun traj => hashedYOut L_u traj i) / (2 * u) -
                (multiSlotReplay (F_step j (P_fb.yPastOf h j)) R_pos lam_u L_u hL_u ρ).exp_val (R_pos i)| ≤ u ^ 2 := by
              linarith
            exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
        _ = u ^ 4 * (m : ℝ) := by simp; ring
    have hEj_ge : (m : ℝ) ≤ E_j := by
      dsimp only [E_j]
      have hnn : 0 ≤ probExpect P_fb.stepLaw (fun h => V_step j (P_fb.yPastOf h j) - 0 +
          vecNormSq (fun i => m_step j (P_fb.yPastOf h j) i - b i)) :=
        probExpect_nonneg _ fun h => add_nonneg (sub_nonneg.mpr (hV_fn_nn _))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    have huj : P_fb.u j = u := by dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hj.ne'
    rw [huj, one_mul (u ^ 4)]
    calc probExpect P_fb.stepLaw (fun h => vecNormSq (fun i => P_fb.hVal j (P_fb.yPastOf h j) i - m_step j (P_fb.yPastOf h j) i))
        ≤ probExpect P_fb.stepLaw (fun _ => u ^ 4 * (m : ℝ)) := probExpect_mono _ hpt
      _ = u ^ 4 * (m : ℝ) := probExpect_const _ _
      _ ≤ u ^ 4 * E_j := mul_le_mul_of_nonneg_left hEj_ge (by positivity)
  -- `hnoise_cond`: `C_noise = 8` with `d' = 0` at every step `k' ≥ 0`!
  have hnoise_cond : ∀ k' : Fin (1 * rotStep r 1 + 1),
      let E_k : ℝ := if k'.val = 0 then (m : ℝ)
        else (m : ℝ) + probExpect P_fb.stepLaw (fun h =>
          V_step k' (P_fb.yPastOf h k') - 0 + vecNormSq (fun i => m_step k' (P_fb.yPastOf h k') i - b i))
      ∃ d' : Fin (P_fb.S_shot k'.val) → ℝ,
        probExpect P_fb.stepLaw (fun h =>
          let Q := P_fb.shotLaw k' (P_fb.yPastOf h k')
          ∑ q : Fin (P_fb.S_shot k'.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P_fb.N_cnt k'.val (P_fb.shotCoord k'.val q) : ℝ))) ≤
          8 * (P_fb.u k') ^ 2 * E_k := by
    intro k' E_k
    refine ⟨fun _ => 0, ?_⟩
    have hEk_ge : (m : ℝ) ≤ E_k := by
      dsimp only [E_k]; split_ifs
      · exact le_rfl
      · have hnn : 0 ≤ probExpect P_fb.stepLaw (fun h => V_step k' (P_fb.yPastOf h k') - 0 +
            vecNormSq (fun i => m_step k' (P_fb.yPastOf h k') i - b i)) :=
          probExpect_nonneg _ fun h => add_nonneg (sub_nonneg.mpr (hV_fn_nn _))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
    have hpt_h : ∀ h, ∑ q : Fin (P_fb.S_shot k'.val), probExpect (P_fb.shotLaw k' (P_fb.yPastOf h k')) (fun y =>
          let μ := signFullMean (P_fb.shotLaw k' (P_fb.yPastOf h k')) q (fun r' => y r'.1)
          (μ - 0) ^ 2 + μ ^ 2 / (P_fb.N_cnt k'.val (P_fb.shotCoord k'.val q) : ℝ)) ≤
        8 * (P_fb.u k') ^ 2 * (m : ℝ) := by
      intro h
      set Q := P_fb.shotLaw k' (P_fb.yPastOf h k')
      have hterm2 : ∀ q : Fin (P_fb.S_shot k'.val),
          probExpect Q (fun y =>
            (signFullMean Q q (fun r' => y r'.1) - 0) ^ 2 +
            (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (P_fb.N_cnt k'.val (P_fb.shotCoord k'.val q) : ℝ)) ≤
          2 * probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2) := fun q => by
        rw [← probExpect_smul]
        refine probExpect_mono Q fun y => ?_
        have hN1 : (1 : ℝ) ≤ (P_fb.N_cnt k'.val (P_fb.shotCoord k'.val q) : ℝ) := by
          exact_mod_cast P_fb.hN_cnt k'.val (P_fb.shotCoord k'.val q)
        have hsq_nn : 0 ≤ (signFullMean Q q (fun r' => y r'.1)) ^ 2 := sq_nonneg _
        have hdiv : (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (P_fb.N_cnt k'.val (P_fb.shotCoord k'.val q) : ℝ) ≤
            (signFullMean Q q (fun r' => y r'.1)) ^ 2 := div_le_self hsq_nn hN1
        linarith
      refine (Finset.sum_le_sum fun q _ => hterm2 q).trans ?_
      rw [← Finset.mul_sum]
      by_cases hk0 : k'.val = 0
      · -- Step 0: independent product of saved groups → `≤ 4 * t^2 * m` via `condExpectSq_prodPi_indep` + `savedCircuit_readout_properties`!
        have huk : P_fb.u k' = t := by dsimp only [P_fb, transitionFeedbackProto]; rw [ite_eq_left hk0, hbun_t]
        rw [huk]
        suffices hsuf : ∑ q : Fin (P_fb.S_shot k'.val), probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2) ≤
            4 * t ^ 2 * (m : ℝ) by linarith
        let e0 : (Σ i : Fin m, Fin (P_fb.N_cnt k'.val i)) ≃ Fin (P_fb.S_shot k'.val) :=
          Fintype.equivFinOfCardEq (by simp [FeedbackProtocol.S_shot, Fintype.card_sigma, Fintype.card_fin])
        rw [← Equiv.sum_comp e0, Fintype.sum_sigma]
        calc ∑ i : Fin m, ∑ t_slot : Fin (P_fb.N_cnt k'.val i),
              probExpect Q (fun y => (signFullMean Q (e0 ⟨i, t_slot⟩) (fun r' => y r'.1)) ^ 2)
            ≤ ∑ _i : Fin m, 4 * t ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              let g₀ := bun.grp i
              let Cg := bun.circ g₀
              let P_grps := probProdPi fun g : Fin G =>
                AdaptiveBatchProtocol.outputLaw (bun.circ g).readoutProto (AdaptiveBatchProtocol.iidSupply ρ)
              have hN_i : P_fb.N_cnt k'.val i = Cg.L := by dsimp only [P_fb, transitionFeedbackProto, Cg, g₀]; exact ite_eq_left hk0
              have hN0_all : ∀ i' : Fin m, P_fb.N_cnt k'.val i' = (bun.circ (bun.grp i')).L := fun i' => by
                dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_left hk0
              have hslot_le : ∀ t_slot : Fin (P_fb.N_cnt k'.val i),
                  probExpect Q (fun y => (signFullMean Q (e0 ⟨i, t_slot⟩) (fun r' => y r'.1)) ^ 2) ≤
                  condExpectSq (AdaptiveBatchProtocol.outputLaw Cg.readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun traj => slotSignOut (traj ⟨t_slot.val, hN_i ▸ t_slot.isLt⟩) (bun.posInGrp i))
                    (otherSlotSigns ⟨t_slot.val, hN_i ▸ t_slot.isLt⟩ (bun.posInGrp i)) := by
                intro t_slot
                have hQ_eq : Q = probMap (fun (trajs : ∀ g : Fin G, Fin (bun.circ g).L → SlotOutcome (bun.mGrp g) (bun.circ g).k) q =>
                    let it := e0.symm q
                    let slotIdx : Fin (bun.circ (bun.grp it.1)).L := ⟨it.2.val, lt_of_lt_of_eq it.2.isLt (hN0_all it.1)⟩
                    boolToQubit.symm (slotSignBit (trajs (bun.grp it.1) slotIdx) (bun.posInGrp it.1))) P_grps := by
                  dsimp only [Q, P_fb, transitionFeedbackProto, P_grps]
                  rw [dite_eq_left hk0]; rfl
                rw [hQ_eq, signFullMean_sq_eq_condExpectSq]
                let tIdx : Fin Cg.L := ⟨t_slot.val, hN_i ▸ t_slot.isLt⟩
                let Z_big : (∀ g : Fin G, Fin (bun.circ g).L → SlotOutcome (bun.mGrp g) (bun.circ g).k) →
                    ({p : Fin Cg.L × Fin (bun.mGrp g₀) // p ≠ (tIdx, bun.posInGrp i)} → Qubit) ×
                    (∀ g : {g : Fin G // g ≠ g₀}, Fin (bun.circ g.1).L → SlotOutcome (bun.mGrp g.1) (bun.circ g.1).k) :=
                  fun trajs => (otherSlotSigns tIdx (bun.posInGrp i) (trajs g₀), fun g => trajs g.1)
                let proj : ({p : Fin Cg.L × Fin (bun.mGrp g₀) // p ≠ (tIdx, bun.posInGrp i)} → Qubit) ×
                    (∀ g : {g : Fin G // g ≠ g₀}, Fin (bun.circ g.1).L → SlotOutcome (bun.mGrp g.1) (bun.circ g.1).k) →
                    ({j : Fin (P_fb.S_shot k'.val) // j ≠ e0 ⟨i, t_slot⟩} → Bool) := fun ⟨os, rest⟩ j =>
                  let it := e0.symm j.1
                  if hg : bun.grp it.1 = g₀ then
                    have hlt_Cg : it.2.val < Cg.L :=
                      lt_of_lt_of_eq it.2.isLt ((hN0_all it.1).trans (congrArg (fun g => (bun.circ g).L) hg))
                    let pos_cast : Fin (bun.mGrp g₀) := Fin.cast (congrArg bun.mGrp hg) (bun.posInGrp it.1)
                    have hne_pair : ((⟨it.2.val, hlt_Cg⟩ : Fin Cg.L), pos_cast) ≠ (tIdx, bun.posInGrp i) := by
                      intro heq
                      have h1 := congrArg Prod.fst heq
                      have h2 : (show bun.grp it.1 = bun.grp i from hg) ▸ bun.posInGrp it.1 = bun.posInGrp i := by
                        have h2' := congrArg Prod.snd heq
                        have hcast_eq : ∀ {g₁ g₂ : Fin G} (h : g₁ = g₂) (x : Fin (bun.mGrp g₁)),
                            Fin.cast (congrArg bun.mGrp h) x = h ▸ x := fun h _ => by subst h; rfl
                        rwa [← hcast_eq hg]
                      have hi_eq : it.1 = i := bun.hpos_inj (show bun.grp it.1 = bun.grp i from hg) h2
                      have ht_eq : it.2.val = t_slot.val := by simpa [tIdx] using congrArg Fin.val h1
                      apply j.2
                      have hsig : it = ⟨i, t_slot⟩ := by
                        rcases it with ⟨i', t'⟩
                        dsimp only at hi_eq ht_eq
                        subst hi_eq
                        exact congrArg (Sigma.mk i') (Fin.ext ht_eq)
                      simpa [it, hsig] using (Equiv.apply_symm_apply e0 j.1).symm
                    boolToQubit.symm (os ⟨(⟨it.2.val, hlt_Cg⟩, pos_cast), hne_pair⟩)
                  else
                    boolToQubit.symm (slotSignBit (rest ⟨bun.grp it.1, hg⟩ ⟨it.2.val, lt_of_lt_of_eq it.2.isLt (hN0_all it.1)⟩)
                      (bun.posInGrp it.1))
                have hfac : (fun (trajs : ∀ g : Fin G, Fin (bun.circ g).L → SlotOutcome (bun.mGrp g) (bun.circ g).k)
                    (j : {j : Fin (P_fb.S_shot k'.val) // j ≠ e0 ⟨i, t_slot⟩}) =>
                    let it := e0.symm j.1
                    boolToQubit.symm (slotSignBit (trajs (bun.grp it.1) ⟨it.2.val, lt_of_lt_of_eq it.2.isLt (hN0_all it.1)⟩)
                      (bun.posInGrp it.1))) = proj ∘ Z_big := by
                  funext trajs j; dsimp only [proj, Z_big, Function.comp_apply, otherSlotSigns]
                  split_ifs with hg
                  · have htr : ∀ (g' : Fin G) (hg' : g' = g₀) (t' : Fin (bun.circ g').L) (p' : Fin (bun.mGrp g')),
                        slotSignBit (trajs g' t') p' =
                        slotSignBit (trajs g₀ ⟨t'.val, lt_of_lt_of_eq t'.isLt (congrArg (fun g => (bun.circ g).L) hg')⟩)
                          (Fin.cast (congrArg bun.mGrp hg') p') := fun g' hg' => by subst hg'; intros; rfl
                    exact congrArg boolToQubit.symm (htr _ hg _ _)
                  · rfl
                have hcomp := condExpectSq_comp_le P_grps (fun trajs => slotSignOut (trajs g₀ tIdx) (bun.posInGrp i)) Z_big proj
                have hind := condExpectSq_prodPi_indep
                  (fun g : Fin G => AdaptiveBatchProtocol.outputLaw (bun.circ g).readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
                  g₀ (fun traj => slotSignOut (traj tIdx) (bun.posInGrp i)) (otherSlotSigns tIdx (bun.posInGrp i))
                have hrew_f : (fun (trajs : ∀ g : Fin G, Fin (bun.circ g).L → SlotOutcome (bun.mGrp g) (bun.circ g).k) =>
                    signVal ((fun (trajs' : ∀ g : Fin G, Fin (bun.circ g).L → SlotOutcome (bun.mGrp g) (bun.circ g).k) q =>
                    let it := e0.symm q
                    boolToQubit.symm (slotSignBit (trajs' (bun.grp it.1) ⟨it.2.val, lt_of_lt_of_eq it.2.isLt (hN0_all it.1)⟩)
                      (bun.posInGrp it.1))) trajs (e0 ⟨i, t_slot⟩))) =
                    (fun trajs => slotSignOut (trajs g₀ tIdx) (bun.posInGrp i)) := by
                  funext trajs; dsimp only; rw [Equiv.symm_apply_apply, signVal_boolToQubit_symm, qubitSign_slotSignBit]
                rw [hrew_f, hfac]
                exact hcomp.trans_eq hind
              calc ∑ t_slot : Fin (P_fb.N_cnt k'.val i),
                    probExpect Q (fun y => (signFullMean Q (e0 ⟨i, t_slot⟩) (fun r' => y r'.1)) ^ 2)
                  ≤ ∑ t_slot : Fin (P_fb.N_cnt k'.val i),
                      condExpectSq (AdaptiveBatchProtocol.outputLaw Cg.readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
                        (fun traj => slotSignOut (traj ⟨t_slot.val, hN_i ▸ t_slot.isLt⟩) (bun.posInGrp i))
                        (otherSlotSigns ⟨t_slot.val, hN_i ▸ t_slot.isLt⟩ (bun.posInGrp i)) :=
                    Finset.sum_le_sum fun t_slot _ => hslot_le t_slot
                _ = ∑ tIdx : Fin Cg.L,
                      condExpectSq (AdaptiveBatchProtocol.outputLaw Cg.readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
                        (fun traj => slotSignOut (traj tIdx) (bun.posInGrp i))
                        (otherSlotSigns tIdx (bun.posInGrp i)) :=
                    Equiv.sum_comp (finCongr hN_i) (fun tIdx =>
                      condExpectSq (AdaptiveBatchProtocol.outputLaw Cg.readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
                        (fun traj => slotSignOut (traj tIdx) (bun.posInGrp i))
                        (otherSlotSigns tIdx (bun.posInGrp i)))
                _ ≤ 4 * Cg.u ^ 2 := by
                    have hcu : Cg.u = t := (bun.hcirc_u g₀).trans hbun_t
                    have hck : Cg.k = bun.k := bun.hcirc_k g₀
                    exact (savedCircuit_readout_properties Cg (by rw [hcu]; exact ht_le_half)
                      (by rw [hcu, hck]; exact hlog_t) (by rw [hcu, hck]; exact hgrp_switch g₀) ρ).2.1 (bun.posInGrp i)
                _ = 4 * t ^ 2 := by rw [(bun.hcirc_u g₀).trans hbun_t]
          _ = 4 * t ^ 2 * (m : ℝ) := by simp [mul_comm]
      · -- Step `k' > 0`: `multiSlotLaw` → `≤ 4 * u^2 * m` directly from `hashed_slot_prediction_and_subgaussian` Part 3!
        have huk : P_fb.u k' = u := by dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hk0
        rw [huk]
        suffices hsuf : ∑ q : Fin (P_fb.S_shot k'.val), probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2) ≤
            4 * u ^ 2 * (m : ℝ) by linarith
        let e_pos : (Σ i : Fin m, Fin (P_fb.N_cnt k'.val i)) ≃ Fin (P_fb.S_shot k'.val) :=
          Fintype.equivFinOfCardEq (by simp [FeedbackProtocol.S_shot, Fintype.card_sigma, Fintype.card_fin])
        rw [← Equiv.sum_comp e_pos, Fintype.sum_sigma]
        let P_ms := multiSlotLaw (F_step k' (P_fb.yPastOf h k')) R_pos lam_u bun.hk L_u ρ
        have hN_pos : ∀ i : Fin m, P_fb.N_cnt k'.val i = L_u := fun i => by dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hk0
        have hterm_pos : ∀ (i : Fin m) (t_slot : Fin (P_fb.N_cnt k'.val i)),
            probExpect Q (fun y => (signFullMean Q (e_pos ⟨i, t_slot⟩) (fun r' => y r'.1)) ^ 2) ≤
              condExpectSq P_ms (fun traj => slotSignOut (traj ⟨t_slot.val, (hN_pos i) ▸ t_slot.isLt⟩) i)
                (otherSlotSigns ⟨t_slot.val, (hN_pos i) ▸ t_slot.isLt⟩ i) := by
          intro i t_slot
          have hQ_eq : Q = probMap (fun traj q =>
              let it := e_pos.symm q
              boolToQubit.symm (slotSignBit (traj ⟨it.2.val, (hN_pos it.1) ▸ it.2.isLt⟩) it.1)) P_ms := by
            dsimp only [Q, P_fb, transitionFeedbackProto, P_ms, F_step]
            rw [dite_eq_right hk0]; rfl
          rw [hQ_eq, signFullMean_sq_eq_condExpectSq]
          let tIdx : Fin L_u := ⟨t_slot.val, (hN_pos i) ▸ t_slot.isLt⟩
          let proj : ({p : Fin L_u × Fin m // p ≠ (tIdx, i)} → Qubit) →
              ({j : Fin (P_fb.S_shot k'.val) // j ≠ e_pos ⟨i, t_slot⟩} → Bool) := fun os j =>
            let it := e_pos.symm j.1
            have hne : (⟨it.2.val, (hN_pos it.1) ▸ it.2.isLt⟩, it.1) ≠ (tIdx, i) := by
              intro heq; apply j.2
              have hi_eq : it.1 = i := congrArg Prod.snd heq
              have ht_eq : it.2.val = t_slot.val := by simpa [tIdx] using congrArg (fun p => p.1.val) heq
              have hsig : it = ⟨i, t_slot⟩ := by
                rcases it with ⟨i', t'⟩
                dsimp only at hi_eq ht_eq
                subst hi_eq
                exact congrArg (Sigma.mk i') (Fin.ext ht_eq)
              simpa [it, hsig] using (Equiv.apply_symm_apply e_pos j.1).symm
            boolToQubit.symm (os ⟨(⟨it.2.val, (hN_pos it.1) ▸ it.2.isLt⟩, it.1), hne⟩)
          have hrew_f : (fun (traj : Fin L_u → SlotOutcome m bun.k) =>
              signVal ((fun (traj' : Fin L_u → SlotOutcome m bun.k) q =>
              let it := e_pos.symm q
              boolToQubit.symm (slotSignBit (traj' ⟨it.2.val, (hN_pos it.1) ▸ it.2.isLt⟩) it.1)) traj (e_pos ⟨i, t_slot⟩))) =
              fun traj => slotSignOut (traj tIdx) i := by
            funext traj; dsimp only; rw [Equiv.symm_apply_apply, signVal_boolToQubit_symm, qubitSign_slotSignBit]
          have hfac : (fun (traj : Fin L_u → SlotOutcome m bun.k)
              (j : {j : Fin (P_fb.S_shot k'.val) // j ≠ e_pos ⟨i, t_slot⟩}) =>
              let it := e_pos.symm j.1
              boolToQubit.symm (slotSignBit (traj ⟨it.2.val, (hN_pos it.1) ▸ it.2.isLt⟩) it.1)) =
              proj ∘ otherSlotSigns tIdx i := by
            funext traj j; rfl
          rw [hrew_f, hfac]
          exact condExpectSq_comp_le P_ms _ (otherSlotSigns tIdx i) proj
        calc ∑ i : Fin m, ∑ t_slot : Fin (P_fb.N_cnt k'.val i),
              probExpect Q (fun y => (signFullMean Q (e_pos ⟨i, t_slot⟩) (fun r' => y r'.1)) ^ 2)
            ≤ ∑ i : Fin m, ∑ tIdx : Fin L_u,
                condExpectSq P_ms (fun traj => slotSignOut (traj tIdx) i) (otherSlotSigns tIdx i) := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine (Finset.sum_le_sum fun t_slot _ => hterm_pos i t_slot).trans_eq ?_
              exact Equiv.sum_comp (finCongr (hN_pos i)) (fun tIdx =>
                condExpectSq P_ms (fun traj => slotSignOut (traj tIdx) i) (otherSlotSigns tIdx i))
          _ = ∑ tIdx : Fin L_u, ∑ i : Fin m,
                condExpectSq P_ms (fun traj => slotSignOut (traj tIdx) i) (otherSlotSigns tIdx i) := Finset.sum_comm
          _ ≤ 4 * u ^ 2 * (m : ℝ) :=
              (hashed_slot_prediction_and_subgaussian (F_step k' (P_fb.yPastOf h k')) R_pos
                bun.hk hL_u hu hu_le_half rfl hR_norm hsum_R_sq ρ).2.2.1
    calc probExpect P_fb.stepLaw (fun h => _)
        ≤ probExpect P_fb.stepLaw (fun _ => 8 * (P_fb.u k') ^ 2 * (m : ℝ)) := probExpect_mono _ hpt_h
      _ = 8 * (P_fb.u k') ^ 2 * (m : ℝ) := probExpect_const _ _
      _ ≤ 8 * (P_fb.u k') ^ 2 * E_k := mul_le_mul_of_nonneg_left hEk_ge (by positivity)
  -- `hmesh`: `M_cell k' i ≥ √(N_cnt k' i) / u_k'` gives `∑_i N / M^2 ≤ u_k'^2 * m`!
  have hmesh : ∀ k' : Fin (1 * rotStep r 1 + 1),
      ∑ i : Fin m, (P_fb.N_cnt k'.val i : ℝ) / ((P_fb.M_cell k'.val i : ℝ) ^ 2) ≤ (P_fb.u k') ^ 2 * (m : ℝ) := by
    intro k'
    calc ∑ i : Fin m, (P_fb.N_cnt k'.val i : ℝ) / ((P_fb.M_cell k'.val i : ℝ) ^ 2)
        ≤ ∑ _i : Fin m, (P_fb.u k') ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hM_ge : Real.sqrt (P_fb.N_cnt k'.val i : ℝ) / P_fb.u k' ≤ (P_fb.M_cell k'.val i : ℝ) := by
            have h1 : Real.sqrt (P_fb.N_cnt k'.val i : ℝ) / P_fb.u k' ≤
                (Nat.ceil (Real.sqrt (P_fb.N_cnt k'.val i : ℝ) / P_fb.u k') : ℝ) := Nat.le_ceil _
            exact h1.trans (Nat.cast_le.mpr (le_max_right 1 _))
          have hu_pos : 0 < P_fb.u k' := P_fb.hu_pos k'
          have hM_pos : (0 : ℝ) < (P_fb.M_cell k'.val i : ℝ) := Nat.cast_pos.mpr (P_fb.hM_cell k'.val i)
          have hsq := pow_le_pow_left₀ (by positivity) hM_ge 2
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
          rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
          have := (div_le_iff₀ (sq_pos_of_pos hu_pos)).mp hsq
          linarith
      _ = (P_fb.u k') ^ 2 * (m : ℝ) := by simp [mul_comm]
  -- `hsubg`: `C_sg = 2` from `hashed_slot_prediction_and_subgaussian` Part 5!
  have hsubg : ∀ (j : Fin (1 * rotStep r 1 + 1)), 0 < j.val → (j.val - 1) / rotStep r 1 = 1 - 1 →
      ∀ (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) (s_mgf : ℝ),
        let Q := P_fb.shotLaw j y_past
        let μ := probExpect Q (fun y => P_fb.shotSignSum j.val y i)
        probExpect Q (fun y => Real.exp (s_mgf * (P_fb.shotSignSum j.val y i - μ))) ≤
          Real.exp (2 * s_mgf ^ 2) := by
    intro j hj _ y_past i s_mgf Q μ
    have hN_j : ∀ i' : Fin m, P_fb.N_cnt j.val i' = L_u := fun i' => by
      dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hj.ne'
    have hQ : Q = probMap (fun traj q =>
        let it := (P_fb.shotEquiv j.val).symm q
        let slotIdx : Fin L_u := ⟨it.2.val, lt_of_lt_of_eq it.2.isLt (hN_j it.1)⟩
        boolToQubit.symm (slotSignBit (traj slotIdx) it.1))
        (multiSlotLaw (F_step j y_past) R_pos lam_u bun.hk L_u ρ) := by
      dsimp only [Q, P_fb, transitionFeedbackProto, F_step]
      rw [dite_eq_right hj.ne']; rfl
    have hμ : μ = probExpect (multiSlotLaw (F_step j y_past) R_pos lam_u bun.hk L_u ρ)
        (fun traj => hashedYOut L_u traj i) := by
      dsimp only [μ]; rw [hQ, probExpect_map]
      refine Finset.sum_congr rfl fun traj _ => by congr 1; exact hshotSign_pos j hj traj i
    have hLhs : probExpect Q (fun y => Real.exp (s_mgf * (P_fb.shotSignSum j.val y i - μ))) =
        probExpect (multiSlotLaw (F_step j y_past) R_pos lam_u bun.hk L_u ρ)
          (fun traj => Real.exp (s_mgf * (hashedYOut L_u traj i -
            probExpect (multiSlotLaw (F_step j y_past) R_pos lam_u bun.hk L_u ρ)
              (fun traj' => hashedYOut L_u traj' i)))) := by
      rw [hQ, probExpect_map, hμ]
      refine Finset.sum_congr rfl fun traj _ => ?_
      have hss := hshotSign_pos j hj traj i
      dsimp only at hss ⊢; rw [hss]
    rw [hLhs]
    have hs5 := (hashed_slot_prediction_and_subgaussian (F_step j y_past) R_pos bun.hk hL_u
      hu hu_le_half rfl hR_norm hsum_R_sq ρ).2.2.2.2 i s_mgf
    have h42 : 4 * s_mgf ^ 2 / 2 = 2 * s_mgf ^ 2 := by ring
    rwa [h42] at hs5
  -- Apply `prop_feedback_rates_general` by splitting on `hmode` (doubling vs jump)!
  have hdrift_mBar : probExpect P_fb.stepLaw (fun h =>
      vecNormSq (fun i =>
        (∑ j ∈ Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => 0 < j.val),
          P_fb.piWeight j * m_step j (P_fb.yPastOf h j) i) - b i)) ≤
      9 * ((1 : ℝ) / (r : ℝ)) * (V_fn ρ - 0 + (1 : ℝ) * (m : ℝ)) +
      32 * vecNormSq (fun i => P_fb.hVal 0 (fun j => Fin.elim0 j) i - b i) := by
    have hΛ_ge : feedbackGeneralLambda 8 1 2 pauliCHol ≤ pauliLambda := le_max_left _ _
    have hB_ge : pauliLambda * (rotStep r 1 : ℝ) ≤ (B : ℝ) := hpb.2.2.2.1
    have hu_sq : u ^ 2 ≤ (1 : ℝ) / (8192 * (1 + 1) * (r : ℝ)) :=
      (pow_le_pow_left₀ hu.le hu_le 2).trans hpb.2.2.1
    have hV_le_m : V_fn ρ ≤ (m : ℝ) := by
      have h1 := hvar_const ρ
      have hnn : 0 ≤ ∑ i : Fin m, (ρ.exp_val (R_pos i)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hCHol_nn : 0 ≤ pauliCHol := by
      unfold pauliCHol
      exact le_trans (by have := pauliZeta_pos; have := Real.log_pos one_lt_two; positivity) (le_max_left _ _)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rcases hmode with hdoub | ⟨hjump_lt, hjump_mt⟩
    · -- CASE 1: Doubling `u = 2 * t` (`ξ k = P_fb.u k`)
      by_cases hL1 : L_u = 1
      · -- Subcase 1a: `L_u = 1` → Option (i) `StepReplayOption.field` on `QubitVec m × QubitVec n`!
        let d_rep : Fin (1 * rotStep r 1) → Type := fun _ => QubitVec m × QubitVec n
        let σ₀_joint : MState (QubitVec m × QubitVec n) := (MState.pure (ketPlusAll m)) ⊗ᴹ ρ
        let T_op_joint : Fin m → HermitianMat (QubitVec m × QubitVec n) ℂ :=
          fun i => (1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ (R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ))
        let H₀_j := weakMeasH (0 : HermitianMat (QubitVec n) ℂ) R_pos lam_u
        let α_j : (Fin m → ℝ) → ℝ := fun cHat => (32 * u ^ 2) * ∑ i : Fin m, cHat i * b i
        let opts : ∀ j' : Fin (1 * rotStep r 1),
            StepReplayOption (j'.val + 1) m (P_fb.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) 1 (d_rep j') :=
          fun _ => StepReplayOption.field σ₀_joint H₀_j T_op_joint α_j
        have hH_eq : ∀ cHat : Fin m → ℝ,
            H₀_j + (∑ i : Fin m, ((32 * u ^ 2 / 1) * cHat i) • T_op_joint i) +
              α_j cHat • (1 : HermitianMat (QubitVec m × QubitVec n) ℂ) =
              weakMeasH (pauliFeedbackField bun.P_pos u cHat) R_pos lam_u := by
          intro cHat; apply Subtype.ext
          change (H₀_j + _ + _).mat = (weakMeasH _ R_pos lam_u).mat
          rw [HermitianMat.mat_add, HermitianMat.mat_add, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
            HermitianMat.mat_one, weakMeasH_eq_sum, weakMeasH_eq_sum]
          ext ⟨z₁, x⟩ ⟨z₂, y⟩
          simp only [T_op_joint, pauliFeedbackField, α_j, HermitianMat.kronecker_mat,
            HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
            HermitianMat.mat_one, HermitianMat.mat_zero, Matrix.add_apply, Matrix.sub_apply,
            Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Matrix.zero_apply, Complex.real_smul, smul_eq_mul, div_one]
          by_cases hz : z₁ = z₂
          · subst hz; simp only [↓reduceIte, one_mul, zero_add]
            rw [add_assoc]
            conv_rhs => rw [add_comm]
            congr 1
            by_cases hxy : x = y
            · subst hxy; simp only [↓reduceIte, mul_one, Finset.mul_sum, Complex.ofReal_sum]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              push_cast; ring
            · simp only [hxy, Prod.mk.injEq, and_false, ↓reduceIte, mul_zero, sub_zero, add_zero, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              push_cast; ring
          · simp [hz]
        have hms_L1 : ∀ (F : HermitianMat (QubitVec n) ℂ),
            multiSlotReplay F R_pos lam_u L_u hL_u ρ = replayState F R_pos lam_u ρ := fun F => by
          apply MState.ext_m; ext a b'
          have : Nonempty (Fin L_u) := ⟨⟨0, hL_u⟩⟩
          change (multiSlotReplay F R_pos lam_u L_u hL_u ρ).m a b' = _
          rw [multiSlotReplay, mixMState_mat, Matrix.sum_apply]
          have h0 : (⟨0, hL_u⟩ : Fin L_u) ∈ Finset.univ := Finset.mem_univ _
          rw [Finset.sum_eq_single ⟨0, hL_u⟩]
          · have hu1 : (unifProb (α := Fin L_u) ⟨0, hL_u⟩ : ℝ) = 1 := by
              change (Fintype.card (Fin L_u) : ℝ)⁻¹ = 1; simp [hL1]
            simp only [Matrix.smul_apply, hu1, Complex.ofReal_one, one_smul, slotReplayState, slotInputState]
          · intro t' _ hne; exfalso; apply hne; ext; omega
          · intro hm'; exact False.elim (hm' h0)
        simpa [r] using (prop_feedback_rates_general le_rfl hr1 zero_lt_one le_rfl P_fb P_fb.u u
          (fun k' => by dsimp only [P_fb, transitionFeedbackProto]; split_ifs; rw [hbun_t]; exact ht_le; exact le_rfl)
          (fun j hj _ => by dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hj.ne')
          P_fb.hu_pos (fun _ => le_rfl)
          (fun k₁ k₂ hle => by
            dsimp only [P_fb, transitionFeedbackProto]
            by_cases h1 : k₁.val = 0 <;> by_cases h2 : k₂.val = 0
            · simp [h1, h2]
            · simp [h1, h2, hbun_t, ht_le]
            · omega
            · simp [h1, h2])
          (fun k₁ k₂ hlt _ => by
            dsimp only [P_fb, transitionFeedbackProto]
            by_cases h1 : k₁.val = 0 <;> by_cases h2 : k₂.val = 0
            · simp [h1, h2]; linarith [bun.ht]
            · simp [h1, h2, hbun_t, hdoub]
            · omega
            · simp [h1, h2]; linarith)
          b (V_fn ρ) 0 (m : ℝ) (hV_fn_nn ρ) hm_nn
          8 1 2 pauliCHol 2 pauliLambda (by norm_num) (by norm_num) (by norm_num) hCHol_nn (by norm_num)
          hu_sq hΛ_ge hB_ge m_step (fun _ => by funext i; dsimp only [m_step, σ_step, b, R_pos]; simp)
          V_step (fun _ _ _ => hV_fn_nn _) hΔ_bound hβ_bound hnoise_cond hmesh
          (d_rep := d_rep) opts
          (fun j' y_past i => by
            have hj : 0 < j'.val + 1 := Nat.succ_pos _
            have huj : P_fb.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ = u := by
              dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hj.ne'
            dsimp only [opts, StepReplayOption.avgExpVal, StepReplayOption.driftOp]
            rw [huj, hH_eq]
            change ∫ r' in (0 : ℝ)..1,
                (weakMeasState (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ y_past) R_pos lam_u ρ r').exp_val
                  ((1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ (R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ))) = _
            simp_rw [weakMeasState_exp_val_data]
            rw [← replayState_exp_val, ← hms_L1, mstate_exp_val_sub,
              MState.exp_val_smul, MState.exp_val_one, mul_one]
            simp [m_step, σ_step])
          (fun j' => by
            have hj : 0 < j'.val + 1 := Nat.succ_pos _
            have huj : P_fb.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ = u := by
              dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hj.ne'
            have hpt : ∀ h, ∑ i : Fin m, (opts j').avgExpVal (r := r) (g := 1) (γ := 1) ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
                (P_fb.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)
                (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) ≤ 2 * (m : ℝ) := fun h => by
              have hterm : ∀ i : Fin m, (opts j').avgExpVal (r := r) (g := 1) (γ := 1) ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
                  (P_fb.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)
                  (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) =
                  (σ_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)).exp_val
                    ((R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2) := fun i => by
                dsimp only [opts, StepReplayOption.avgExpVal, StepReplayOption.driftOp]
                rw [huj, hH_eq]
                have hT2 : (T_op_joint i).mat * (T_op_joint i).mat =
                    ((1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ ((R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2)).mat := by
                  dsimp only [T_op_joint]
                  rw [HermitianMat.kronecker_mat, HermitianMat.kronecker_mat, ← Matrix.mul_kronecker_mul,
                    HermitianMat.mat_one, Matrix.one_mul, HermitianMat.mat_pow, sq]
                rw [hT2]
                change ∫ r' in (0 : ℝ)..1,
                    (weakMeasState (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)) R_pos lam_u ρ r').exp_val
                      ((1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ ((R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2)) = _
                simp_rw [weakMeasState_exp_val_data]
                rw [← replayState_exp_val, ← hms_L1]
                simp [σ_step]
              simp_rw [hterm]
              have hd2 := drift_test_second_moment_bound R_pos b (σ_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩))
              have hsq1 : ∑ i : Fin m, (σ_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)).exp_val (R_pos i ^ 2) = (m : ℝ) / 4 := by
                have : ∀ i : Fin m, (σ_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)).exp_val (R_pos i ^ 2) = 1 / 4 := fun i => by
                  dsimp only [R_pos]; rw [singleTestOp_sq, MState.exp_val_smul, MState.exp_val_one, mul_one]
                simp [this]; ring
              have hb2 : ∑ i : Fin m, (b i) ^ 2 ≤ (m : ℝ) / 4 := by
                have := hvar_const ρ; linarith [hV_fn_nn ρ]
              linarith
            have hEj_ge : (m : ℝ) ≤ (m : ℝ) + probExpect P_fb.stepLaw (fun h =>
                V_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) - 0 +
                vecNormSq (fun i => m_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) i - b i)) := by
              have hnn : 0 ≤ probExpect P_fb.stepLaw (fun h =>
                  V_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) - 0 +
                  vecNormSq (fun i => m_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) i - b i)) :=
                probExpect_nonneg P_fb.stepLaw fun h =>
                  add_nonneg (sub_nonneg.mpr (hV_fn_nn _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              linarith
            exact (probExpect_mono _ hpt).trans (by rw [probExpect_const]; linarith))
          (fun _ _ _ _ _ _ heq => by cases heq)
          hsubg).1
      · -- Subcase 1b: `L_u > 1` → Option (ii) `StepReplayOption.holevo` with `hashed_dimension_holevo_bound`!
        have hL_gt : 1 < L_u := by omega
        have : Nonempty (Fin L_u) := ⟨⟨0, hL_u⟩⟩
        let d_rep : Fin (1 * rotStep r 1) → Type := fun _ => QubitVec n
        let T_op : Fin m → HermitianMat (QubitVec n) ℂ := fun i => R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)
        let opts : ∀ j' : Fin (1 * rotStep r 1),
            StepReplayOption (j'.val + 1) m (P_fb.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) 1 (d_rep j') :=
          fun j' => StepReplayOption.holevo (Fin L_u) inferInstance (unifProb (α := Fin L_u))
            (fun t' y_past => slotReplayState (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ y_past) R_pos lam_u ρ t'.val) T_op
        simpa [r] using (prop_feedback_rates_general le_rfl hr1 zero_lt_one le_rfl P_fb P_fb.u u
          (fun k' => by dsimp only [P_fb, transitionFeedbackProto]; split_ifs; rw [hbun_t]; exact ht_le; exact le_rfl)
          (fun j hj _ => by dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hj.ne')
          P_fb.hu_pos (fun _ => le_rfl)
          (fun k₁ k₂ hle => by
            dsimp only [P_fb, transitionFeedbackProto]
            by_cases h1 : k₁.val = 0 <;> by_cases h2 : k₂.val = 0
            · simp [h1, h2]
            · simp [h1, h2, hbun_t, ht_le]
            · omega
            · simp [h1, h2])
          (fun k₁ k₂ hlt _ => by
            dsimp only [P_fb, transitionFeedbackProto]
            by_cases h1 : k₁.val = 0 <;> by_cases h2 : k₂.val = 0
            · simp [h1, h2]; linarith [bun.ht]
            · simp [h1, h2, hbun_t, hdoub]
            · omega
            · simp [h1, h2]; linarith)
          b (V_fn ρ) 0 (m : ℝ) (hV_fn_nn ρ) hm_nn
          8 1 2 pauliCHol 2 pauliLambda (by norm_num) (by norm_num) (by norm_num) hCHol_nn (by norm_num)
          hu_sq hΛ_ge hB_ge m_step (fun _ => by funext i; dsimp only [m_step, σ_step, b, R_pos]; simp)
          V_step (fun _ _ _ => hV_fn_nn _) hΔ_bound hβ_bound hnoise_cond hmesh
          (d_rep := d_rep) opts
          (fun j' y_past i => by
            have hj : 0 < j'.val + 1 := Nat.succ_pos _
            dsimp only [opts, StepReplayOption.avgExpVal, StepReplayOption.driftOp, T_op]
            have h1 : ∑ t' : Fin L_u, (unifProb t' : ℝ) *
                  ((slotReplayState (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ y_past) R_pos lam_u ρ t'.val).m *
                    (R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)).mat).trace.re =
                (multiSlotReplay (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ y_past) R_pos lam_u L_u hL_u ρ).exp_val
                  (R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) := by
              rw [multiSlotReplay_exp_val, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t' _ => by
                simp only [unifProb, Fintype.card_fin]; rfl
            rw [h1, mstate_exp_val_sub, MState.exp_val_smul, MState.exp_val_one, mul_one]
            simp [m_step, σ_step])
          (fun j' => by
            have hj : 0 < j'.val + 1 := Nat.succ_pos _
            have hpt : ∀ h, ∑ i : Fin m, (opts j').avgExpVal (r := r) (g := 1) (γ := 1) ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
                (P_fb.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)
                (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) ≤ 2 * (m : ℝ) := fun h => by
              have hterm : ∀ i : Fin m, (opts j').avgExpVal (r := r) (g := 1) (γ := 1) ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
                  (P_fb.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)
                  (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) =
                  (σ_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)).exp_val
                    ((R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2) := fun i => by
                dsimp only [opts, StepReplayOption.avgExpVal, StepReplayOption.driftOp, T_op, σ_step]
                rw [ite_eq_right hj.ne', multiSlotReplay_exp_val, Finset.mul_sum]
                refine Finset.sum_congr rfl fun t' _ => by
                  have hu_eq : (unifProb (α := Fin L_u) t' : ℝ) = (L_u : ℝ)⁻¹ := by
                    change (Fintype.card (Fin L_u) : ℝ)⁻¹ = _; simp
                  rw [hu_eq]; congr 1
                  rw [exp_val_eq_re_trace, HermitianMat.mat_pow, sq]; rfl
              simp_rw [hterm]
              have hd2 := drift_test_second_moment_bound R_pos b (σ_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩))
              have hsq1 : ∑ i : Fin m, (σ_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)).exp_val (R_pos i ^ 2) = (m : ℝ) / 4 := by
                have : ∀ i : Fin m, (σ_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)).exp_val (R_pos i ^ 2) = 1 / 4 := fun i => by
                  dsimp only [R_pos]; rw [singleTestOp_sq, MState.exp_val_smul, MState.exp_val_one, mul_one]
                simp [this]; ring
              have hb2 : ∑ i : Fin m, (b i) ^ 2 ≤ (m : ℝ) / 4 := by
                have := hvar_const ρ; linarith [hV_fn_nn ρ]
              linarith
            have hEj_ge : (m : ℝ) ≤ (m : ℝ) + probExpect P_fb.stepLaw (fun h =>
                V_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) - 0 +
                vecNormSq (fun i => m_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) i - b i)) := by
              have hnn : 0 ≤ probExpect P_fb.stepLaw (fun h =>
                  V_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) - 0 +
                  vecNormSq (fun i => m_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) i - b i)) :=
                probExpect_nonneg P_fb.stepLaw fun h =>
                  add_nonneg (sub_nonneg.mpr (hV_fn_nn _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              linarith
            exact (probExpect_mono _ hpt).trans (by rw [probExpect_const]; linarith))
          (fun j' Stop instFin q τ T_op' heq enc => by
            cases heq
            have hj : 0 < j'.val + 1 := Nat.succ_pos _
            have huj : P_fb.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ = u := by
              dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hj.ne'
            rw [huj]
            have hdim : Fintype.card (QubitVec n) ≤ 2 ^ (8 * bun.k) := by
              rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
              have hn_le : n ≤ 8 * bun.k := by exact_mod_cast hn_lt_8k.le
              exact Nat.pow_le_pow_right (by norm_num) hn_le
            calc ∑ t' : Fin L_u, (unifProb t' : ℝ) *
                  WUP.InfoGain.holevoInfo (uniformSigns P_fb.totalBits)
                    (fun s => slotReplayState (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (enc s)) R_pos lam_u ρ t'.val)
                ≤ ∑ t' : Fin L_u, (unifProb t' : ℝ) * ((Real.log 2 / (4 * pauliZeta)) * (m : ℝ) * u ^ 2) := by
                  refine Finset.sum_le_sum fun t' _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg _ t')
                  rw [WUP.FeedbackInfo.holevoInfo_eq_weakMeas_holevoInfo]
                  have hhb := hashed_dimension_holevo_bound pauliZeta_pos hL_spec.2 hL_gt hdim
                    (uniformSigns P_fb.totalBits)
                    (fun s => slotReplayState (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (enc s)) R_pos lam_u ρ t'.val)
                  exact hhb.2.1.trans hhb.2.2.le
              _ = (Real.log 2 / (4 * pauliZeta)) * u ^ 2 * (m : ℝ) := by
                  rw [← Finset.sum_mul, (unifProb (α := Fin L_u)).normalized, one_mul]; ring
              _ ≤ pauliCHol * u ^ 2 * (m : ℝ) := by
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg u)) hm_nn)
          hsubg).1
    · -- CASE 2: Jump `u > 2 * t` with `pauliC1^2 * d / 16 ≤ m * t^2` (`ξ k = t`, Option (ii) with `dephaseCentral P_all`!)
      have : Nonempty (Fin L_u) := ⟨⟨0, hL_u⟩⟩
      let d_rep : Fin (1 * rotStep r 1) → Type := fun _ => QubitVec n
      let T_op : Fin m → HermitianMat (QubitVec n) ℂ := fun i => R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)
      let opts : ∀ j' : Fin (1 * rotStep r 1), StepReplayOption (j'.val + 1) m t 1 (d_rep j') :=
        fun j' => StepReplayOption.holevo (Fin L_u) inferInstance (unifProb (α := Fin L_u))
          (fun t' y_past => dephaseCentral P_all (slotReplayState (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ y_past) R_pos lam_u ρ t'.val)) T_op
      have hdeph_pres : ∀ (σ : MState (QubitVec n)) (i : Fin m),
          (dephaseCentral P_all σ).exp_val (R_pos i) = σ.exp_val (R_pos i) := fun σ i => by
        rcases hbun_P i with ⟨j, hj⟩
        have hc := central_pauli_dephasing_holevo P_all σ (ProbDistribution.constant (0 : Fin 1))
          (fun _ => 1) (fun _ => Matrix.mem_unitaryGroup_iff.mpr (by simp)) (fun _ => (pauliAlg P_all).one_mem)
        rcases hc with ⟨_, _, _, hmean, _⟩
        dsimp only [R_pos, singleTestOp]
        rw [hj, MState.exp_val_smul, MState.exp_val_smul, hmean j]
      simpa [r] using (prop_feedback_rates_general le_rfl hr1 zero_lt_one le_rfl P_fb (fun _ => t) u
        (fun k' => by dsimp only [P_fb, transitionFeedbackProto]; split_ifs; rw [hbun_t]; exact ht_le; exact le_rfl)
        (fun j hj _ => by dsimp only [P_fb, transitionFeedbackProto]; exact ite_eq_right hj.ne')
        (fun _ => ht_pos)
        (fun k' => by dsimp only [P_fb, transitionFeedbackProto]; split_ifs; rw [hbun_t]; exact ht_le)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => by linarith)
        b (V_fn ρ) 0 (m : ℝ) (hV_fn_nn ρ) hm_nn
        8 1 2 pauliCHol 2 pauliLambda (by norm_num) (by norm_num) (by norm_num) hCHol_nn (by norm_num)
        hu_sq hΛ_ge hB_ge m_step (fun _ => by funext i; dsimp only [m_step, σ_step, b, R_pos]; simp)
        V_step (fun _ _ _ => hV_fn_nn _) hΔ_bound hβ_bound hnoise_cond hmesh
        (d_rep := d_rep) opts
        (fun j' y_past i => by
          have hj : 0 < j'.val + 1 := Nat.succ_pos _
          dsimp only [opts, StepReplayOption.avgExpVal, StepReplayOption.driftOp, T_op]
          have hterm : ∀ t' : Fin L_u,
              ((dephaseCentral P_all (slotReplayState (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ y_past) R_pos lam_u ρ t'.val)).m *
                (R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)).mat).trace.re =
              (slotReplayState (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ y_past) R_pos lam_u ρ t'.val).exp_val
                (R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) := fun t' => by
            change (dephaseCentral P_all _).exp_val _ = _
            rw [mstate_exp_val_sub, mstate_exp_val_sub,
              MState.exp_val_smul, MState.exp_val_smul, MState.exp_val_one, MState.exp_val_one, hdeph_pres]
          simp_rw [hterm]
          have h1 : ∑ t' : Fin L_u, (unifProb t' : ℝ) *
                (slotReplayState (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ y_past) R_pos lam_u ρ t'.val).exp_val
                  (R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) =
              (multiSlotReplay (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ y_past) R_pos lam_u L_u hL_u ρ).exp_val
                (R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) := by
            rw [multiSlotReplay_exp_val, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t' _ => by
              have hu_eq : (unifProb (α := Fin L_u) t' : ℝ) = (L_u : ℝ)⁻¹ := by
                change (Fintype.card (Fin L_u) : ℝ)⁻¹ = _; simp
              rw [hu_eq]
          rw [h1, mstate_exp_val_sub, MState.exp_val_smul, MState.exp_val_one, mul_one]
          simp [m_step, σ_step])
        (fun j' => by
          have hj : 0 < j'.val + 1 := Nat.succ_pos _
          have hpt : ∀ h, ∑ i : Fin m, (opts j').avgExpVal (r := r) (g := 1) (γ := 1) ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
              t (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)
              (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) ≤ 2 * (m : ℝ) := fun h => by
            have hterm : ∀ i : Fin m, (opts j').avgExpVal (r := r) (g := 1) (γ := 1) ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
                t (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)
                (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) =
                (σ_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)).exp_val
                  ((R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2) := fun i => by
              have hsq_exp : ∀ σ : MState (QubitVec n),
                  (dephaseCentral P_all σ).exp_val ((R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2) =
                  σ.exp_val ((R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2) := fun σ => by
                have halg : (R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2 =
                    (1 / 4 + (b i) ^ 2) • (1 : HermitianMat (QubitVec n) ℂ) - (2 * b i) • R_pos i := by
                  apply Subtype.ext
                  change ((R_pos i - b i • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2).mat =
                    ((1 / 4 + (b i) ^ 2) • (1 : HermitianMat (QubitVec n) ℂ) - (2 * b i) • R_pos i).mat
                  rw [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_sub, HermitianMat.mat_smul,
                    HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.sub_mul, Matrix.mul_sub,
                    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
                  have hR2 : (R_pos i).mat * (R_pos i).mat = (1 / 4 : ℝ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
                    have := congrArg HermitianMat.mat (singleTestOp_sq (bun.P_pos i))
                    simpa [R_pos, HermitianMat.mat_pow, sq] using this
                  rw [hR2]; ext x y
                  simp [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]; push_cast; ring
                rw [halg, mstate_exp_val_sub, mstate_exp_val_sub,
                  MState.exp_val_smul, MState.exp_val_smul, MState.exp_val_smul, MState.exp_val_smul,
                  MState.exp_val_one, MState.exp_val_one, hdeph_pres]
              dsimp only [opts, StepReplayOption.avgExpVal, StepReplayOption.driftOp, T_op, σ_step]
              rw [ite_eq_right hj.ne', multiSlotReplay_exp_val, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t' _ => by
                have hu_eq : (unifProb (α := Fin L_u) t' : ℝ) = (L_u : ℝ)⁻¹ := by
                  change (Fintype.card (Fin L_u) : ℝ)⁻¹ = _; simp
                rw [hu_eq]; congr 1
                have hsq := hsq_exp (slotReplayState (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)) R_pos lam_u ρ t'.val)
                rw [← hsq, exp_val_eq_re_trace, HermitianMat.mat_pow, sq]; rfl
            simp_rw [hterm]
            have hd2 := drift_test_second_moment_bound R_pos b (σ_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩))
            have hsq1 : ∑ i : Fin m, (σ_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)).exp_val (R_pos i ^ 2) = (m : ℝ) / 4 := by
              have : ∀ i : Fin m, (σ_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩)).exp_val (R_pos i ^ 2) = 1 / 4 := fun i => by
                dsimp only [R_pos]; rw [singleTestOp_sq, MState.exp_val_smul, MState.exp_val_one, mul_one]
              simp [this]; ring
            have hb2 : ∑ i : Fin m, (b i) ^ 2 ≤ (m : ℝ) / 4 := by
              have := hvar_const ρ; linarith [hV_fn_nn ρ]
            linarith
          have hEj_ge : (m : ℝ) ≤ (m : ℝ) + probExpect P_fb.stepLaw (fun h =>
              V_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) - 0 +
              vecNormSq (fun i => m_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) i - b i)) := by
            have hnn : 0 ≤ probExpect P_fb.stepLaw (fun h =>
                V_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) - 0 +
                vecNormSq (fun i => m_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (P_fb.yPastOf h ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) i - b i)) :=
              probExpect_nonneg P_fb.stepLaw fun h =>
                add_nonneg (sub_nonneg.mpr (hV_fn_nn _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            linarith
          exact (probExpect_mono _ hpt).trans (by rw [probExpect_const]; linarith))
        (fun j' Stop instFin q τ T_op' heq enc => by
          cases heq
          have h2d_le : 2 * (d : ℝ) * Real.log 2 ≤ (32 * Real.log 2 / pauliC1 ^ 2) * t ^ 2 * (m : ℝ) := by
            have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
            have hc12 : 0 < pauliC1 ^ 2 := sq_pos_of_pos pauliC1_pos
            have h1 : (d : ℝ) ≤ 16 * ((m : ℝ) * t ^ 2) / pauliC1 ^ 2 := by
              rw [le_div_iff₀ hc12]; linarith
            calc 2 * (d : ℝ) * Real.log 2
                ≤ 2 * (16 * ((m : ℝ) * t ^ 2) / pauliC1 ^ 2) * Real.log 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hlog2.le
              _ = (32 * Real.log 2 / pauliC1 ^ 2) * t ^ 2 * (m : ℝ) := by ring
          calc ∑ t' : Fin L_u, (unifProb t' : ℝ) *
                WUP.InfoGain.holevoInfo (uniformSigns P_fb.totalBits)
                  (fun s => dephaseCentral P_all (slotReplayState (F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (enc s)) R_pos lam_u ρ t'.val))
              ≤ ∑ t' : Fin L_u, (unifProb t' : ℝ) * (2 * (d : ℝ) * Real.log 2) := by
                refine Finset.sum_le_sum fun t' _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg _ t')
                exact (slotReplayState_pauli_dephase_holevo P_all hrank bun.P_pos hbun_P
                  (fun s => F_step ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ (enc s))
                  (fun s => pauliFeedbackField_mem_pauliAlg P_all bun.P_pos hbun_P u _)
                  lam_u ρ t'.val (uniformSigns P_fb.totalBits)).2
            _ = 2 * (d : ℝ) * Real.log 2 := by rw [← Finset.sum_mul, (unifProb (α := Fin L_u)).normalized, one_mul]
            _ ≤ (32 * Real.log 2 / pauliC1 ^ 2) * t ^ 2 * (m : ℝ) := h2d_le
            _ ≤ pauliCHol * t ^ 2 * (m : ℝ) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t)) hm_nn)
        hsubg).1
  -- Bound initial bias `vecNormSq β₀ ≤ 16 * pauliEta0^2 * a^2 * (m + D_in)` via `rescaled_ratio_bias`!
  have hβ0_bound : vecNormSq (fun i => P_fb.hVal 0 (fun j => Fin.elim0 j) i - b i) ≤
      16 * pauliEta0 ^ 2 * a ^ 2 * ((m : ℝ) + D_in) := by
    have hrr := (rescaled_ratio_bias pauliEta0_pos pauliEta0_le pauliC1_pos pauliC1_le
      ha_pos ha_le ht_pos.le (ht_le.trans hu_le)).2.2.2 (Fin m) Finset.univ b p_pos z_prev mbar_prev
      (fun i => probExpect (AdaptiveBatchProtocol.outputLaw (bun.circ (bun.grp i)).readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
        (fun traj => hashedYOut (bun.circ (bun.grp i)).L traj (bun.posInGrp i)) / (2 * t))
    have hcond : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        |p_pos i - (b i) ^ 2| ≤ pauliEta0 * a ^ 2 ∧ 2 * a ^ 2 ≤ p_pos i ∧
        p_pos i / 2 ≤ |z_prev i| ∧
        |probExpect (AdaptiveBatchProtocol.outputLaw (bun.circ (bun.grp i)).readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
          (fun traj => hashedYOut (bun.circ (bun.grp i)).L traj (bun.posInGrp i)) / (2 * t) - mbar_prev i| ≤ t ^ 2 := by
      intro i _
      refine ⟨(hpilot i).1, (hpilot i).2, hpass_prev i, ?_⟩
      have hcu : (bun.circ (bun.grp i)).u = t := (bun.hcirc_u (bun.grp i)).trans hbun_t
      have hck : (bun.circ (bun.grp i)).k = bun.k := bun.hcirc_k (bun.grp i)
      have hp := (savedCircuit_readout_properties (bun.circ (bun.grp i)) (by rw [hcu]; exact ht_le_half)
        (by rw [hcu, hck]; exact hlog_t) (by rw [hcu, hck]; exact hgrp_switch (bun.grp i)) ρ).1 (bun.posInGrp i)
      rw [hcu] at hp
      simpa [mbar_prev, PauliSavedCircuit.tests, bun.hpos_P i] using hp
    have hres := hrr hcond
    -- Show `P_fb.hVal 0 _ i = (p_pos i / z_prev i) * hbar_prev i`
    have hh0_eq : ∀ i : Fin m, P_fb.hVal 0 (fun j => Fin.elim0 j) i =
        (p_pos i / z_prev i) *
          (probExpect (AdaptiveBatchProtocol.outputLaw (bun.circ (bun.grp i)).readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
            (fun traj => hashedYOut (bun.circ (bun.grp i)).L traj (bun.posInGrp i)) / (2 * t)) := by
      intro i
      let g₀ := bun.grp i
      let P_grps := probProdPi fun g : Fin G =>
        AdaptiveBatchProtocol.outputLaw (bun.circ g).readoutProto (AdaptiveBatchProtocol.iidSupply ρ)
      have h0 : (0 : Fin (1 * rotStep r 1 + 1)).val = 0 := rfl
      have hshot0 : P_fb.shotLaw 0 (fun j => Fin.elim0 j) =
          probMap (fun (trajs : ∀ g : Fin G, Fin (bun.circ g).L → SlotOutcome (bun.mGrp g) (bun.circ g).k) q =>
            let it := (P_fb.shotEquiv 0).symm q
            boolToQubit.symm (slotSignBit (trajs (bun.grp it.1) ⟨it.2.val, it.2.isLt⟩) (bun.posInGrp it.1))) P_grps := by
        dsimp only [P_fb, transitionFeedbackProto, P_grps]
        rw [dite_eq_left h0]; rfl
      have hd0 : P_fb.d_mult 0 i = p_pos i / z_prev i := rfl
      have hu0 : P_fb.u 0 = t := by dsimp only [P_fb, transitionFeedbackProto]; rw [ite_eq_left h0, hbun_t]
      unfold FeedbackProtocol.hVal
      rw [hd0, hu0, hshot0]
      have hrearr : ∀ x : ℝ, (p_pos i / z_prev i) / (2 * t) * x = (p_pos i / z_prev i) * (x / (2 * t)) := fun x => by ring
      rw [hrearr]
      congr 1; congr 1
      have hpm : probExpect (probMap (fun (trajs : ∀ g : Fin G, Fin (bun.circ g).L → SlotOutcome (bun.mGrp g) (bun.circ g).k) q =>
          let it := (P_fb.shotEquiv 0).symm q
          boolToQubit.symm (slotSignBit (trajs (bun.grp it.1) ⟨it.2.val, it.2.isLt⟩) (bun.posInGrp it.1))) P_grps)
          (fun y => P_fb.shotSignSum 0 y i) =
        probExpect P_grps (fun trajs => P_fb.shotSignSum 0 (fun q =>
          let it := (P_fb.shotEquiv 0).symm q
          boolToQubit.symm (slotSignBit (trajs (bun.grp it.1) ⟨it.2.val, it.2.isLt⟩) (bun.posInGrp it.1))) i) := by
        unfold probExpect
        simp_rw [probMap_apply, Finset.sum_filter, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun trajs _ => ?_
        rw [Finset.sum_eq_single (fun q => let it := (P_fb.shotEquiv 0).symm q;
            boolToQubit.symm (slotSignBit (trajs (bun.grp it.1) ⟨it.2.val, it.2.isLt⟩) (bun.posInGrp it.1)))
          (fun _ _ hne => by simp [Ne.symm hne]) (fun h => False.elim (h (Finset.mem_univ _)))]
        simp
      refine hpm.trans ?_
      have hsign_eq : ∀ trajs : (∀ g : Fin G, Fin (bun.circ g).L → SlotOutcome (bun.mGrp g) (bun.circ g).k),
          P_fb.shotSignSum 0 (fun q =>
            let it := (P_fb.shotEquiv 0).symm q
            boolToQubit.symm (slotSignBit (trajs (bun.grp it.1) ⟨it.2.val, it.2.isLt⟩) (bun.posInGrp it.1))) i =
          hashedYOut (bun.circ g₀).L (trajs g₀) (bun.posInGrp i) := fun trajs => by
        unfold FeedbackProtocol.shotSignSum hashedYOut
        have hN_i : P_fb.N_cnt 0 i = (bun.circ g₀).L := rfl
        rw [hN_i]
        refine congrArg₂ (· * ·) (by simp [one_div]) ?_
        let e0 : (Σ i' : Fin m, Fin (P_fb.N_cnt 0 i')) ≃ Fin (P_fb.S_shot 0) := P_fb.shotEquiv 0
        let eSlot : Fin (bun.circ g₀).L ≃ {q : Fin (P_fb.S_shot 0) // P_fb.shotCoord 0 q = i} :=
          { toFun := fun t' => ⟨e0 ⟨i, t'⟩, by
              dsimp only [FeedbackProtocol.shotCoord, e0]; rw [Equiv.symm_apply_apply]⟩
            invFun := fun ⟨q, hq⟩ => ⟨((e0.symm q).2).val, by
              have h1 : (e0.symm q).1 = i := hq
              exact lt_of_lt_of_eq ((e0.symm q).2).isLt (by rw [h1, hN_i])⟩
            left_inv := fun t' => by ext; dsimp only; rw [Equiv.symm_apply_apply]
            right_inv := fun ⟨q, hq⟩ => Subtype.ext (by
              dsimp only
              have h1 : (e0.symm q).1 = i := hq
              have hsig : ∀ (x : Σ i' : Fin m, Fin (P_fb.N_cnt 0 i')) (hx : x.1 = i),
                  (⟨i, ⟨x.2.val, lt_of_lt_of_eq x.2.isLt (by rw [hx, hN_i])⟩⟩ :
                    Σ i' : Fin m, Fin (P_fb.N_cnt 0 i')) = x := by
                rintro ⟨i', t'⟩ rfl; rfl
              conv_rhs => rw [← Equiv.apply_symm_apply e0 q]
              exact congrArg e0 (hsig (e0.symm q) h1)) }
        rw [← Finset.sum_coe_sort (Finset.univ.filter fun q : Fin (P_fb.S_shot 0) => P_fb.shotCoord 0 q = i)]
        let eSub : {q : Fin (P_fb.S_shot 0) // q ∈ Finset.univ.filter fun q => P_fb.shotCoord 0 q = i} ≃
            {q : Fin (P_fb.S_shot 0) // P_fb.shotCoord 0 q = i} :=
          { toFun := fun ⟨q, hq⟩ => ⟨q, (Finset.mem_filter.mp hq).2⟩
            invFun := fun ⟨q, hq⟩ => ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [← Equiv.sum_comp (eSlot.trans eSub.symm)]
        refine Finset.sum_congr rfl fun t' _ => ?_
        dsimp only [eSub, eSlot, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        simp only [signVal_boolToQubit_symm, qubitSign_slotSignBit]
        generalize hq : (P_fb.shotEquiv 0).symm (e0 ⟨i, t'⟩) = q
        have hq_eq : q = ⟨i, t'⟩ := hq.symm.trans (Equiv.symm_apply_apply (P_fb.shotEquiv 0) _)
        subst hq_eq; rfl
      have hmarg : probExpect P_grps (fun trajs => hashedYOut (bun.circ g₀).L (trajs g₀) (bun.posInGrp i)) =
          probExpect (AdaptiveBatchProtocol.outputLaw (bun.circ g₀).readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
            (fun traj => hashedYOut (bun.circ g₀).L traj (bun.posInGrp i)) := by
        let e : (∀ g : Fin G, Fin (bun.circ g).L → SlotOutcome (bun.mGrp g) (bun.circ g).k) ≃
            (Fin (bun.circ g₀).L → SlotOutcome (bun.mGrp g₀) (bun.circ g₀).k) ×
            (∀ g : {g : Fin G // g ≠ g₀}, Fin (bun.circ g.1).L → SlotOutcome (bun.mGrp g.1) (bun.circ g.1).k) :=
          { toFun := fun xs => (xs g₀, fun g => xs g.1)
            invFun := fun p g => if h : g = g₀ then h ▸ p.1 else p.2 ⟨g, h⟩
            left_inv := fun xs => funext fun g => by
              by_cases h : g = g₀
              · subst h; simp
              · simp [dite_eq_right h]
            right_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun ⟨_, hg⟩ => by simp [dite_eq_right hg]) }
        unfold probExpect
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x₀ _ => ?_
        have hfac : ∀ rest, (P_grps (e.symm (x₀, rest)) : ℝ) * hashedYOut (bun.circ g₀).L (e.symm (x₀, rest) g₀) (bun.posInGrp i) =
            ((AdaptiveBatchProtocol.outputLaw (bun.circ g₀).readoutProto (AdaptiveBatchProtocol.iidSupply ρ) x₀ : ℝ) *
              hashedYOut (bun.circ g₀).L x₀ (bun.posInGrp i)) *
            ∏ g : {g : Fin G // g ≠ g₀}, (AdaptiveBatchProtocol.outputLaw (bun.circ g.1).readoutProto
              (AdaptiveBatchProtocol.iidSupply ρ) (rest g) : ℝ) := fun rest => by
          have he1 : e.symm (x₀, rest) g₀ = x₀ := by simp [e]
          rw [he1, probProdPi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g₀), he1]
          have hsub : ∏ g ∈ Finset.univ.erase g₀, (AdaptiveBatchProtocol.outputLaw (bun.circ g).readoutProto
                (AdaptiveBatchProtocol.iidSupply ρ) (e.symm (x₀, rest) g) : ℝ) =
              ∏ g : {g : Fin G // g ≠ g₀}, (AdaptiveBatchProtocol.outputLaw (bun.circ g.1).readoutProto
                (AdaptiveBatchProtocol.iidSupply ρ) (rest g) : ℝ) := by
            let eSub : {g : Fin G // g ≠ g₀} ≃ {g : Fin G // g ∈ Finset.univ.erase g₀} :=
              { toFun := fun ⟨g, hg⟩ => ⟨g, Finset.mem_erase.mpr ⟨hg, Finset.mem_univ _⟩⟩
                invFun := fun ⟨g, hg⟩ => ⟨g, (Finset.mem_erase.mp hg).1⟩
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun ⟨_, _⟩ => rfl }
            rw [← Finset.prod_coe_sort (Finset.univ.erase g₀), ← Equiv.prod_comp eSub]
            refine Finset.prod_congr rfl fun ⟨g, hg⟩ _ => by simp [eSub, e, dite_eq_right hg]
          rw [hsub]; ring
        simp_rw [hfac, ← Finset.mul_sum]
        have hsum1 : ∑ rest : (∀ g : {g : Fin G // g ≠ g₀}, Fin (bun.circ g.1).L → SlotOutcome (bun.mGrp g.1) (bun.circ g.1).k),
            ∏ g : {g : Fin G // g ≠ g₀}, (AdaptiveBatchProtocol.outputLaw (bun.circ g.1).readoutProto
              (AdaptiveBatchProtocol.iidSupply ρ) (rest g) : ℝ) = 1 := by
          rw [← Fintype.prod_sum (fun (g : {g : Fin G // g ≠ g₀})
            (x : Fin (bun.circ g.1).L → SlotOutcome (bun.mGrp g.1) (bun.circ g.1).k) =>
            (AdaptiveBatchProtocol.outputLaw (bun.circ g.1).readoutProto (AdaptiveBatchProtocol.iidSupply ρ) x : ℝ))]
          simp [ProbDistribution.normalized]
        rw [hsum1, mul_one]
      rw [← hmarg]
      unfold probExpect
      refine Finset.sum_congr rfl fun trajs _ => congrArg ((P_grps trajs : ℝ) * ·) (hsign_eq trajs)
    unfold vecNormSq; simp_rw [hh0_eq]; simpa [D_in] using hres
  -- Combine `hdrift_mBar` and `hβ0_bound` → `E[‖mBar - b‖^2] ≤ a^2 * (m + D_in) / 1000`!
  have hdrift_1000 : probExpect P_fb.stepLaw (fun h =>
      vecNormSq (fun i =>
        (∑ j ∈ Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => 0 < j.val),
          P_fb.piWeight j * m_step j (P_fb.yPastOf h j) i) - b i)) ≤
      a ^ 2 * ((m : ℝ) + D_in) / 1000 := by
    have hV_le : V_fn ρ ≤ (m : ℝ) / 4 := by
      have := hvar_const ρ; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (ρ.exp_val (R_pos i))]
    have hD_nn : 0 ≤ D_in := Finset.sum_nonneg fun _ _ => excessCharge_nonneg _ _ _ _
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hterm1 : 9 * ((1 : ℝ) / (r : ℝ)) * (V_fn ρ - 0 + 1 * (m : ℝ)) ≤
        a ^ 2 * (m : ℝ) / 2000 := by
      have h1 : V_fn ρ - 0 + 1 * (m : ℝ) ≤ (5 / 4 : ℝ) * (m : ℝ) := by linarith
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      calc 9 * ((1 : ℝ) / (r : ℝ)) * (V_fn ρ - 0 + 1 * (m : ℝ))
          ≤ 9 * ((1 : ℝ) / (r : ℝ)) * ((5 / 4 : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (45 / 4 : ℝ) * (m : ℝ) / ((2 : ℝ) ^ 18 / a ^ 2) := by rw [hR_eq]; ring
        _ = (45 / (4 * (2 : ℝ) ^ 18)) * (a ^ 2 * (m : ℝ)) := by field_simp [(sq_pos_of_pos ha_pos).ne']
        _ ≤ a ^ 2 * (m : ℝ) / 2000 := by nlinarith [show 0 ≤ a ^ 2 * (m : ℝ) by positivity]
    have hterm2 : 32 * vecNormSq (fun i => P_fb.hVal 0 (fun j => Fin.elim0 j) i - b i) ≤
        a ^ 2 * ((m : ℝ) + D_in) / 2000 := by
      have h512 : 32 * (16 * pauliEta0 ^ 2) ≤ 1 / 2000 := by unfold pauliEta0; norm_num
      nlinarith [hβ0_bound, show 0 ≤ a ^ 2 * ((m : ℝ) + D_in) by positivity]
    nlinarith [hdrift_mBar, hterm1, hterm2, show 0 ≤ a ^ 2 * D_in by positivity]
  -- Now connect `oneTransitionProto` output distribution to `P_fb.stepLaw` + `bell_comparison_charge_tail`!
  -- Show the training prefix of `oneTransitionProto` has exact outputLaw `P_fb.stepLaw`!
  have hoff_pair : ∀ {S : ℕ} (M : Fin S → ℕ) (hM : ∀ q, 0 < M q)
      (bits : Fin S → Bool) (s_val : ∀ q : Fin S, Bool × Fin (M q)),
      probEvent (AdaptiveBatchProtocol.transcriptLaw
          (protoMap (fun cells q => (bits q, cells q)) (offsetCellsProto (B := 2) S M hM))
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ = s_val) =
      (if bits = (fun q => (s_val q).1) then (1 : ℝ) else 0) *
        ∏ q : Fin S, (1 / (M q : ℝ)) := by
    intro S M hM bits s_val
    classical
    rw [protoMap_probEvent_out (E := (· = s_val))]
    by_cases hy : bits = (fun q => (s_val q).1)
    · simp only [hy, ↓reduceIte, one_mul]
      have hiff : ∀ cells : ∀ q, Fin (M q),
          (fun q => ((s_val q).1, cells q)) = s_val ↔ cells = fun q => (s_val q).2 := fun cells => by
        constructor
        · intro h; funext q; exact congrArg Prod.snd (congrFun h q)
        · rintro rfl; funext q; exact Prod.ext rfl rfl
      have hc := offsetCellsProto_outputLaw (B := 2) S M hM (AdaptiveBatchProtocol.iidSupply ρ) (fun q => (s_val q).2)
      simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent, hiff] using hc
    · simp only [hy, ↓reduceIte, zero_mul]
      have hne : ∀ cells : ∀ q, Fin (M q), (fun q => (bits q, cells q)) ≠ s_val :=
        fun cells heq => hy (funext fun q => congrArg Prod.fst (congrFun heq q))
      simp [probEvent, hne]
  let trainProt := depPathBatchProto (oneTransitionStepV a u bun)
    (oneTransitionStepProto a u hu bun p_pos z_prev) (1 * rotStep r 1 + 1)
  have htrain_law : AdaptiveBatchProtocol.outputLaw trainProt (AdaptiveBatchProtocol.iidSupply ρ) = P_fb.stepLaw := by
    refine depPathBatchProto_outputLaw (oneTransitionStepV a u bun)
      (oneTransitionStepProto a u hu bun p_pos z_prev) P_fb.stepKernel (AdaptiveBatchProtocol.iidSupply ρ)
      (fun k' pref => ?_) (1 * rotStep r 1 + 1)
    dsimp only [oneTransitionStepProto, FeedbackProtocol.stepKernel]
    by_cases hk0 : k' = 0
    · subst hk0
      rw [dite_eq_left rfl, dite_eq_left (Nat.succ_pos _), protoRepeat_outputLaw]
      refine congrArg probProdPi (funext fun _ => ?_)
      ext s_val
      classical
      dsimp only [FeedbackProtocol.oneShotDist]
      rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
      change probEvent _ (fun τ => AdaptiveBatchProtocol.transcriptOut τ = s_val) = _
      rw [protoBind_probEvent_out (E := (· = s_val))]
      simp_rw [hoff_pair, probExpect_mul_const]
      congr 1
      rw [← probEvent_eq_expect]
      have hseq := protoDepSeq_outputLaw G (fun g => (bun.circ g).readoutProto) (AdaptiveBatchProtocol.iidSupply ρ)
      let e0 : (Σ i : Fin m, Fin (bun.circ (bun.grp i)).L) ≃ Fin (oneTransitionS u bun 0) :=
        Fintype.equivFinOfCardEq (by simp [oneTransitionS, Fintype.card_sigma, Fintype.card_fin])
      have htr := probEvent_transcript_eq_output (protoDepSeq G (fun g => (bun.circ g).readoutProto))
        (AdaptiveBatchProtocol.iidSupply ρ) (fun trajs =>
          (fun q : Fin (oneTransitionS u bun 0) =>
            boolToQubit.symm (slotSignBit (trajs (bun.grp (e0.symm q).1) (e0.symm q).2) (bun.posInGrp (e0.symm q).1))) =
          fun q => (s_val q).1)
      rw [htr, hseq]
      dsimp only [P_fb, transitionFeedbackProto, probEvent]
      simp only [↓reduceDIte]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    · by_cases hk_lt : k' < 1 * rotStep r 1 + 1
      · rw [dite_eq_right hk0, dite_eq_left hk_lt, dite_eq_left hk_lt, protoRepeat_outputLaw]
        refine congrArg probProdPi (funext fun _ => ?_)
        ext s_val
        classical
        dsimp only [FeedbackProtocol.oneShotDist]
        rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
        change probEvent _ (fun τ => AdaptiveBatchProtocol.transcriptOut τ = s_val) = _
        rw [protoBind_probEvent_out (E := (· = s_val))]
        simp_rw [hoff_pair, probExpect_mul_const]
        congr 1
        rw [← probEvent_eq_expect]
        have hk4 : 0 < 4 * bun.k := by have := bun.hk; omega
        have : Nonempty (SlotOutcome m bun.k) := ⟨⟨fun _ => ⟨0, hk4⟩, fun _ => 0, fun _ => 0, fun _ => 0⟩⟩
        let F_k := pauliFeedbackField bun.P_pos u (pathPred (rotp r 1 1)
          (fun j i => if hj : j.val < k' then P_fb.stepReadout ⟨j.val, lt_trans hj hk_lt⟩ (depGet j.val hj pref) i else 0)
          ⟨k', hk_lt⟩)
        have hms := singleCopyStep_outputLaw (multiSlotPOVM F_k R_pos lam_u bun.hk L_u) ρ
        rw [multiSlotPOVM_measure] at hms
        let ek : (Σ i : Fin m, Fin (if k' = 0 then (bun.circ (bun.grp i)).L else L_u)) ≃ Fin (oneTransitionS u bun k') :=
          Fintype.equivFinOfCardEq (by simp [oneTransitionS, L_u, Fintype.card_sigma, Fintype.card_fin])
        have htr := probEvent_transcript_eq_output (singleCopyStep (multiSlotPOVM F_k R_pos lam_u bun.hk L_u))
          (AdaptiveBatchProtocol.iidSupply ρ) (fun traj =>
            (fun q : Fin (oneTransitionS u bun k') =>
              boolToQubit.symm (slotSignBit
                (traj ⟨(ek.symm q).2.val, by have hlt := (ek.symm q).2.isLt; simp only [hk0, ↓reduceIte] at hlt; exact hlt⟩)
                (ek.symm q).1)) =
            fun q => (s_val q).1)
        refine htr.trans ?_
        rw [hms]
        dsimp only [P_fb, transitionFeedbackProto, probEvent]
        simp only [hk0, ↓reduceDIte]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      · rw [dite_eq_right hk0, dite_eq_right hk_lt, dite_eq_right hk_lt, protoRepeat_outputLaw]
        refine congrArg probProdPi (funext fun _ => ?_)
        ext s_val
        classical
        dsimp only [FeedbackProtocol.oneShotDist]
        rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
        change probEvent _ (fun τ => AdaptiveBatchProtocol.transcriptOut τ = s_val) = _
        rw [hoff_pair]
        congr 1
        by_cases h1 : (fun _ : Fin (oneTransitionS u bun k') => false) = (fun q => (s_val q).1)
        · rw [ite_eq_left h1]; exact (probConst_apply_eq _ _ h1).symm
        · rw [ite_eq_right h1]; exact (probConst_apply_ne _ _ h1).symm
  -- Conclude (a) per-position charge tail `≤ 2^{-100 E}` and (b) expected misses `≤ (m + D_in) / 32`!
  have hV_E_ge := (hpb.2.2.2.2.2.2 E hE).1
  have hV_E_pos : 0 < pauliV a E := le_max_left 1 _
  have hbell_cond : ∀ (C_out : PauliSavedCircuit n m) (i : Fin m),
      C_out.P_pos = bun.P_pos →
      let μV := AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a E) C_out.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ)
      let z : (Fin (pauliV a E) → (Fin n → Qubit × Qubit)) → ℝ :=
        fun xs => (pauliV a E : ℝ)⁻¹ * ∑ t' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (xs t') / 4
      let D_new := fun xs => excessCharge pauliEta0 a (z xs) (b i * (C_out.replayState ρ).exp_val (R_pos i))
      probEvent μV (fun xs => 0 < D_new xs) + probExpect μV D_new ≤ (2 : ℝ) ^ (-(100 * (E : ℝ))) := by
    intro C_out i hCP μV z D_new
    have hμV_eq : μV = probProdPi (fun _ : Fin (pauliV a E) => (bellPOVM n).measure (ρ ⊗ᴹ C_out.replayState ρ)) := by
      dsimp only [μV]; rw [protoRepeat_outputLaw]
      refine congrArg probProdPi (funext fun _ => ?_)
      rw [C_out.bellCompareProto_outputLaw, bellPOVM_measure_swap]
    rw [hμV_eq]
    exact (bell_comparison_charge_tail ρ (C_out.replayState ρ) (bun.P_pos i)
      pauliEta0_pos pauliC1_pos pauliC1_le ha_pos hE hV_E_pos hV_E_ge).2.2
  have hC_out_exp : ∀ (h : DepPrefix (oneTransitionStepV a u bun) (1 * rotStep r 1 + 1)) (i : Fin m),
      let C_out := oneTransitionBuildCircuit a u hu ha_pos ha_le ha_pow bun p_pos z_prev h
      (C_out.replayState ρ).exp_val (R_pos i) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => 0 < j.val),
          P_fb.piWeight j * m_step j (P_fb.yPastOf h j) i := by
    intro h i C_out
    dsimp only [PauliSavedCircuit.replayState, C_out, oneTransitionBuildCircuit]
    rw [mixMState_exp_val]
    let ePos : Fin (1 * rotStep r 1) ≃ {j : Fin (1 * rotStep r 1 + 1) // 0 < j.val} :=
      { toFun := fun j => ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, Nat.succ_pos j.val⟩
        invFun := fun ⟨j, hj⟩ => ⟨j.val - 1, by omega⟩
        left_inv := fun j => Fin.ext (by simp)
        right_inv := fun ⟨j, hj⟩ => Subtype.ext (Fin.ext (by dsimp only; omega)) }
    let eSub : {j : Fin (1 * rotStep r 1 + 1) // j ∈ Finset.univ.filter fun j : Fin (1 * rotStep r 1 + 1) => 0 < j.val} ≃
        {j : Fin (1 * rotStep r 1 + 1) // 0 < j.val} :=
      { toFun := fun ⟨j, hj⟩ => ⟨j, (Finset.mem_filter.mp hj).2⟩
        invFun := fun ⟨j, hj⟩ => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Finset.sum_coe_sort (Finset.univ.filter _), ← Equiv.sum_comp (ePos.trans eSub.symm)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [eSub, ePos, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      FeedbackProtocol.piWeight, m_step, σ_step, F_step]
    rw [ite_eq_right (Nat.succ_ne_zero j.val)]
    rfl
  have hprot_unfold : prot = protoBind trainProt fun h =>
      let C_out := oneTransitionBuildCircuit a u hu ha_pos ha_le ha_pow bun p_pos z_prev h
      protoMap (fun bellOuts : Fin (pauliV a E) → (Fin n → Qubit × Qubit) =>
        let zNew : Fin m → ℝ := fun i =>
          (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (bellOuts r') / 4
        ({ outCircuit := C_out, zNew := zNew, passed := fun i => decide (p_pos i / 2 ≤ |zNew i|) } : TransitionAttemptOut n m))
        (protoRepeat (pauliV a E) C_out.bellCompareProto) := rfl
  refine ⟨?_, ?_⟩
  · -- Expected misses `≤ (9 / a^2) E[‖mBar - b‖^2] + m * 2^{-100 E} ≤ (m + D_in) / 32`!
    rw [probExpect_eq_of_proto_eq hprot_unfold (AdaptiveBatchProtocol.iidSupply ρ)
      (fun o : TransitionAttemptOut n m => ∑ i : Fin m, if o.passed i = false then (1 : ℝ) else 0)]
    rw [protoBind_probExpect_out (g := fun o : TransitionAttemptOut n m =>
      ∑ i : Fin m, if o.passed i = false then (1 : ℝ) else 0)]
    have hinner : ∀ h : DepPrefix (oneTransitionStepV a u bun) (1 * rotStep r 1 + 1),
        let C_out := oneTransitionBuildCircuit a u hu ha_pos ha_le ha_pow bun p_pos z_prev h
        probExpect (AdaptiveBatchProtocol.transcriptLaw
            (protoMap (fun bellOuts : Fin (pauliV a E) → (Fin n → Qubit × Qubit) =>
              let zNew : Fin m → ℝ := fun i =>
                (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (bellOuts r') / 4
              ({ outCircuit := C_out, zNew := zNew, passed := fun i => decide (p_pos i / 2 ≤ |zNew i|) } : TransitionAttemptOut n m))
              (protoRepeat (pauliV a E) C_out.bellCompareProto))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ₂ => ∑ i : Fin m, if (AdaptiveBatchProtocol.transcriptOut τ₂).passed i = false then (1 : ℝ) else 0) ≤
        (9 / a ^ 2) * vecNormSq (fun i =>
          (∑ j ∈ Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => 0 < j.val),
            P_fb.piWeight j * m_step j (P_fb.yPastOf h j) i) - b i) +
        (m : ℝ) * (2 : ℝ) ^ (-(100 * (E : ℝ))) := by
      intro h C_out
      rw [protoMap_probExpect_out (h := fun o : TransitionAttemptOut n m =>
        ∑ i : Fin m, if o.passed i = false then (1 : ℝ) else 0)]
      have hswap : ∀ f : (Fin (pauliV a E) → (Fin n → Qubit × Qubit)) → Fin m → ℝ,
          probExpect (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a E) C_out.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₂ => ∑ i : Fin m, f (AdaptiveBatchProtocol.transcriptOut τ₂) i) =
          ∑ i : Fin m, probExpect (AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a E) C_out.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun xs => f xs i) := fun f => by
        have h1 : probExpect (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a E) C_out.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₂ => ∑ i : Fin m, f (AdaptiveBatchProtocol.transcriptOut τ₂) i) =
            ∑ i : Fin m, probExpect (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a E) C_out.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ₂ => f (AdaptiveBatchProtocol.transcriptOut τ₂) i) := by
          unfold probExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        rw [h1]
        refine Finset.sum_congr rfl fun i _ => probExpect_transcript_eq_output _ _ (fun xs => f xs i)
      rw [hswap (f := fun xs i => if decide (p_pos i / 2 ≤ |(pauliV a E : ℝ)⁻¹ * ∑ t' : Fin (pauliV a E),
        bellPauliSign (bun.P_pos i) (xs t') / 4|) = false then (1 : ℝ) else 0)]
      have hper_i : ∀ i : Fin m,
          probExpect (AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a E) C_out.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun xs => if decide (p_pos i / 2 ≤ |(pauliV a E : ℝ)⁻¹ * ∑ t' : Fin (pauliV a E),
              bellPauliSign (bun.P_pos i) (xs t') / 4|) = false then (1 : ℝ) else 0) ≤
          (9 / a ^ 2) * ((∑ j ∈ Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => 0 < j.val),
            P_fb.piWeight j * m_step j (P_fb.yPastOf h j) i) - b i) ^ 2 +
          (2 : ℝ) ^ (-(100 * (E : ℝ))) := by
        intro i
        let μV := AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a E) C_out.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ)
        let z_i : (Fin (pauliV a E) → (Fin n → Qubit × Qubit)) → ℝ := fun xs =>
          (pauliV a E : ℝ)⁻¹ * ∑ t' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (xs t') / 4
        let D_i : (Fin (pauliV a E) → (Fin n → Qubit × Qubit)) → ℝ := fun xs =>
          excessCharge pauliEta0 a (z_i xs) (b i * (C_out.replayState ρ).exp_val (R_pos i))
        let mB_i : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => 0 < j.val),
          P_fb.piWeight j * m_step j (P_fb.yPastOf h j) i
        have hbc := hbell_cond C_out i rfl
        have hD_nn : 0 ≤ probExpect μV D_i :=
          probExpect_nonneg μV fun xs => excessCharge_nonneg _ _ _ _
        have hD_ev : probEvent μV (fun xs => 0 < D_i xs) ≤ (2 : ℝ) ^ (-(100 * (E : ℝ))) := by
          dsimp only [μV, D_i, z_i] at hD_nn ⊢; linarith
        have hpt : ∀ xs : Fin (pauliV a E) → (Fin n → Qubit × Qubit),
            (if decide (p_pos i / 2 ≤ |z_i xs|) = false then (1 : ℝ) else 0) ≤
            (9 / a ^ 2) * (mB_i - b i) ^ 2 + (if 0 < D_i xs then (1 : ℝ) else 0) := by
          intro xs
          by_cases hmiss : decide (p_pos i / 2 ≤ |z_i xs|) = false
          · simp only [hmiss, ↓reduceIte]
            by_cases hD0 : 0 < D_i xs
            · simp only [hD0, ↓reduceIte]; linarith [show 0 ≤ (9 / a ^ 2) * (mB_i - b i) ^ 2 by positivity]
            · simp only [hD0, ↓reduceIte, add_zero]
              have hD_eq : D_i xs = 0 := le_antisymm (not_lt.mp hD0) (excessCharge_nonneg _ _ _ _)
              have hlt : |z_i xs| < p_pos i / 2 := by
                have := of_decide_eq_false hmiss; linarith
              have hrr3 := (rescaled_ratio_bias pauliEta0_pos pauliEta0_le pauliC1_pos pauliC1_le
                ha_pos ha_le hu.le hu_le).2.2.1 (b i) (p_pos i) (z_i xs)
                ((C_out.replayState ρ).exp_val (R_pos i)) (hpilot i).1 (hpilot i).2 hlt hD_eq
              rw [hC_out_exp h i] at hrr3
              have hsq : (a / 3) ^ 2 ≤ (mB_i - b i) ^ 2 := by
                have h1 := pow_le_pow_left₀ (by positivity) hrr3.2.2 2
                rw [sq_abs, show (b i - mB_i) ^ 2 = (mB_i - b i) ^ 2 by ring] at h1
                exact h1
              have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 9 / a ^ 2)
              have h9 : (9 / a ^ 2) * (a / 3) ^ 2 = 1 := by
                calc (9 / a ^ 2) * (a / 3) ^ 2 = (a ^ 2 / a ^ 2) * 1 := by ring
                  _ = 1 := by rw [div_self (sq_pos_of_pos ha_pos).ne', one_mul]
              linarith
          · rw [ite_eq_right hmiss]
            have h1 : 0 ≤ (9 / a ^ 2) * (mB_i - b i) ^ 2 := by positivity
            have h2 : 0 ≤ (if 0 < D_i xs then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith
        calc probExpect μV (fun xs => if decide (p_pos i / 2 ≤ |z_i xs|) = false then (1 : ℝ) else 0)
            ≤ probExpect μV (fun xs => (9 / a ^ 2) * (mB_i - b i) ^ 2 + (if 0 < D_i xs then (1 : ℝ) else 0)) :=
              probExpect_mono μV hpt
          _ = (9 / a ^ 2) * (mB_i - b i) ^ 2 + probEvent μV (fun xs => 0 < D_i xs) := by
              rw [probExpect_add, probExpect_const, ← probEvent_eq_expect]
          _ ≤ (9 / a ^ 2) * (mB_i - b i) ^ 2 + (2 : ℝ) ^ (-(100 * (E : ℝ))) := add_le_add le_rfl hD_ev
      calc ∑ i : Fin m, probExpect (AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a E) C_out.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
              (fun xs => if decide (p_pos i / 2 ≤ |(pauliV a E : ℝ)⁻¹ * ∑ t' : Fin (pauliV a E),
                bellPauliSign (bun.P_pos i) (xs t') / 4|) = false then (1 : ℝ) else 0)
          ≤ ∑ i : Fin m, ((9 / a ^ 2) * ((∑ j ∈ Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => 0 < j.val),
              P_fb.piWeight j * m_step j (P_fb.yPastOf h j) i) - b i) ^ 2 + (2 : ℝ) ^ (-(100 * (E : ℝ)))) :=
            Finset.sum_le_sum fun i _ => hper_i i
        _ = (9 / a ^ 2) * vecNormSq (fun i =>
              (∑ j ∈ Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => 0 < j.val),
                P_fb.piWeight j * m_step j (P_fb.yPastOf h j) i) - b i) + (m : ℝ) * (2 : ℝ) ^ (-(100 * (E : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [vecNormSq]
    refine (probExpect_mono _ fun τ₁ => hinner (AdaptiveBatchProtocol.transcriptOut τ₁)).trans ?_
    calc probExpect (AdaptiveBatchProtocol.transcriptLaw trainProt (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₁ => (9 / a ^ 2) * vecNormSq (fun i =>
              (∑ j ∈ Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => 0 < j.val),
                P_fb.piWeight j * m_step j (P_fb.yPastOf (AdaptiveBatchProtocol.transcriptOut τ₁) j) i) - b i) +
              (m : ℝ) * (2 : ℝ) ^ (-(100 * (E : ℝ))))
      _ = (9 / a ^ 2) * probExpect P_fb.stepLaw (fun h => vecNormSq (fun i =>
              (∑ j ∈ Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => 0 < j.val),
                P_fb.piWeight j * m_step j (P_fb.yPastOf h j) i) - b i)) + (m : ℝ) * (2 : ℝ) ^ (-(100 * (E : ℝ))) := by
          rw [probExpect_add, probExpect_const, probExpect_smul, ← htrain_law]
          congr 1; congr 1
          exact probExpect_transcript_eq_output trainProt (AdaptiveBatchProtocol.iidSupply ρ)
            (fun h => vecNormSq fun i =>
              (∑ j ∈ Finset.univ.filter (fun j : Fin (1 * rotStep r 1 + 1) => 0 < j.val),
                P_fb.piWeight j * m_step j (P_fb.yPastOf h j) i) - b i)
      _ ≤ (9 / a ^ 2) * (a ^ 2 * ((m : ℝ) + D_in) / 1000) + (m : ℝ) * (2 : ℝ) ^ (-100 : ℝ) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hdrift_1000 (by positivity)) ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
          have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ ((m : ℝ) + D_in) / 32 := by
          have ha2_ne : a ^ 2 ≠ 0 := (sq_pos_of_pos ha_pos).ne'
          have h9 : (9 / a ^ 2) * (a ^ 2 * ((m : ℝ) + D_in) / 1000) = 9 * ((m : ℝ) + D_in) / 1000 := by
            field_simp [ha2_ne]
          have h2tiny : (2 : ℝ) ^ (-100 : ℝ) ≤ 1 / 1000 := by
            rw [show (-100 : ℝ) = ((-100 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
          have hD_nn : 0 ≤ D_in := Finset.sum_nonneg fun _ _ => excessCharge_nonneg _ _ _ _
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          rw [h9]; nlinarith
  · -- Per-position charge tail `≤ 2^{-100 E}`
    intro i
    rw [probEvent_eq_of_proto_eq hprot_unfold (AdaptiveBatchProtocol.iidSupply ρ)
          (fun o : TransitionAttemptOut n m =>
            0 < excessCharge pauliEta0 a (o.zNew i) (b i * (o.outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))),
        probExpect_eq_of_proto_eq hprot_unfold (AdaptiveBatchProtocol.iidSupply ρ)
          (fun o : TransitionAttemptOut n m =>
            excessCharge pauliEta0 a (o.zNew i) (b i * (o.outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i))))]
    rw [protoBind_probEvent_out (E := fun o : TransitionAttemptOut n m =>
          0 < excessCharge pauliEta0 a (o.zNew i) (b i * (o.outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))),
        protoBind_probExpect_out (g := fun o : TransitionAttemptOut n m =>
          excessCharge pauliEta0 a (o.zNew i) (b i * (o.outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))),
        ← probExpect_add]
    refine (probExpect_mono _ fun τ₁ => ?_).trans_eq (probExpect_const _ _)
    dsimp only
    rw [protoMap_probEvent_out (E := fun o : TransitionAttemptOut n m =>
          0 < excessCharge pauliEta0 a (o.zNew i) (b i * (o.outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))),
        protoMap_probExpect_out (h := fun o : TransitionAttemptOut n m =>
          excessCharge pauliEta0 a (o.zNew i) (b i * (o.outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i))))]
    let C_out := oneTransitionBuildCircuit a u hu ha_pos ha_le ha_pow bun p_pos z_prev (AdaptiveBatchProtocol.transcriptOut τ₁)
    rw [probEvent_transcript_eq_output (P := protoRepeat (pauliV a E) C_out.bellCompareProto)
          (E := fun xs : Fin (pauliV a E) → (Fin n → Qubit × Qubit) =>
            0 < excessCharge pauliEta0 a ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E),
              bellPauliSign (bun.P_pos i) (xs r') / 4) (b i * (C_out.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))),
        probExpect_transcript_eq_output (P := protoRepeat (pauliV a E) C_out.bellCompareProto)
          (f := fun xs : Fin (pauliV a E) → (Fin n → Qubit × Qubit) =>
            excessCharge pauliEta0 a ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E),
              bellPauliSign (bun.P_pos i) (xs r') / 4) (b i * (C_out.replayState ρ).exp_val (singleTestOp (bun.P_pos i))))]
    exact hbell_cond C_out i rfl

/-! ## Section 3: Recursive 4-Quarter Retry Tree (Lemma E.2) & Full Pauli Run (Prop. E.3) -/

section RetryTreeAndRun

/-- Canonical starting strength `t₀` (`sec_pauli_core.tex:160–161`):
    largest power of `2` at most `pauliC1 * min (a * 2^(-H)) (1 / √m₀)`. -/
def pauliStartStrength (H m₀ : ℕ) (a : ℝ) : ℝ :=
  if h : 0 < a ∧ 1 ≤ m₀ then
    let target : ℝ := pauliC1 * min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m₀ : ℝ))
    have ht_pos : 0 < target := by
      have hm_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have := pauliC1_pos; have := h.1; positivity
    have hex : ∃ e : ℕ, (2 : ℝ) ^ (-(e : ℤ)) ≤ target := by
      obtain ⟨e, he⟩ := exists_nat_gt (1 / target)
      refine ⟨e, ?_⟩
      have h2e : (e : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := e)).le
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
      rw [_root_.zpow_neg, zpow_natCast, inv_le_comm₀ hpos2 ht_pos]
      have : 1 / target < (2 : ℝ) ^ e := lt_of_lt_of_le he (by exact_mod_cast h2e)
      simpa [one_div] using this.le
    (2 : ℝ) ^ (-(Nat.find hex : ℤ))
  else 1

lemma pauliStartStrength_spec {H m₀ : ℕ} {a : ℝ} (_hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (ha : 0 < a) :
    let t₀ := pauliStartStrength H m₀ a
    0 < t₀ ∧
    t₀ ≤ pauliC1 * min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m₀ : ℝ)) ∧
    pauliC1 * min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m₀ : ℝ)) < 2 * t₀ ∧
    (∃ e : ℕ, t₀ = (2 : ℝ) ^ (-(e : ℤ))) ∧
    (m₀ : ℝ) * t₀ ^ 2 ≤ pauliC1 ^ 2 ∧
    (2 : ℝ) ^ H * t₀ ≤ pauliC1 * a := by
  intro t₀
  have hcond : 0 < a ∧ 1 ≤ m₀ := ⟨ha, hm₀⟩
  have hm_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  let target : ℝ := pauliC1 * min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m₀ : ℝ))
  have ht_pos : 0 < target := by have := pauliC1_pos; positivity
  have ht_lt_one : target < 1 := by
    have hmin_le : min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m₀ : ℝ)) ≤ 1 := by
      refine le_trans (min_le_right _ _) ?_
      have hsq : 1 ≤ Real.sqrt (m₀ : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hm_pos.le]; norm_num; exact_mod_cast hm₀
      exact div_le_one_of_le₀ hsq (by positivity)
    have hc1 : pauliC1 < 1 := by unfold pauliC1; norm_num
    nlinarith [pauliC1_pos]
  have hex : ∃ e : ℕ, (2 : ℝ) ^ (-(e : ℤ)) ≤ target := by
    obtain ⟨e, he⟩ := exists_nat_gt (1 / target)
    refine ⟨e, ?_⟩
    have h2e : (e : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast (Nat.lt_two_pow_self (n := e)).le
    rw [_root_.zpow_neg, zpow_natCast, inv_le_comm₀ (by positivity) ht_pos]
    simpa [one_div] using (lt_of_lt_of_le he h2e).le
  have ht0_eq : t₀ = (2 : ℝ) ^ (-(Nat.find hex : ℤ)) := by
    dsimp only [t₀, pauliStartStrength]; rw [dite_eq_left hcond]
  have ht0_le : t₀ ≤ target := by rw [ht0_eq]; exact Nat.find_spec hex
  have he_pos : 1 ≤ Nat.find hex := by
    by_contra h0
    have he0 : Nat.find hex = 0 := by omega
    have h1 := Nat.find_spec hex
    rw [he0] at h1; norm_num at h1; linarith
  have h2t0_gt : target < 2 * t₀ := by
    have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at hmin
    have hpow : (2 : ℝ) ^ (-((Nat.find hex - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(Nat.find hex : ℤ)) := by
      have h1 : (-((Nat.find hex - 1 : ℕ) : ℤ)) = 1 + -(Nat.find hex : ℤ) := by omega
      rw [h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rw [ht0_eq, ← hpow]; exact hmin
  have hm_t0_sq : (m₀ : ℝ) * t₀ ^ 2 ≤ pauliC1 ^ 2 := by
    have hle : t₀ ≤ pauliC1 / Real.sqrt (m₀ : ℝ) := by
      have := le_trans ht0_le (mul_le_mul_of_nonneg_left (min_le_right _ _) pauliC1_pos.le)
      rwa [mul_one_div] at this
    have hsq := pow_le_pow_left₀ (by rw [ht0_eq]; positivity) hle 2
    rw [div_pow, Real.sq_sqrt hm_pos.le, le_div_iff₀ hm_pos] at hsq
    linarith
  have h2H_t0 : (2 : ℝ) ^ H * t₀ ≤ pauliC1 * a := by
    have hle : t₀ ≤ pauliC1 * (a * (2 : ℝ) ^ (-(H : ℤ))) :=
      le_trans ht0_le (mul_le_mul_of_nonneg_left (min_le_left _ _) pauliC1_pos.le)
    calc (2 : ℝ) ^ H * t₀ ≤ (2 : ℝ) ^ H * (pauliC1 * (a * (2 : ℝ) ^ (-(H : ℤ)))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = pauliC1 * a * ((2 : ℝ) ^ H * (2 : ℝ) ^ (-(H : ℤ))) := by ring
      _ = pauliC1 * a := by
          rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity), mul_one]
  exact ⟨by rw [ht0_eq]; positivity, ht0_le, h2t0_gt, ⟨Nat.find hex, ht0_eq⟩, hm_t0_sq, h2H_t0⟩

/-- Schedule strength `t_j` for transition index `j ∈ {0, ..., H}`: `2^j * t₀` for `j < H`, `φ = c₁ a` at `j = H`. -/
def pauliScheduleStrength (H m₀ : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  if j < H then (2 : ℝ) ^ j * pauliStartStrength H m₀ a else pauliC1 * a

lemma pauliScheduleStrength_log_bound {n M₀ H m₀ : ℕ} {a : ℝ}
    (hn : 4 ≤ n) (hM₀_lt : M₀ < 4 ^ n) (hm₀_pos : 1 ≤ m₀) (hm₀_le : m₀ ≤ 2 * M₀)
    (ha_pos : 0 < a) (ha_gt : (2 : ℝ) ^ (-(n : ℝ)) < a)
    (hH_pos : 1 ≤ H) (hH_le : H ≤ 4 * max 16 n)
    {k : ℕ} (hn_lt_8k : (n : ℝ) < 8 * (k : ℝ))
    (j : ℕ) :
    Real.logb 2 (1 / pauliScheduleStrength H m₀ a j) ≤ pauliAStar * (k : ℝ) := by
  have ht0 := pauliStartStrength_spec hH_pos hm₀_pos ha_pos
  have ht_ge : pauliStartStrength H m₀ a ≤ pauliScheduleStrength H m₀ a j := by
    unfold pauliScheduleStrength; split_ifs with hj
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith [ht0.1]
    · have h2H : (1 : ℝ) ≤ (2 : ℝ) ^ H := one_le_pow₀ (by norm_num)
      nlinarith [ht0.1, ht0.2.2.2.2.2]
  have h1_le : 1 / pauliScheduleStrength H m₀ a j ≤ 1 / pauliStartStrength H m₀ a :=
    one_div_le_one_div_of_le ht0.1 ht_ge
  -- Bound `1 / t₀ < 2 / (c₁ * min(a * 2^(-H), 1/√m₀)) ≤ 2^(256 k)`
  have hinv_le : 1 / pauliStartStrength H m₀ a ≤ (2 : ℝ) ^ (pauliAStar * (k : ℝ)) := by
    have htarget := ht0.2.2.1
    have h2H_le : (H : ℝ) ≤ 16 * (n : ℝ) := by
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmax : (max 16 n : ℝ) ≤ 4 * (n : ℝ) := max_le (by linarith) (by linarith)
      have : (H : ℝ) ≤ 4 * (max 16 n : ℝ) := by exact_mod_cast hH_le
      linarith
    have hsqrt_le : Real.sqrt (m₀ : ℝ) ≤ (2 : ℝ) ^ (n + 1 : ℕ) := by
      have hm_lt : (m₀ : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) := by
        have h4n : 4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        have hnat : m₀ ≤ 2 ^ (2 * n + 1) := by rw [pow_succ', ← h4n]; omega
        exact_mod_cast hnat
      have hsq : (m₀ : ℝ) ≤ ((2 : ℝ) ^ (n + 1 : ℕ)) ^ 2 := by
        rw [← pow_mul, show (n + 1) * 2 = 2 * n + 2 by omega]
        exact hm_lt.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have hmin_ge : (2 : ℝ) ^ (-((17 * n + 1 : ℕ) : ℝ)) ≤ min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m₀ : ℝ)) := by
      apply le_min
      · have hH_nat : H ≤ 16 * n := by exact_mod_cast h2H_le
        have h1 : (2 : ℝ) ^ (-((16 * n : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(H : ℤ)) := by
          rw [← Real.rpow_intCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        calc (2 : ℝ) ^ (-((17 * n + 1 : ℕ) : ℝ))
            ≤ (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-((16 * n : ℕ) : ℝ)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
          _ ≤ a * (2 : ℝ) ^ (-(H : ℤ)) := mul_le_mul ha_gt.le h1 (by positivity) ha_pos.le
      · rw [le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm₀_pos))]
        calc (2 : ℝ) ^ (-((17 * n + 1 : ℕ) : ℝ)) * Real.sqrt (m₀ : ℝ)
            ≤ (2 : ℝ) ^ (-((17 * n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← Real.rpow_natCast] at hsqrt_le
              exact hsqrt_le
          _ = (2 : ℝ) ^ (-((17 * n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) :=
              (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
          _ ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
          _ = 1 := Real.rpow_zero 2
    have h2t0_ge : (2 : ℝ) ^ (-((17 * n + 17 : ℕ) : ℝ)) < 2 * pauliStartStrength H m₀ a := by
      have hc1_eq : pauliC1 = (2 : ℝ) ^ (-(16 : ℝ)) := by
        unfold pauliC1; rw [Real.rpow_neg (by norm_num), Real.rpow_ofNat]; norm_num
      have hprod : (2 : ℝ) ^ (-((17 * n + 17 : ℕ) : ℝ)) = pauliC1 * (2 : ℝ) ^ (-((17 * n + 1 : ℕ) : ℝ)) := by
        rw [hc1_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
      rw [hprod]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmin_ge pauliC1_pos.le) htarget
    have hinv_lt : 1 / pauliStartStrength H m₀ a < (2 : ℝ) ^ ((17 * n + 18 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ ht0.1]
      have h1 : (2 : ℝ) ^ ((17 * n + 18 : ℕ) : ℝ) = (2 : ℝ) ^ ((17 * n + 17 : ℕ) : ℝ) * 2 := by
        rw [show ((17 * n + 18 : ℕ) : ℝ) = ((17 * n + 17 : ℕ) : ℝ) + 1 by push_cast; ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      rw [h1, mul_assoc]
      have hmul := mul_lt_mul_of_pos_left h2t0_ge (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((17 * n + 17 : ℕ) : ℝ))
      rwa [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero] at hmul
    refine hinv_lt.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    unfold pauliAStar; push_cast; linarith
  have hpos_s : 0 < 1 / pauliScheduleStrength H m₀ a j := by
    refine one_div_pos.mpr ?_
    unfold pauliScheduleStrength; split_ifs
    · exact mul_pos (by positivity) ht0.1
    · exact mul_pos pauliC1_pos ha_pos
  calc Real.logb 2 (1 / pauliScheduleStrength H m₀ a j)
      ≤ Real.logb 2 ((2 : ℝ) ^ (pauliAStar * (k : ℝ))) :=
        Real.logb_le_logb_of_le (by norm_num) hpos_s (h1_le.trans hinv_le)
    _ = pauliAStar * (k : ℝ) := Real.logb_rpow (by norm_num) (by norm_num)

/-- Classical state carried between quarters of the recursive 4-quarter retry tree. -/
structure RetryTreeState (n m₀ : ℕ) where
  active : Finset (Fin m₀)
  groups : List (Σ m_g : ℕ, PauliSavedCircuit n m_g)
  assign : ∀ i : Fin m₀, i ∈ active → Σ gIdx : Fin groups.length, Fin (groups.get gIdx).1
  zPrev : Fin m₀ → ℝ

/-- Restrict a `RetryTreeState` to a subset of active positions (keeping identical saved groups!). -/
def RetryTreeState.restrict {n m₀ : ℕ} (st : RetryTreeState n m₀)
    (S : Finset (Fin m₀)) (hS : S ⊆ st.active) : RetryTreeState n m₀ where
  active := S
  groups := st.groups
  assign := fun i hi => st.assign i (hS hi)
  zPrev := st.zPrev

/-- Merge two disjoint-active `RetryTreeState`s (forwarding first-try passes + retry passes). -/
def RetryTreeState.merge {n m₀ : ℕ} (st₁ st₂ : RetryTreeState n m₀) : RetryTreeState n m₀ where
  active := st₁.active ∪ st₂.active
  groups := st₁.groups ++ st₂.groups
  assign := fun i hi =>
    if h1 : i ∈ st₁.active then
      let a₁ := st₁.assign i h1
      ⟨⟨a₁.1.val, by rw [List.length_append]; omega⟩, by
        have hget : (st₁.groups ++ st₂.groups).get ⟨a₁.1.val, by rw [List.length_append]; omega⟩ =
            st₁.groups.get a₁.1 := List.getElem_append_left a₁.1.isLt
        exact hget ▸ a₁.2⟩
    else
      have h2 : i ∈ st₂.active := (Finset.mem_union.mp hi).resolve_left h1
      let a₂ := st₂.assign i h2
      ⟨⟨st₁.groups.length + a₂.1.val, by rw [List.length_append]; omega⟩, by
        have hget : (st₁.groups ++ st₂.groups).get ⟨st₁.groups.length + a₂.1.val, by rw [List.length_append]; omega⟩ =
            st₂.groups.get a₂.1 := by
          simp [List.getElem_append_right]
        exact hget ▸ a₂.2⟩
  zPrev := fun i => if i ∈ st₁.active then st₁.zPrev i else st₂.zPrev i

lemma RetryTreeState.merge_assign_left_val {n m₀ : ℕ} (st₁ st₂ : RetryTreeState n m₀)
    (i : Fin m₀) (h1 : i ∈ st₁.active) (hi : i ∈ (st₁.merge st₂).active) :
    ((st₁.merge st₂).assign i hi).2.val = (st₁.assign i h1).2.val := by
  have hcast : ∀ {α : Type} {f : α → ℕ} {x y : α} (h : x = y) (v : Fin (f y)),
      (h ▸ v).val = v.val := fun h v => by cases h; rfl
  dsimp only [RetryTreeState.merge]
  rw [dite_eq_left h1]
  exact hcast (f := Sigma.fst)
    (List.getElem_append_left (st₁.assign i h1).1.isLt) (st₁.assign i h1).2

lemma RetryTreeState.merge_assign_right_val {n m₀ : ℕ} (st₁ st₂ : RetryTreeState n m₀)
    (i : Fin m₀) (h1 : i ∉ st₁.active) (h2 : i ∈ st₂.active) (hi : i ∈ (st₁.merge st₂).active) :
    ((st₁.merge st₂).assign i hi).2.val = (st₂.assign i h2).2.val := by
  have hcast : ∀ {α : Type} {f : α → ℕ} {x y : α} (h : x = y) (v : Fin (f y)),
      (h ▸ v).val = v.val := fun h v => by cases h; rfl
  dsimp only [RetryTreeState.merge]
  rw [dite_eq_right h1]
  exact hcast (f := Sigma.fst)
    (show (st₁.groups ++ st₂.groups).get ⟨st₁.groups.length + (st₂.assign i h2).1.val, by rw [List.length_append]; omega⟩ =
      st₂.groups.get (st₂.assign i h2).1 by simp [List.getElem_append_right])
    (st₂.assign i h2).2

/-- Outcome of a scale-`2^r` retry-tree call: forwarded passes, missed subset, and (if final) vote bits. -/
structure RetryTreeOut (n m₀ : ℕ) where
  passedState : RetryTreeState n m₀
  missed : Finset (Fin m₀)
  voteSign : Fin m₀ → Option Bool

/-- Convert a non-empty `RetryTreeState` (with well-formed group properties) into a `SavedGroupBundle`
    on `Fin st.active.card`. -/
def RetryTreeState.toBundle {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (t : ℝ) (ht : 0 < t) (k : ℕ) (hk : 1 ≤ k)
    (st : RetryTreeState n m₀)
    (hu : ∀ g : Fin st.groups.length, (st.groups.get g).2.u = t)
    (hk_eq : ∀ g : Fin st.groups.length, (st.groups.get g).2.k = k)
    (hP_ok : ∀ i (hi : i ∈ st.active),
      (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i)
    (hinj : ∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
      (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
      hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂) :
    SavedGroupBundle n st.active.card st.groups.length :=
  let eA := st.active.pauliActiveOrder
  { P_pos := fun idx => P_pos (eA.symm idx).1
    t := t
    ht := ht
    k := k
    hk := hk
    mGrp := fun g => (st.groups.get g).1
    circ := fun g => (st.groups.get g).2
    hcirc_u := hu
    hcirc_k := hk_eq
    grp := fun idx => (st.assign (eA.symm idx).1 (eA.symm idx).2).1
    posInGrp := fun idx => (st.assign (eA.symm idx).1 (eA.symm idx).2).2
    hpos_P := fun idx => hP_ok (eA.symm idx).1 (eA.symm idx).2
    hpos_inj := fun {idx₁ idx₂} hg hpos => by
      have hi := hinj _ (eA.symm idx₁).2 _ (eA.symm idx₂).2 hg hpos
      have hsub : eA.symm idx₁ = eA.symm idx₂ := Subtype.ext hi
      exact eA.symm.injective hsub }

/-- Cold-start zero-field circuit at strength `t₀` on `m₀` positions (`sec_pauli_core.tex:168–178`). -/
def coldStartCircuit {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (H : ℕ) (a : ℝ) (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (ha : 0 < a)
    (k : ℕ) (hk : 1 ≤ k) : PauliSavedCircuit n m₀ :=
  let t₀ := pauliStartStrength H m₀ a
  let L₀ := pauliSlotCount m₀ k t₀
  { P_pos := P_pos
    u := t₀
    hu := (pauliStartStrength_spec hH hm₀ ha).1
    k := k
    hk := hk
    L := L₀
    hL := (pauliSlotCount_spec hk t₀).1
    nMix := 1
    hnMix := zero_lt_one
    weights := ProbDistribution.constant (0 : Fin 1)
    fields := fun _ => 0 }

/-- Cold-start zero-field Pauli damping bound: for `C₀ = coldStartCircuit`,
    every position `i` satisfies `|(C₀.replayState ρ).exp_val (singleTestOp (P_pos i)) - b_i| ≤ 2 c₁^2 |b_i|`. -/
lemma coldStartCircuit_replay_bias {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (H : ℕ) (a : ℝ) (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (ha : 0 < a)
    (k : ℕ) (hk : 1 ≤ k) (ρ : MState (QubitVec n)) (i : Fin m₀) :
    let C₀ := coldStartCircuit P_pos H a hH hm₀ ha k hk
    let b_i := ρ.exp_val (singleTestOp (P_pos i))
    |(C₀.replayState ρ).exp_val (singleTestOp (P_pos i)) - b_i| ≤ 2 * pauliC1 ^ 2 * |b_i| := by
  intro C₀ b_i
  have ht0 := pauliStartStrength_spec hH hm₀ ha
  have hc1_le4 : pauliC1 ≤ 1 / 4 := by unfold pauliC1; norm_num
  have hcs := cold_start_pauli_zero_field P_pos
  -- Each `reducedDataState 0 R lam ω s` is dual to `Φ (s * lam)` on `pauliMat (P_pos i)`!
  let Φ : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ → Matrix (QubitVec n) (QubitVec n) ℂ :=
    fun lam X => ∑ g : Fin m₀ → Qubit, (((2 ^ m₀ : ℝ)⁻¹ : ℝ) : ℂ) •
      heis (lam • ∑ j : Fin m₀, (if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • pauliHerm (P_pos j)) 1 X
  have hred_pauli : ∀ (ω : MState (QubitVec n)) (lam s : ℝ) (Q : PauliString n),
      (reducedDataState 0 C₀.tests lam ω s).exp_val (pauliHerm Q) =
        Complex.re (ω.m * Φ (s * lam) (pauliMat Q)).trace := by
    intro ω lam s Q
    change Complex.re ((reducedDataState 0 C₀.tests lam ω s).m * pauliMat Q).trace = _
    rw [reducedDataState_eq_avg]
    have hbr : ∀ g : QubitVec m₀,
        branchH (0 : HermitianMat (QubitVec n) ℂ) C₀.tests lam g =
        lam • ∑ j : Fin m₀, (if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • pauliHerm (P_pos j) := fun g => by
      apply Subtype.ext
      change (0 + ∑ j : Fin m₀, (lam * WeakMeasurement.qubitSign (g j)) • singleTestOp (P_pos j)).mat =
        (lam • ∑ j : Fin m₀, (if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • pauliHerm (P_pos j)).mat
      rw [HermitianMat.mat_add, HermitianMat.mat_zero, zero_add, HermitianMat.mat_finset_sum,
        HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ((lam * WeakMeasurement.qubitSign (g j)) • ((1 / 2 : ℝ) • pauliHerm (P_pos j))).mat =
        (lam • ((if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • pauliHerm (P_pos j))).mat
      rw [HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_smul,
        smul_smul, smul_smul]
      congr 1
      have hqs : WeakMeasurement.qubitSign (g j) = if g j = 0 then 1 else -1 := by
        generalize g j = b; fin_cases b <;> simp [WeakMeasurement.qubitSign]
      rw [hqs]; split_ifs <;> ring
    have hsmul : ∀ (H_g : HermitianMat (QubitVec n) ℂ), unitaryEvol H_g s = unitaryEvol (s • H_g) 1 := fun H_g => by
      have huniq := unitaryEvol_unique_of_hasDerivAt (s • H_g) (g := fun r => unitaryEvol H_g (r * s))
        (by simp [unitaryEvol_zero]) (fun r => by
          let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec n)
          let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec n)
          let _ : NormedAlgebra ℝ (Matrix (QubitVec n) (QubitVec n) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
          have hlin : HasDerivAt (fun x : ℝ => x * s) s r := by simpa using (hasDerivAt_id r).mul_const s
          have hcomp := (hasDerivAt_unitaryEvol H_g (r * s)).scomp r hlin
          refine hcomp.congr_deriv ?_
          rw [HermitianMat.mat_smul, Matrix.smul_mul]
          ext a b
          simp only [Matrix.smul_apply, Matrix.mul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring) 1
      simpa [one_mul] using huniq
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum]
    simp only [Φ, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    · push_cast; simp [one_div]
    change (unitaryEvol (branchH 0 C₀.tests lam g) s * ω.m * (unitaryEvol (branchH 0 C₀.tests lam g) s)ᴴ * pauliMat Q).trace =
      (ω.m * ((unitaryEvol _ 1)ᴴ * pauliMat Q * unitaryEvol _ 1)).trace
    rw [hbr g, hsmul, smul_smul]
    rw [Matrix.mul_assoc (unitaryEvol _ 1), Matrix.mul_assoc (unitaryEvol _ 1),
      Matrix.trace_mul_comm (unitaryEvol _ 1), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc ω.m]
  -- Extract eigenvalue `α(s)` for each `s ∈ [0, 1]` and slot `t' < L₀`: `|α(s) - 1| ≤ 2 m₀ t₀^2 / L₀`!
  have heig : ∀ s : ℝ, ∃ α : ℝ, Φ (s * C₀.lam) (pauliMat (P_pos i)) = (α : ℂ) • pauliMat (P_pos i) ∧
      |α| ≤ 1 ∧ |α - 1| ≤ (1 / 2 : ℝ) * (m₀ : ℝ) * (s * C₀.lam) ^ 2 := fun s =>
    hcs.2.1 (P_pos i) (s * C₀.lam)
  let α_step : ℝ → ℝ := fun s => Classical.choose (heig s)
  have hα_spec : ∀ s, Φ (s * C₀.lam) (pauliMat (P_pos i)) = (α_step s : ℂ) • pauliMat (P_pos i) ∧
      |α_step s| ≤ 1 ∧ |α_step s - 1| ≤ (1 / 2 : ℝ) * (m₀ : ℝ) * (s * C₀.lam) ^ 2 := fun s =>
    Classical.choose_spec (heig s)
  have hred_scale : ∀ (ω : MState (QubitVec n)) (s : ℝ),
      (reducedDataState 0 C₀.tests C₀.lam ω s).exp_val (singleTestOp (P_pos i)) =
        α_step s * ω.exp_val (singleTestOp (P_pos i)) := fun ω s => by
    simp only [singleTestOp, MState.exp_val_smul]
    rw [hred_pauli ω C₀.lam s (P_pos i), (hα_spec s).1, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (1 / 2 : ℝ) * (α_step s * ω.exp_val (pauliHerm (P_pos i))) = _; ring
  have hinput_scale : ∀ t' : ℕ,
      (slotInputState 0 C₀.tests C₀.lam ρ t').exp_val (singleTestOp (P_pos i)) =
        (α_step 1) ^ t' * b_i := by
    intro t'; induction t' with
    | zero => simp [slotInputState, b_i]
    | succ t' ih => simp only [slotInputState, hred_scale, ih, pow_succ']; ring
  -- Bound each slot `t' < L₀`: `|(slotReplayState ... t').exp_val (singleTestOp (P_pos i)) - b_i| ≤ 2 c₁^2 |b_i|`
  have hslot_bias : ∀ t' : Fin C₀.L,
      |(slotReplayState 0 C₀.tests C₀.lam ρ t'.val).exp_val (singleTestOp (P_pos i)) - b_i| ≤
        2 * pauliC1 ^ 2 * |b_i| := by
    intro t'
    rw [slotReplayState, replayState_exp_val]
    have hpt_le : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |(reducedDataState 0 C₀.tests C₀.lam (slotInputState 0 C₀.tests C₀.lam ρ t'.val) s).exp_val
            (singleTestOp (P_pos i)) - b_i| ≤ 2 * pauliC1 ^ 2 * |b_i| := by
      intro s hs
      rw [hred_scale, hinput_scale t'.val, ← mul_assoc]
      -- Build a `C₀.L`-slot vector of strengths (first `t'` at `C₀.lam`, slot `t'` at `s * C₀.lam`, rest `0`)
      let lams : Fin C₀.L → ℝ := fun r' =>
        if r'.val < t'.val then C₀.lam else if r'.val = t'.val then s * C₀.lam else 0
      let αs : Fin C₀.L → ℝ := fun r' =>
        if r'.val < t'.val then α_step 1 else if r'.val = t'.val then α_step s else 1
      have hlams_bd : ∀ r' : Fin C₀.L, |lams r'| ≤ 2 * C₀.u / Real.sqrt (C₀.L : ℝ) := fun r' => by
        dsimp only [lams, PauliSavedCircuit.lam]
        have hlam_nn : 0 ≤ 2 * C₀.u / Real.sqrt (C₀.L : ℝ) := by have := C₀.hu; positivity
        split_ifs
        · rw [abs_of_nonneg hlam_nn]
        · rw [abs_mul, abs_of_nonneg hs.1, abs_of_nonneg hlam_nn]; nlinarith [hs.2]
        · rw [abs_zero]; exact hlam_nn
      have hαs_eq : ∀ r' : Fin C₀.L, Φ (lams r') (pauliMat (P_pos i)) = (αs r' : ℂ) • pauliMat (P_pos i) := fun r' => by
        dsimp only [lams, αs]; split_ifs
        · simpa [one_mul] using (hα_spec 1).1
        · exact (hα_spec s).1
        · have hU0 : unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) 1 = 1 := by
            simpa using unitaryEvol_smul_one (d := QubitVec n) 0 1
          simp only [Φ, zero_smul, heis, hU0, Matrix.conjTranspose_one, Matrix.one_mul,
            Matrix.mul_one, ← Finset.sum_smul]
          have hcard : Fintype.card (Fin m₀ → Qubit) = 2 ^ m₀ := by simp [Fintype.card_fin]
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
          have h1 : ((2 ^ m₀ : ℕ) : ℂ) * (((2 ^ m₀ : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
            push_cast; exact mul_inv_cancel₀ (by positivity)
          rw [h1, Complex.ofReal_one]
      have hprod_eq : ∏ r' : Fin C₀.L, αs r' = α_step s * (α_step 1) ^ t'.val := by
        have hsplit : (Finset.univ : Finset (Fin C₀.L)) =
            (Finset.univ.filter fun r' : Fin C₀.L => r'.val < t'.val) ∪
            ({t'} ∪ (Finset.univ.filter fun r' : Fin C₀.L => t'.val < r'.val)) := by
          ext r'; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
            true_and, true_iff]
          rcases lt_trichotomy r'.val t'.val with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr h)
        rw [hsplit, Finset.prod_union, Finset.prod_union, Finset.prod_singleton]
        · have h1 : ∏ r' ∈ Finset.univ.filter (fun r' : Fin C₀.L => r'.val < t'.val), αs r' = (α_step 1) ^ t'.val := by
            have hcongr : ∀ r' ∈ Finset.univ.filter (fun r' : Fin C₀.L => r'.val < t'.val), αs r' = α_step 1 :=
              fun r' hr' => by dsimp only [αs]; rw [ite_eq_left (Finset.mem_filter.mp hr').2]
            rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
            have hcard : (Finset.univ.filter fun r' : Fin C₀.L => r'.val < t'.val).card = t'.val := by
              let e : Fin t'.val ≃ {r' : Fin C₀.L // r' ∈ Finset.univ.filter fun r' : Fin C₀.L => r'.val < t'.val} :=
                { toFun := fun x => ⟨⟨x.val, lt_trans x.isLt t'.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩⟩
                  invFun := fun ⟨r', hr'⟩ => ⟨r'.val, (Finset.mem_filter.mp hr').2⟩
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl }
              rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
            rw [hcard]
          have h2 : αs t' = α_step s := by simp [αs]
          have h3 : ∏ r' ∈ Finset.univ.filter (fun r' : Fin C₀.L => t'.val < r'.val), αs r' = 1 :=
            Finset.prod_eq_one fun r' hr' => by
              have hlt := (Finset.mem_filter.mp hr').2
              dsimp only [αs]; rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_right (ne_of_gt hlt)]
          rw [h1, h2, h3, mul_one, mul_comm]
        · rw [Finset.disjoint_singleton_left]; simp
        · rw [Finset.disjoint_union_right]; constructor
          · rw [Finset.disjoint_singleton_right]; simp
          · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
      have hres := (hcs.2.2 C₀.L C₀.hL lams C₀.u pauliC1 C₀.hu.le pauliC1_pos hc1_le4 hlams_bd
        ht0.2.2.2.2.1 (P_pos i) αs hαs_eq b_i).1
      rwa [hprod_eq] at hres
    have hcont0 : Continuous (fun s : ℝ =>
        (reducedDataState 0 C₀.tests C₀.lam (slotInputState 0 C₀.tests C₀.lam ρ t'.val) s).exp_val (singleTestOp (P_pos i))) := by
      refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_)
      exact (continuous_reducedDataState_entry 0 C₀.tests C₀.lam _ a b).mul continuous_const
    have hsub : (∫ s in (0 : ℝ)..1, (reducedDataState 0 C₀.tests C₀.lam (slotInputState 0 C₀.tests C₀.lam ρ t'.val) s).exp_val
        (singleTestOp (P_pos i))) - b_i =
        ∫ s in (0 : ℝ)..1, ((reducedDataState 0 C₀.tests C₀.lam (slotInputState 0 C₀.tests C₀.lam ρ t'.val) s).exp_val
          (singleTestOp (P_pos i)) - b_i) := by
      rw [intervalIntegral.integral_sub (hcont0.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hsub]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 2 * pauliC1 ^ 2 * |b_i|) (fun s hs => by
        rw [Real.norm_eq_abs]; exact hpt_le s (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs)))
    simpa [Real.norm_eq_abs] using hle
  -- Average over `C₀.weights = constant 0` and uniform `t' : Fin C₀.L`
  have hrep_eq : (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)) =
      (C₀.L : ℝ)⁻¹ * ∑ t' : Fin C₀.L, (slotReplayState 0 C₀.tests C₀.lam ρ t'.val).exp_val (singleTestOp (P_pos i)) := by
    have h1 : C₀.replayState ρ = multiSlotReplay 0 C₀.tests C₀.lam C₀.L C₀.hL ρ := by
      apply MState.ext_m; ext x y
      change (∑ j : Fin 1, ((ProbDistribution.constant (0 : Fin 1) j : ℝ) : ℂ) •
        (multiSlotReplay (C₀.fields j) C₀.tests C₀.lam C₀.L C₀.hL ρ).m) x y = _
      simp [C₀, coldStartCircuit, ProbDistribution.constant]
    rw [h1, multiSlotReplay_exp_val]
  rw [hrep_eq]
  have hL_pos : (0 : ℝ) < (C₀.L : ℝ) := Nat.cast_pos.mpr C₀.hL
  have hrew : (C₀.L : ℝ)⁻¹ * ∑ t' : Fin C₀.L, (slotReplayState 0 C₀.tests C₀.lam ρ t'.val).exp_val (singleTestOp (P_pos i)) - b_i =
      (C₀.L : ℝ)⁻¹ * ∑ t' : Fin C₀.L, ((slotReplayState 0 C₀.tests C₀.lam ρ t'.val).exp_val (singleTestOp (P_pos i)) - b_i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
  calc (C₀.L : ℝ)⁻¹ * |∑ t' : Fin C₀.L, _|
      ≤ (C₀.L : ℝ)⁻¹ * ∑ t' : Fin C₀.L, |_| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hL_pos.le)
    _ ≤ (C₀.L : ℝ)⁻¹ * ∑ _t' : Fin C₀.L, (2 * pauliC1 ^ 2 * |b_i|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t' _ => hslot_bias t') (inv_nonneg.mpr hL_pos.le)
    _ = 2 * pauliC1 ^ 2 * |b_i| := by
        simp [← mul_assoc, inv_mul_cancel₀ hL_pos.ne']

/-- Named single-quarter retry combinator for `retryTreeSubProto` (keeps recursive AST compact!). -/
def retryTreeQuarter {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : RetryTreeState n m₀) :
    AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2 :=
  if curSt.active.Nonempty then
    protoBind (sub qIdx qFin qE curSt) fun out₁ =>
      let missSt : RetryTreeState n m₀ :=
        if hsub : out₁.missed ⊆ curSt.active then curSt.restrict out₁.missed hsub
        else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩
      protoMap (fun out₂ : RetryTreeOut n m₀ =>
        { passedState := out₁.passedState.merge out₂.passedState
          missed := out₂.missed
          voteSign := fun i => match out₁.voteSign i with
            | some v => some v
            | none => out₂.voteSign i })
        (sub qIdx qFin qE missSt)
  else
    .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩,
            missed := ∅, voteSign := fun _ => none }

/-- **Recursive 4-quarter retry-tree `AdaptiveBatchProtocol` (`sec_pauli_core.tex:180–222`):**
    At scale `k = 2^r` (crossing `4^r` transitions starting at `idx`):
    - `r = 0`: executes `oneTransitionProto` (if `st.active.Nonempty`), plus `V(ν)` fresh readings
      if `isFinal = true` to produce each passed position's sign vote `decide (0 ≤ z_i * ∑ Y_s)`.
    - `r + 1`: crosses 4 equal quarters of size `4^r`, retrying each quarter once on its misses
      from that quarter's entry assignments, forwarding all passes (`≤ 2^(r+1)` saved groups!). -/
def retryTreeSubProto {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ) :
    (r : ℕ) → (idx : ℕ) → (isFinal : Bool) → (E_end : ℕ) →
      RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2
  | 0, idx, isFinal, E_end, st =>
      if hne : st.active.Nonempty then
        let H := (2 ^ R) ^ 2
        have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
        let t_cur := pauliScheduleStrength H m₀ a idx
        let t_next := pauliScheduleStrength H m₀ a (idx + 1)
        have ht_cur_pos : 0 < t_cur := by
          dsimp only [t_cur, pauliScheduleStrength]; split_ifs
          · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
          · exact mul_pos pauliC1_pos ha_pos
        have ht_next_pos : 0 < t_next := by
          dsimp only [t_next, pauliScheduleStrength]; split_ifs
          · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
          · exact mul_pos pauliC1_pos ha_pos
        if hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = t_cur) ∧
            (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
            (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
              (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
              hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂) then
          let bun := st.toBundle P_pos t_cur ht_cur_pos k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
          let eA := st.active.pauliActiveOrder
          let p_sub : Fin st.active.card → ℝ := fun q => p_pos (eA.symm q).1
          let z_sub : Fin st.active.card → ℝ := fun q => st.zPrev (eA.symm q).1
          protoBind (oneTransitionProto a t_next ht_next_pos E_end ha_pos ha_le ha_pow bun p_sub z_sub) fun out =>
            let passedSet : Finset (Fin m₀) :=
              st.active.filter fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false
            let missedSet : Finset (Fin m₀) := st.active \ passedSet
            let newState : RetryTreeState n m₀ :=
              { active := passedSet
                groups := [⟨st.active.card, out.outCircuit⟩]
                assign := fun i hi =>
                  have hiA : i ∈ st.active := (Finset.mem_filter.mp hi).1
                  ⟨⟨0, by simp⟩, eA ⟨i, hiA⟩⟩
                zPrev := fun i => if hi : i ∈ st.active then out.zNew (eA ⟨i, hi⟩) else st.zPrev i }
            if isFinal then
              let V_ν := pauliV a (2 ^ R)
              protoMap (fun reads : Fin V_ν → (Fin out.outCircuit.L → SlotOutcome st.active.card out.outCircuit.k) =>
                let votes : Fin m₀ → Option Bool := fun i =>
                  if hi : i ∈ passedSet then
                    have hiA : i ∈ st.active := (Finset.mem_filter.mp hi).1
                    let q := eA ⟨i, hiA⟩
                    let rawSum : ℝ := ∑ s' : Fin V_ν, hashedYOut out.outCircuit.L (reads s') q
                    some (decide (0 ≤ out.zNew q * rawSum))
                  else none
                { passedState := newState, missed := missedSet, voteSign := votes })
                (protoRepeat V_ν out.outCircuit.readoutProto)
            else
              .halt { passedState := newState, missed := missedSet, voteSign := fun _ => none }
        else
          .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), st.zPrev⟩,
                  missed := st.active, voteSign := fun _ => none }
      else
        .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), st.zPrev⟩,
                missed := ∅, voteSign := fun _ => none }
  | r + 1, idx, isFinal, E_end, st =>
      let qLen := 4 ^ r
      let kScale := 2 ^ (r + 1)
      let sub := retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r
      protoBind (retryTreeQuarter sub idx false kScale st) fun o0 =>
      protoBind (retryTreeQuarter sub (idx + qLen) false kScale o0.passedState) fun o1 =>
      protoBind (retryTreeQuarter sub (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        { passedState := o3.passedState
          missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
          voteSign := o3.voteSign })
        (retryTreeQuarter sub (idx + 3 * qLen) isFinal E_end o2.passedState)

lemma retryTreeQuarter_pos {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : RetryTreeState n m₀) (hne : curSt.active.Nonempty) :
    retryTreeQuarter sub qIdx qFin qE curSt =
      protoBind (sub qIdx qFin qE curSt) (fun out₁ =>
        protoMap (fun out₂ : RetryTreeOut n m₀ =>
          { passedState := out₁.passedState.merge out₂.passedState
            missed := out₂.missed
            voteSign := fun i => match out₁.voteSign i with
              | some v => some v
              | none => out₂.voteSign i })
          (sub qIdx qFin qE
            (if hsub : out₁.missed ⊆ curSt.active then curSt.restrict out₁.missed hsub
             else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩))) := by
  unfold retryTreeQuarter; exact ite_eq_left hne

lemma retryTreeQuarter_neg {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : RetryTreeState n m₀) (hne : ¬ curSt.active.Nonempty) :
    retryTreeQuarter sub qIdx qFin qE curSt =
      .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩,
              missed := ∅, voteSign := fun _ => none } := by
  unfold retryTreeQuarter; exact ite_eq_right hne

lemma retryTreeSubProto_zero_pos {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀)
    (hne : st.active.Nonempty)
    (hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
      (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
      (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
        (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
        hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂))
    (ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx)
    (ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) :
    retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos 0 idx isFinal E_end st =
      protoBind (oneTransitionProto a (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) ht_next_pos E_end
          ha_pos ha_le ha_pow
          (st.toBundle P_pos (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ht_cur_pos k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2)
          (fun q => p_pos (st.active.pauliActiveOrder.symm q).1) (fun q => st.zPrev (st.active.pauliActiveOrder.symm q).1))
        (fun out =>
          let passedSet : Finset (Fin m₀) :=
            st.active.filter fun i => if hi : i ∈ st.active then out.passed (st.active.pauliActiveOrder ⟨i, hi⟩) = true else false
          let missedSet : Finset (Fin m₀) := st.active \ passedSet
          let newState : RetryTreeState n m₀ :=
            { active := passedSet
              groups := [⟨st.active.card, out.outCircuit⟩]
              assign := fun i hi => ⟨⟨0, by simp⟩, st.active.pauliActiveOrder ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
              zPrev := fun i => if hi : i ∈ st.active then out.zNew (st.active.pauliActiveOrder ⟨i, hi⟩) else st.zPrev i }
          if isFinal then
            protoMap (fun reads : Fin (pauliV a (2 ^ R)) → (Fin out.outCircuit.L → SlotOutcome st.active.card out.outCircuit.k) =>
              ({ passedState := newState
                 missed := missedSet
                 voteSign := fun i =>
                   if hi : i ∈ passedSet then
                     let q := st.active.pauliActiveOrder ⟨i, (Finset.mem_filter.mp hi).1⟩
                     some (decide (0 ≤ out.zNew q * ∑ s' : Fin (pauliV a (2 ^ R)), hashedYOut out.outCircuit.L (reads s') q))
                   else none } : RetryTreeOut n m₀))
              (protoRepeat (pauliV a (2 ^ R)) out.outCircuit.readoutProto)
          else
            .halt { passedState := newState, missed := missedSet, voteSign := fun _ => none }) := by
  dsimp only [retryTreeSubProto]; rw [dite_eq_left hne, dite_eq_left hwf]

lemma retryTreeSubProto_zero_pos_true {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    (idx : ℕ) (E_end : ℕ) (st : RetryTreeState n m₀)
    (hne : st.active.Nonempty)
    (hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
      (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
      (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
        (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
        hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂))
    (ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx)
    (ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) :
    retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos 0 idx true E_end st =
      protoBind (oneTransitionProto a (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) ht_next_pos E_end
          ha_pos ha_le ha_pow
          (st.toBundle P_pos (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ht_cur_pos k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2)
          (fun q => p_pos (st.active.pauliActiveOrder.symm q).1) (fun q => st.zPrev (st.active.pauliActiveOrder.symm q).1))
        (fun out =>
          let passedSet : Finset (Fin m₀) :=
            st.active.filter fun i => if hi : i ∈ st.active then out.passed (st.active.pauliActiveOrder ⟨i, hi⟩) = true else false
          let missedSet : Finset (Fin m₀) := st.active \ passedSet
          let newState : RetryTreeState n m₀ :=
            { active := passedSet
              groups := [⟨st.active.card, out.outCircuit⟩]
              assign := fun i hi => ⟨⟨0, by simp⟩, st.active.pauliActiveOrder ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
              zPrev := fun i => if hi : i ∈ st.active then out.zNew (st.active.pauliActiveOrder ⟨i, hi⟩) else st.zPrev i }
          protoMap (fun reads : Fin (pauliV a (2 ^ R)) → (Fin out.outCircuit.L → SlotOutcome st.active.card out.outCircuit.k) =>
            ({ passedState := newState
               missed := missedSet
               voteSign := fun i =>
                 if hi : i ∈ passedSet then
                   let q := st.active.pauliActiveOrder ⟨i, (Finset.mem_filter.mp hi).1⟩
                   some (decide (0 ≤ out.zNew q * ∑ s' : Fin (pauliV a (2 ^ R)), hashedYOut out.outCircuit.L (reads s') q))
                 else none } : RetryTreeOut n m₀))
            (protoRepeat (pauliV a (2 ^ R)) out.outCircuit.readoutProto)) := by
  dsimp only [retryTreeSubProto]; rw [dite_eq_left hne, dite_eq_left hwf]; simp only [↓reduceIte]

lemma retryTreeSubProto_zero_pos_false {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    (idx : ℕ) (E_end : ℕ) (st : RetryTreeState n m₀)
    (hne : st.active.Nonempty)
    (hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
      (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
      (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
        (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
        hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂))
    (ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx)
    (ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) :
    retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos 0 idx false E_end st =
      protoBind (oneTransitionProto a (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) ht_next_pos E_end
          ha_pos ha_le ha_pow
          (st.toBundle P_pos (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ht_cur_pos k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2)
          (fun q => p_pos (st.active.pauliActiveOrder.symm q).1) (fun q => st.zPrev (st.active.pauliActiveOrder.symm q).1))
        (fun out =>
          let passedSet : Finset (Fin m₀) :=
            st.active.filter fun i => if hi : i ∈ st.active then out.passed (st.active.pauliActiveOrder ⟨i, hi⟩) = true else false
          let missedSet : Finset (Fin m₀) := st.active \ passedSet
          let newState : RetryTreeState n m₀ :=
            { active := passedSet
              groups := [⟨st.active.card, out.outCircuit⟩]
              assign := fun i hi => ⟨⟨0, by simp⟩, st.active.pauliActiveOrder ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
              zPrev := fun i => if hi : i ∈ st.active then out.zNew (st.active.pauliActiveOrder ⟨i, hi⟩) else st.zPrev i }
          .halt { passedState := newState, missed := missedSet, voteSign := fun _ => none }) := by
  dsimp only [retryTreeSubProto]; rw [dite_eq_left hne, dite_eq_left hwf]; simp only [Bool.false_eq_true, ↓reduceIte]

lemma retryTreeSubProto_zero_neg_wf {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀)
    (hne : st.active.Nonempty)
    (hwf : ¬ ((∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
      (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
      (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
        (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
        hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂))) :
    retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos 0 idx isFinal E_end st =
      .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), st.zPrev⟩,
              missed := st.active, voteSign := fun _ => none } := by
  dsimp only [retryTreeSubProto]; rw [dite_eq_left hne, dite_eq_right hwf]

lemma retryTreeSubProto_zero_neg_ne {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀)
    (hne : ¬ st.active.Nonempty) :
    retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos 0 idx isFinal E_end st =
      .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), st.zPrev⟩,
              missed := ∅, voteSign := fun _ => none } := by
  dsimp only [retryTreeSubProto]; exact dite_eq_right hne

lemma retryTreeSubProto_succ {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀) :
    retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos (r + 1) idx isFinal E_end st =
      protoBind (retryTreeQuarter (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r) idx false (2 ^ (r + 1)) st) (fun o0 =>
      protoBind (retryTreeQuarter (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r) (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) (fun o1 =>
      protoBind (retryTreeQuarter (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r) (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) (fun o2 =>
      protoMap (fun o3 =>
        { passedState := o3.passedState
          missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
          voteSign := o3.voteSign })
        (retryTreeQuarter (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r) (idx + 3 * 4 ^ r) isFinal E_end o2.passedState)))) :=
  rfl

lemma retryTreeQuarter_groups_le {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (G_sub : ℕ)
    (hsub : ∀ qIdx qFin qE st τ, (AdaptiveBatchProtocol.transcriptOut (P := sub qIdx qFin qE st) τ).passedState.groups.length ≤ G_sub)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : RetryTreeState n m₀)
    (τ : AdaptiveBatchProtocol.Transcript (retryTreeQuarter sub qIdx qFin qE curSt)) :
    (AdaptiveBatchProtocol.transcriptOut τ).passedState.groups.length ≤ 2 * G_sub := by
  by_cases hne : curSt.active.Nonempty
  · refine forall_transcriptOut_of_proto_eq (retryTreeQuarter_pos sub qIdx qFin qE curSt hne)
      (fun o => o.passedState.groups.length ≤ 2 * G_sub) (fun τ' => ?_) τ
    obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
    obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
    rw [heq, heq2]
    simp only [RetryTreeState.merge, List.length_append]
    exact (Nat.add_le_add (hsub qIdx qFin qE curSt τ₁) (hsub qIdx qFin qE _ τ₂')).trans_eq (by ring)
  · refine forall_transcriptOut_of_proto_eq (retryTreeQuarter_neg sub qIdx qFin qE curSt hne)
      (fun o => o.passedState.groups.length ≤ 2 * G_sub) (fun _ => ?_) τ
    simp [AdaptiveBatchProtocol.transcriptOut]

lemma retryTreeFourQuarters_groups_le {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (G_cap : ℕ) (hQ : ∀ qIdx qFin qE st τ, (AdaptiveBatchProtocol.transcriptOut (P := Q qIdx qFin qE st) τ).passedState.groups.length ≤ G_cap)
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀)
    (τ : AdaptiveBatchProtocol.Transcript (
      protoBind (Q idx false (2 ^ (r + 1)) st) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        ({ passedState := o3.passedState
           missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
           voteSign := o3.voteSign } : RetryTreeOut n m₀))
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))) :
    (AdaptiveBatchProtocol.transcriptOut τ).passedState.groups.length ≤ G_cap := by
  obtain ⟨_, r0, h0⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨_, r1, h1⟩ := protoBind_transcriptOut_exists _ _ r0
  obtain ⟨_, r2, h2⟩ := protoBind_transcriptOut_exists _ _ r1
  obtain ⟨τ₃, h3⟩ := protoMap_transcriptOut_exists _ _ r2
  rw [h0, h1, h2, h3]
  exact hQ (idx + 3 * 4 ^ r) isFinal E_end _ τ₃

lemma retryTreeFourQuarters_active_subset {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (hQ : ∀ qIdx qFin qE st τ, (AdaptiveBatchProtocol.transcriptOut (P := Q qIdx qFin qE st) τ).passedState.active ⊆ st.active)
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀)
    (τ : AdaptiveBatchProtocol.Transcript (
      protoBind (Q idx false (2 ^ (r + 1)) st) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        ({ passedState := o3.passedState
           missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
           voteSign := o3.voteSign } : RetryTreeOut n m₀))
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))) :
    (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ st.active := by
  obtain ⟨τ₀, r0, h0⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨τ₁, r1, h1⟩ := protoBind_transcriptOut_exists _ _ r0
  obtain ⟨τ₂, r2, h2⟩ := protoBind_transcriptOut_exists _ _ r1
  obtain ⟨τ₃, h3⟩ := protoMap_transcriptOut_exists _ _ r2
  rw [h0, h1, h2, h3]
  exact (hQ _ _ _ _ τ₃).trans ((hQ _ _ _ _ τ₂).trans ((hQ _ _ _ _ τ₁).trans (hQ _ _ _ _ τ₀)))

lemma retryTreeFourQuarters_copies_le {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (C₀ C₁ C₃ G_mid G_in : ℕ)
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀)
    (hG : st.groups.length ≤ G_in)
    (hQ_grp : ∀ qIdx qFin qE curSt τ, (AdaptiveBatchProtocol.transcriptOut (P := Q qIdx qFin qE curSt) τ).passedState.groups.length ≤ G_mid)
    (hQ₀ : ∀ curSt, curSt.groups.length ≤ G_in → ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := Q idx false (2 ^ (r + 1)) curSt) τ ≤ C₀)
    (hQ₁ : ∀ qIdx curSt, curSt.groups.length ≤ G_mid → ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := Q qIdx false (2 ^ (r + 1)) curSt) τ ≤ C₁)
    (hQ₃ : ∀ curSt, curSt.groups.length ≤ G_mid → ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := Q (idx + 3 * 4 ^ r) isFinal E_end curSt) τ ≤ C₃)
    (τ : AdaptiveBatchProtocol.Transcript (
      protoBind (Q idx false (2 ^ (r + 1)) st) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        ({ passedState := o3.passedState
           missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
           voteSign := o3.voteSign } : RetryTreeOut n m₀))
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ C₀ + 2 * C₁ + C₃ := by
  have hchain : ∀ {α β : Type} {B C₁' C₂' : ℕ}
      (P : AdaptiveBatchProtocol (QubitVec n) α B) (f : α → AdaptiveBatchProtocol (QubitVec n) β B),
      (∀ τ₁, AdaptiveBatchProtocol.transcriptCopies (P := P) τ₁ ≤ C₁') →
      (∀ τ₁, ∀ τ₂ : AdaptiveBatchProtocol.Transcript (f (AdaptiveBatchProtocol.transcriptOut τ₁)),
        AdaptiveBatchProtocol.transcriptCopies τ₂ ≤ C₂') →
      ∀ τ', AdaptiveBatchProtocol.transcriptCopies (P := protoBind P f) τ' ≤ C₁' + C₂' := fun P f h₁ h₂ τ' => by
    rw [protoBind_transcriptCopies]
    exact Nat.add_le_add (h₁ _) (h₂ _ _)
  refine (hchain (C₁' := C₀) (C₂' := C₁ + (C₁ + C₃)) _ _ (hQ₀ st hG) (fun τ₀ r0 => ?_) τ).trans_eq (by omega)
  have hg0 := hQ_grp idx false (2 ^ (r + 1)) st τ₀
  refine hchain (C₁' := C₁) (C₂' := C₁ + C₃) _ _ (hQ₁ (idx + 4 ^ r) _ hg0) (fun τ₁ r1 => ?_) r0
  have hg1 := hQ_grp (idx + 4 ^ r) false (2 ^ (r + 1)) _ τ₁
  refine hchain (C₁' := C₁) (C₂' := C₃) _ _ (hQ₁ (idx + 2 * 4 ^ r) _ hg1) (fun τ₂ r2 => ?_) r1
  have hg2 := hQ_grp (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) _ τ₂
  rw [protoMap_transcriptCopies]
  exact hQ₃ _ hg2 _

set_option maxHeartbeats 800000 in
lemma retryTreeSubProto_groups_le {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ) :
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀)
      (τ : AdaptiveBatchProtocol.Transcript (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end st)),
      (AdaptiveBatchProtocol.transcriptOut τ).passedState.groups.length ≤ 2 ^ r := by
  intro r; induction r with
  | zero =>
      intro idx isFinal E_end st τ
      have hH1 : 1 ≤ (2 ^ R) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
      have ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      have ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1) := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      by_cases hne : st.active.Nonempty
      · by_cases hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
            (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
            (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
              (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
              hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂)
        · cases isFinal
          · refine forall_transcriptOut_of_proto_eq
              (retryTreeSubProto_zero_pos_false P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf ht_cur_pos ht_next_pos)
              (fun o => o.passedState.groups.length ≤ 2 ^ 0) (fun τ' => ?_) τ
            obtain ⟨_, _, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
            rw [heq]; simp [AdaptiveBatchProtocol.transcriptOut]
          · refine forall_transcriptOut_of_proto_eq
              (retryTreeSubProto_zero_pos_true P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf ht_cur_pos ht_next_pos)
              (fun o => o.passedState.groups.length ≤ 2 ^ 0) (fun τ' => ?_) τ
            obtain ⟨_, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
            rw [heq, protoMap_transcriptOut]; simp
        · refine forall_transcriptOut_of_proto_eq
            (retryTreeSubProto_zero_neg_wf P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx isFinal E_end st hne hwf)
            (fun o => o.passedState.groups.length ≤ 2 ^ 0) (fun _ => ?_) τ
          simp [AdaptiveBatchProtocol.transcriptOut]
      · refine forall_transcriptOut_of_proto_eq
          (retryTreeSubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx isFinal E_end st hne)
          (fun o => o.passedState.groups.length ≤ 2 ^ 0) (fun _ => ?_) τ
        simp [AdaptiveBatchProtocol.transcriptOut]
  | succ r ih =>
      intro idx isFinal E_end st τ
      refine forall_transcriptOut_of_proto_eq
        (retryTreeSubProto_succ P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end st)
        (fun o => o.passedState.groups.length ≤ 2 ^ (r + 1)) (fun τ' => ?_) τ
      have hQ : ∀ qIdx qFin qE cs τq,
          (AdaptiveBatchProtocol.transcriptOut (P := retryTreeQuarter (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r) qIdx qFin qE cs) τq).passedState.groups.length ≤ 2 ^ (r + 1) :=
        fun qIdx qFin qE cs τq => by
          have h := retryTreeQuarter_groups_le (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r) (2 ^ r) ih qIdx qFin qE cs τq
          rwa [pow_succ']
      exact retryTreeFourQuarters_groups_le (retryTreeQuarter (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r))
        (2 ^ (r + 1)) hQ r idx isFinal E_end st τ'

lemma retryTreeQuarter_active_subset {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (hsub : ∀ qIdx qFin qE st τ, (AdaptiveBatchProtocol.transcriptOut (P := sub qIdx qFin qE st) τ).passedState.active ⊆ st.active)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : RetryTreeState n m₀)
    (τ : AdaptiveBatchProtocol.Transcript (retryTreeQuarter sub qIdx qFin qE curSt)) :
    (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ curSt.active := by
  by_cases hne : curSt.active.Nonempty
  · refine forall_transcriptOut_of_proto_eq (retryTreeQuarter_pos sub qIdx qFin qE curSt hne)
      (fun o => o.passedState.active ⊆ curSt.active) (fun τ' => ?_) τ
    obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
    obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
    rw [heq, heq2]
    simp only [RetryTreeState.merge]
    refine Finset.union_subset (hsub qIdx qFin qE curSt τ₁) ?_
    have h2 := hsub qIdx qFin qE _ τ₂'
    refine h2.trans ?_
    split_ifs with hs
    · exact hs
    · exact Finset.empty_subset _
  · refine forall_transcriptOut_of_proto_eq (retryTreeQuarter_neg sub qIdx qFin qE curSt hne)
      (fun o => o.passedState.active ⊆ curSt.active) (fun _ => ?_) τ
    exact Finset.empty_subset _

set_option maxHeartbeats 800000 in
lemma retryTreeSubProto_active_subset {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ) :
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀)
      (τ : AdaptiveBatchProtocol.Transcript (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end st)),
      (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ st.active := by
  intro r; induction r with
  | zero =>
      intro idx isFinal E_end st τ
      have hH1 : 1 ≤ (2 ^ R) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
      have ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      have ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1) := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      by_cases hne : st.active.Nonempty
      · by_cases hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
            (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
            (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
              (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
              hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂)
        · cases isFinal
          · refine forall_transcriptOut_of_proto_eq
              (retryTreeSubProto_zero_pos_false P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf ht_cur_pos ht_next_pos)
              (fun o => o.passedState.active ⊆ st.active) (fun τ' => ?_) τ
            obtain ⟨_, _, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
            rw [heq]; exact Finset.filter_subset _ _
          · refine forall_transcriptOut_of_proto_eq
              (retryTreeSubProto_zero_pos_true P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf ht_cur_pos ht_next_pos)
              (fun o => o.passedState.active ⊆ st.active) (fun τ' => ?_) τ
            obtain ⟨_, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
            rw [heq, protoMap_transcriptOut]; exact Finset.filter_subset _ _
        · refine forall_transcriptOut_of_proto_eq
            (retryTreeSubProto_zero_neg_wf P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx isFinal E_end st hne hwf)
            (fun o => o.passedState.active ⊆ st.active) (fun _ => ?_) τ
          exact Finset.empty_subset _
      · refine forall_transcriptOut_of_proto_eq
          (retryTreeSubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx isFinal E_end st hne)
          (fun o => o.passedState.active ⊆ st.active) (fun _ => ?_) τ
        exact Finset.empty_subset _
  | succ r ih =>
      intro idx isFinal E_end st τ
      refine forall_transcriptOut_of_proto_eq
        (retryTreeSubProto_succ P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end st)
        (fun o => o.passedState.active ⊆ st.active) (fun τ' => ?_) τ
      exact retryTreeFourQuarters_active_subset
        (retryTreeQuarter (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r))
        (retryTreeQuarter_active_subset _ ih) r idx isFinal E_end st τ'

/-- Abstract quarter-with-retry synchronization lemma (opaque `sub`, zero `whnf` blowup). -/
lemma retryTreeQuarter_sync {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (i₁ i₂ : Fin m₀)
    (hsub : ∀ (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (cs : RetryTreeState n m₀),
      (i₁ ∈ cs.active ↔ i₂ ∈ cs.active) →
      ∀ τ : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE cs),
        let o := AdaptiveBatchProtocol.transcriptOut τ
        (i₁ ∈ o.passedState.active ↔ i₂ ∈ o.passedState.active) ∧
        (i₁ ∈ o.missed ↔ i₂ ∈ o.missed) ∧
        (qFin = true → ((o.voteSign i₁).isSome ↔ i₁ ∈ o.passedState.active)) ∧
        (o.passedState.active ∪ o.missed = cs.active))
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (cs : RetryTreeState n m₀)
    (hcs : i₁ ∈ cs.active ↔ i₂ ∈ cs.active)
    (τq : AdaptiveBatchProtocol.Transcript (retryTreeQuarter sub qIdx qFin qE cs)) :
    let o := AdaptiveBatchProtocol.transcriptOut τq
    (i₁ ∈ o.passedState.active ↔ i₂ ∈ o.passedState.active) ∧
    (i₁ ∈ o.missed ↔ i₂ ∈ o.missed) ∧
    (qFin = true → ((o.voteSign i₁).isSome ↔ i₁ ∈ o.passedState.active)) ∧
    (o.passedState.active ∪ o.missed = cs.active) := by
  by_cases hne_c : cs.active.Nonempty
  · refine forall_transcriptOut_of_proto_eq (retryTreeQuarter_pos sub qIdx qFin qE cs hne_c) (fun o =>
      (i₁ ∈ o.passedState.active ↔ i₂ ∈ o.passedState.active) ∧
      (i₁ ∈ o.missed ↔ i₂ ∈ o.missed) ∧
      (qFin = true → ((o.voteSign i₁).isSome ↔ i₁ ∈ o.passedState.active)) ∧
      (o.passedState.active ∪ o.missed = cs.active)) (fun τq' => ?_) τq
    obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τq'
    obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
    rw [heq, heq2]
    obtain ⟨hp1, hm1, hv1, hu1⟩ := hsub qIdx qFin qE cs hcs τ₁
    have hsubm : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ cs.active := by
      rw [← hu1]; exact Finset.subset_union_right
    simp only [RetryTreeState.merge]
    have h2_sync : ∀ (st₂ : RetryTreeState n m₀)
        (hst₂ : st₂ = cs.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed hsubm)
        (τ₂'' : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE st₂)),
        let o2 := AdaptiveBatchProtocol.transcriptOut τ₂''
        (i₁ ∈ o2.passedState.active ↔ i₂ ∈ o2.passedState.active) ∧
        (i₁ ∈ o2.missed ↔ i₂ ∈ o2.missed) ∧
        (qFin = true → ((o2.voteSign i₁).isSome ↔ i₁ ∈ o2.passedState.active)) ∧
        (o2.passedState.active ∪ o2.missed = (AdaptiveBatchProtocol.transcriptOut τ₁).missed) := by
      intro st₂ hst₂ τ₂''; subst hst₂
      exact hsub qIdx qFin qE (cs.restrict _ hsubm) hm1 τ₂''
    obtain ⟨hp2, hm2, hv2, hu2⟩ := h2_sync _ (dite_eq_left hsubm) τ₂'
    refine ⟨by simp [Finset.mem_union, hp1, hp2], hm2, fun hf => ?_, ?_⟩
    · simp only [Finset.mem_union]
      cases hv : (AdaptiveBatchProtocol.transcriptOut τ₁).voteSign i₁ with
      | some v =>
          have h1 : i₁ ∈ (AdaptiveBatchProtocol.transcriptOut τ₁).passedState.active := (hv1 hf).mp (by simp [hv])
          simp [h1]
      | none =>
          have hnot1 : i₁ ∉ (AdaptiveBatchProtocol.transcriptOut τ₁).passedState.active := fun hc => by
            have := (hv1 hf).mpr hc; simp [hv] at this
          simp [hnot1, hv2 hf]
    · rw [Finset.union_assoc, hu2, hu1]
  · refine forall_transcriptOut_of_proto_eq (retryTreeQuarter_neg sub qIdx qFin qE cs hne_c) (fun o =>
      (i₁ ∈ o.passedState.active ↔ i₂ ∈ o.passedState.active) ∧
      (i₁ ∈ o.missed ↔ i₂ ∈ o.missed) ∧
      (qFin = true → ((o.voteSign i₁).isSome ↔ i₁ ∈ o.passedState.active)) ∧
      (o.passedState.active ∪ o.missed = cs.active)) (fun _ => ?_) τq
    have hemp : cs.active = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne_c
    simp only [AdaptiveBatchProtocol.transcriptOut, hemp, Finset.notMem_empty, Finset.empty_union]
    simp

/-- Abstract quarter-with-retry inductive bounds (opaque `sub`, eliminating all `whnf` blowup in `lem_retry_tree`). -/
lemma retryTreeQuarter_bounds {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (ρ : MState (QubitVec n))
    (wf : ℕ → RetryTreeState n m₀ → Prop)
    (charge : RetryTreeState n m₀ → ℝ)
    (wrongPred : RetryTreeOut n m₀ → Fin m₀ → Prop) [∀ o, DecidablePred (wrongPred o)]
    (H r ν : ℕ) (τ_thr wLeaf : ℝ)
    (hτ_nn : 0 ≤ τ_thr) (hwLeaf_nn : 0 ≤ wLeaf)
    (hcharge_empty : ∀ st, st.active = ∅ → charge st = 0)
    (hwf_empty : ∀ idx zPrev, wf idx ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), zPrev⟩)
    (hwrong_none : ∀ (o : RetryTreeOut n m₀) (i : Fin m₀), o.voteSign i = none → ¬ wrongPred o i)
    (hwrong_or : ∀ (o₁ o₂ : RetryTreeOut n m₀) (i : Fin m₀),
      wrongPred (RetryTreeOut.mk (o₁.passedState.merge o₂.passedState) o₂.missed
        (fun j => match o₁.voteSign j with | some v => some v | none => o₂.voteSign j)) i →
      wrongPred o₁ i ∨ (¬ wrongPred o₁ i ∧ wrongPred o₂ i))
    (hwf_restrict : ∀ qIdx (st : RetryTreeState n m₀) (S : Finset (Fin m₀)) (hsub : S ⊆ st.active),
      wf qIdx st → wf qIdx (st.restrict S hsub) ∧ charge (st.restrict S hsub) ≤ charge st)
    (hwf_merge : ∀ idx' (st₁ st₂ : RetryTreeState n m₀),
      wf idx' st₁ → wf idx' st₂ → wf idx' (st₁.merge st₂) ∧ charge (st₁.merge st₂) ≤ charge st₁ + charge st₂)
    (hsub_act : ∀ qIdx qFin qE st τ,
      (AdaptiveBatchProtocol.transcriptOut (P := sub qIdx qFin qE st) τ).passedState.active ⊆ st.active)
    (ih : ∀ (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : RetryTreeState n m₀),
      qIdx + 4 ^ r ≤ H → (qFin = true ↔ qIdx + 4 ^ r = H) → 1 ≤ qE → wf qIdx curSt →
      let sP := sub qIdx qFin qE curSt
      probExpect (AdaptiveBatchProtocol.transcriptLaw sP (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
        retryMissCoeff (2 ^ r) * (curSt.active.card : ℝ) +
          ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0) ∧
      probExpect (AdaptiveBatchProtocol.transcriptLaw sP (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
        ((2 ^ r : ℕ) : ℝ) * (curSt.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (qE : ℝ))) ∧
      (∀ τ : AdaptiveBatchProtocol.Transcript sP,
        wf (qIdx + 4 ^ r) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
        (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ curSt.active) ∧
      (qFin = true → qE = ν → ∀ i : Fin m₀,
        probEvent (AdaptiveBatchProtocol.transcriptLaw sP (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ) i) ≤
          ((2 ^ r : ℕ) : ℝ) * wLeaf))
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : RetryTreeState n m₀)
    (hq_le : qIdx + 4 ^ r ≤ H) (hq_fin : qFin = true ↔ qIdx + 4 ^ r = H)
    (hqE : 1 ≤ qE) (hqwf : wf qIdx curSt) :
    let qP := retryTreeQuarter sub qIdx qFin qE curSt
    let kScale : ℕ := 2 ^ (r + 1)
    probExpect (AdaptiveBatchProtocol.transcriptLaw qP (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
      (retryMissCoeff (2 ^ r)) ^ 2 * (curSt.active.card : ℝ) +
        (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0) ∧
    probExpect (AdaptiveBatchProtocol.transcriptLaw qP (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
      (kScale : ℝ) * (curSt.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (qE : ℝ))) ∧
    (∀ τ : AdaptiveBatchProtocol.Transcript qP,
      wf (qIdx + 4 ^ r) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
      (AdaptiveBatchProtocol.transcriptOut τ).passedState.active.card ≤ curSt.active.card ∧
      (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ curSt.active) ∧
    (qFin = true → qE = ν → ∀ i : Fin m₀,
      probEvent (AdaptiveBatchProtocol.transcriptLaw qP (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ) i) ≤
        (kScale : ℝ) * wLeaf) := by
  intro qP kScale
  by_cases hne_q : curSt.active.Nonempty
  · have hih1 := ih qIdx qFin qE curSt hq_le hq_fin hqE hqwf
    have hqP_eq := retryTreeQuarter_pos sub qIdx qFin qE curSt hne_q
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [probExpect_eq_of_proto_eq hqP_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ)),
        protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ))]
      have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE curSt),
          let o₁ := AdaptiveBatchProtocol.transcriptOut τ₁
          let missSt : RetryTreeState n m₀ :=
            if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
            else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩
          probExpect (AdaptiveBatchProtocol.transcriptLaw
              (protoMap (fun o₂ : RetryTreeOut n m₀ =>
                RetryTreeOut.mk (o₁.passedState.merge o₂.passedState) o₂.missed
                  (fun j => match o₁.voteSign j with | some v => some v | none => o₂.voteSign j))
                (sub qIdx qFin qE missSt))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₂ => ((AdaptiveBatchProtocol.transcriptOut τ₂).missed.card : ℝ)) ≤
          retryMissCoeff (2 ^ r) * (o₁.missed.card : ℝ) +
            ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0) := fun τ₁ => by
        have hsub := (hih1.2.2.1 τ₁).2
        dsimp only
        rw [protoMap_probExpect_out (h := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ)),
          probExpect_eq_of_proto_eq (congrArg (sub qIdx qFin qE) (dite_eq_left hsub)) (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ))]
        have hwm := hwf_restrict qIdx curSt _ hsub hqwf
        have hih2 := (ih qIdx qFin qE (curSt.restrict _ hsub) hq_le hq_fin hqE hwm.1).1
        have hcard_eq : ((curSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed hsub).active.card : ℝ) =
            ((AdaptiveBatchProtocol.transcriptOut τ₁).missed.card : ℝ) := rfl
        rw [hcard_eq] at hih2
        have h2r_nn : (0 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by positivity
        exact hih2.trans (by nlinarith [hwm.2, h2r_nn])
      refine (probExpect_mono _ hinner).trans ?_
      rw [probExpect_add, probExpect_const, probExpect_smul]
      have hqf_nn : 0 ≤ retryMissCoeff (2 ^ r) := by unfold retryMissCoeff; positivity
      have hmul := mul_le_mul_of_nonneg_left hih1.1 hqf_nn
      linarith [show retryMissCoeff (2 ^ r) * (retryMissCoeff (2 ^ r) * (curSt.active.card : ℝ) +
        ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0)) +
        ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0) =
        (retryMissCoeff (2 ^ r)) ^ 2 * (curSt.active.card : ℝ) +
        (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0) by ring]
    · rw [probExpect_eq_of_proto_eq hqP_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => charge o.passedState),
        protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => charge o.passedState)]
      have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE curSt),
          let o₁ := AdaptiveBatchProtocol.transcriptOut τ₁
          let missSt : RetryTreeState n m₀ :=
            if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
            else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩
          probExpect (AdaptiveBatchProtocol.transcriptLaw
              (protoMap (fun o₂ : RetryTreeOut n m₀ =>
                RetryTreeOut.mk (o₁.passedState.merge o₂.passedState) o₂.missed
                  (fun j => match o₁.voteSign j with | some v => some v | none => o₂.voteSign j))
                (sub qIdx qFin qE missSt))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₂ => charge (AdaptiveBatchProtocol.transcriptOut τ₂).passedState) ≤
          charge o₁.passedState +
            ((2 ^ r : ℕ) : ℝ) * (curSt.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (qE : ℝ))) := fun τ₁ => by
        have hsub := (hih1.2.2.1 τ₁).2
        dsimp only
        rw [protoMap_probExpect_out (h := fun o : RetryTreeOut n m₀ => charge o.passedState),
          probExpect_eq_of_proto_eq (congrArg (sub qIdx qFin qE) (dite_eq_left hsub)) (AdaptiveBatchProtocol.iidSupply ρ)
            (fun o => charge ((AdaptiveBatchProtocol.transcriptOut τ₁).passedState.merge o.passedState))]
        have hwm := hwf_restrict qIdx curSt _ hsub hqwf
        have hih2 := ih qIdx qFin qE (curSt.restrict _ hsub) hq_le hq_fin hqE hwm.1
        have hpt : ∀ τ₂ : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE (curSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed hsub)),
            charge ((AdaptiveBatchProtocol.transcriptOut τ₁).passedState.merge
              (AdaptiveBatchProtocol.transcriptOut τ₂).passedState) ≤
            charge (AdaptiveBatchProtocol.transcriptOut τ₁).passedState +
            charge (AdaptiveBatchProtocol.transcriptOut τ₂).passedState := fun τ₂ =>
          (hwf_merge (qIdx + 4 ^ r) _ _ (hih1.2.2.1 τ₁).1 (hih2.2.2.1 τ₂).1).2
        refine (probExpect_mono _ hpt).trans ?_
        rw [probExpect_add, probExpect_const]
        have hcard_le : ((curSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed hsub).active.card : ℝ) ≤ (curSt.active.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        nlinarith [hih2.2.1, hcard_le, show (0 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) * (2 : ℝ) ^ (-(100 * (qE : ℝ))) by positivity]
      refine (probExpect_mono _ hinner).trans ?_
      rw [probExpect_add, probExpect_const]
      have hk_eq : (kScale : ℝ) = ((2 ^ r : ℕ) : ℝ) + ((2 ^ r : ℕ) : ℝ) := by
        dsimp only [kScale]; push_cast; rw [pow_succ']; ring
      rw [hk_eq]; nlinarith [hih1.2.1]
    · refine forall_transcriptOut_of_proto_eq hqP_eq
        (fun o => wf (qIdx + 4 ^ r) o.passedState ∧ o.passedState.active.card ≤ curSt.active.card ∧ o.missed ⊆ curSt.active)
        fun τ => ?_
      obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ
      obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
      rw [heq, heq2]
      have hsub := (hih1.2.2.1 τ₁).2
      have hwm := hwf_restrict qIdx curSt _ hsub hqwf
      have hih2 := ih qIdx qFin qE (curSt.restrict _ hsub) hq_le hq_fin hqE hwm.1
      have h2_prop : ∀ (st₂ : RetryTreeState n m₀)
          (hst₂ : st₂ = curSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed hsub)
          (τ₂'' : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE st₂)),
          wf (qIdx + 4 ^ r) (AdaptiveBatchProtocol.transcriptOut τ₂'').passedState ∧
          (AdaptiveBatchProtocol.transcriptOut τ₂'').missed ⊆ (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∧
          (AdaptiveBatchProtocol.transcriptOut τ₂'').passedState.active ⊆ (AdaptiveBatchProtocol.transcriptOut τ₁).missed := by
        intro st₂ hst₂ τ₂''; subst hst₂
        exact ⟨(hih2.2.2.1 τ₂'').1, (hih2.2.2.1 τ₂'').2, hsub_act qIdx qFin qE _ τ₂''⟩
      obtain ⟨hw2, hm2, hp2⟩ := h2_prop _ (dite_eq_left hsub) τ₂'
      have hmrg := hwf_merge (qIdx + 4 ^ r) _ _ (hih1.2.2.1 τ₁).1 hw2
      have h1s := hsub_act qIdx qFin qE curSt τ₁
      exact ⟨hmrg.1, Finset.card_le_card (Finset.union_subset h1s (hp2.trans hsub)), hm2.trans hsub⟩
    · intro hqFin hqEν i
      rw [probEvent_eq_of_proto_eq hqP_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => wrongPred o i),
        protoBind_probEvent_out (E := fun o : RetryTreeOut n m₀ => wrongPred o i)]
      have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE curSt),
          let o₁ := AdaptiveBatchProtocol.transcriptOut τ₁
          let missSt : RetryTreeState n m₀ :=
            if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
            else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩
          probEvent (AdaptiveBatchProtocol.transcriptLaw
              (protoMap (fun o₂ : RetryTreeOut n m₀ =>
                RetryTreeOut.mk (o₁.passedState.merge o₂.passedState) o₂.missed
                  (fun j => match o₁.voteSign j with | some v => some v | none => o₂.voteSign j))
                (sub qIdx qFin qE missSt))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₂ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ₂) i) ≤
          (if wrongPred o₁ i then (1 : ℝ) else 0) +
          ((2 ^ r : ℕ) : ℝ) * wLeaf := fun τ₁ => by
        have hsub := (hih1.2.2.1 τ₁).2
        dsimp only
        rw [protoMap_probEvent_out (E := fun o : RetryTreeOut n m₀ => wrongPred o i),
          probEvent_eq_of_proto_eq (congrArg (sub qIdx qFin qE) (dite_eq_left hsub)) (AdaptiveBatchProtocol.iidSupply ρ)
            (fun o => wrongPred (RetryTreeOut.mk ((AdaptiveBatchProtocol.transcriptOut τ₁).passedState.merge o.passedState) o.missed
              (fun j => match (AdaptiveBatchProtocol.transcriptOut τ₁).voteSign j with | some v => some v | none => o.voteSign j)) i)]
        by_cases h1 : wrongPred (AdaptiveBatchProtocol.transcriptOut τ₁) i
        · rw [ite_eq_left h1]
          exact le_add_of_le_of_nonneg (probEvent_le_one _ _)
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ r)) hwLeaf_nn)
        · rw [ite_eq_right h1, zero_add]
          have hwm := hwf_restrict qIdx curSt _ hsub hqwf
          have hih2 := (ih qIdx qFin qE (curSt.restrict _ hsub) hq_le hq_fin hqE hwm.1).2.2.2 hqFin hqEν i
          refine (probEvent_mono _ fun τ₂ hwr => ?_).trans hih2
          rcases hwrong_or (AdaptiveBatchProtocol.transcriptOut τ₁) (AdaptiveBatchProtocol.transcriptOut τ₂) i hwr with hw1 | ⟨_, hw2⟩
          · exact False.elim (h1 hw1)
          · exact hw2
      refine (probExpect_mono _ hinner).trans ?_
      rw [probExpect_add, probExpect_const, ← probEvent_eq_expect]
      have hk_eq : (kScale : ℝ) = ((2 ^ r : ℕ) : ℝ) + ((2 ^ r : ℕ) : ℝ) := by
        dsimp only [kScale]; push_cast; rw [pow_succ']; ring
      rw [hk_eq]; nlinarith [hih1.2.2.2 hqFin hqEν i]
  · have hemp : curSt.active = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne_q
    have hqP_eq := retryTreeQuarter_neg sub qIdx qFin qE curSt hne_q
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [probExpect_eq_of_proto_eq hqP_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ)),
        halt_probExpect (f := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ))]
      simp only [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add, hcharge_empty curSt hemp]
      have hif_nn : 0 ≤ (if qFin then τ_thr else 0) := by split_ifs <;> linarith
      have hqf_nn : 0 ≤ retryMissCoeff (2 ^ r) := by unfold retryMissCoeff; positivity
      exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hif_nn
    · rw [probExpect_eq_of_proto_eq hqP_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => charge o.passedState),
        halt_probExpect (f := fun o : RetryTreeOut n m₀ => charge o.passedState)]
      simp only [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul]
      rw [hcharge_empty _ rfl]
    · refine forall_transcriptOut_of_proto_eq hqP_eq
        (fun o => wf (qIdx + 4 ^ r) o.passedState ∧ o.passedState.active.card ≤ curSt.active.card ∧ o.missed ⊆ curSt.active)
        (fun _ => ⟨hwf_empty (qIdx + 4 ^ r) curSt.zPrev, by simp [AdaptiveBatchProtocol.transcriptOut], Finset.empty_subset _⟩)
    · intro _ _ i
      rw [probEvent_eq_of_proto_eq hqP_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => wrongPred o i),
        probEvent_eq_expect, halt_probExpect (f := fun o : RetryTreeOut n m₀ => if wrongPred o i then (1 : ℝ) else 0)]
      have hnot := hwrong_none (RetryTreeOut.mk ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩ ∅ (fun _ => none)) i rfl
      simp only [hnot, ↓reduceIte]
      exact mul_nonneg (Nat.cast_nonneg (α := ℝ) kScale) hwLeaf_nn

set_option maxHeartbeats 800000 in
/-- Abstract 4-quarter chaining inductive step (opaque `Q`, O(1) unification). -/
lemma retryTreeFourQuarters_bounds {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (ρ : MState (QubitVec n))
    (wf : ℕ → RetryTreeState n m₀ → Prop)
    (charge : RetryTreeState n m₀ → ℝ)
    (wrongPred : RetryTreeOut n m₀ → Fin m₀ → Prop) [∀ o, DecidablePred (wrongPred o)]
    (H r ν : ℕ) (τ_thr wLeaf : ℝ)
    (hτ_nn : 0 ≤ τ_thr) (_hwLeaf_nn : 0 ≤ wLeaf)
    (hcharge_nn : ∀ st, 0 ≤ charge st)
    (hwrong_vote : ∀ o₁ o₂ i, o₁.voteSign = o₂.voteSign → (wrongPred o₁ i ↔ wrongPred o₂ i))
    (hQ_act : ∀ qIdx qFin qE st τ,
      (AdaptiveBatchProtocol.transcriptOut (P := Q qIdx qFin qE st) τ).passedState.active ⊆ st.active)
    (hquarter : ∀ (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : RetryTreeState n m₀),
      qIdx + 4 ^ r ≤ H → (qFin = true ↔ qIdx + 4 ^ r = H) → 1 ≤ qE → wf qIdx curSt →
      probExpect (AdaptiveBatchProtocol.transcriptLaw (Q qIdx qFin qE curSt) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
        (retryMissCoeff (2 ^ r)) ^ 2 * (curSt.active.card : ℝ) +
          (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) * (charge curSt + if qFin then τ_thr else 0) ∧
      probExpect (AdaptiveBatchProtocol.transcriptLaw (Q qIdx qFin qE curSt) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
        ((2 ^ (r + 1) : ℕ) : ℝ) * (curSt.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (qE : ℝ))) ∧
      (∀ τ : AdaptiveBatchProtocol.Transcript (Q qIdx qFin qE curSt),
        wf (qIdx + 4 ^ r) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
        (AdaptiveBatchProtocol.transcriptOut τ).passedState.active.card ≤ curSt.active.card ∧
        (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ curSt.active) ∧
      (qFin = true → qE = ν → ∀ i : Fin m₀,
        probEvent (AdaptiveBatchProtocol.transcriptLaw (Q qIdx qFin qE curSt) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ) i) ≤
          ((2 ^ (r + 1) : ℕ) : ℝ) * wLeaf))
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀)
    (hidx_le : idx + 4 ^ (r + 1) ≤ H) (hfin_iff : isFinal = true ↔ idx + 4 ^ (r + 1) = H)
    (hE : 1 ≤ E_end) (hwf : wf idx st) :
    let P4 :=
      protoBind (Q idx false (2 ^ (r + 1)) st) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        { passedState := o3.passedState
          missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
          voteSign := o3.voteSign })
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState)
    probExpect (AdaptiveBatchProtocol.transcriptLaw P4 (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
      retryMissCoeff (2 ^ (r + 1)) * (st.active.card : ℝ) +
        ((2 ^ (r + 1) : ℕ) : ℝ) * (charge st + if isFinal then τ_thr else 0) ∧
    probExpect (AdaptiveBatchProtocol.transcriptLaw P4 (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
      ((2 ^ (r + 1) : ℕ) : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (E_end : ℝ))) ∧
    (∀ τ : AdaptiveBatchProtocol.Transcript P4,
      wf (idx + 4 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
      (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ st.active) ∧
    (isFinal = true → E_end = ν → ∀ i : Fin m₀,
      probEvent (AdaptiveBatchProtocol.transcriptLaw P4 (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ) i) ≤
        ((2 ^ (r + 1) : ℕ) : ℝ) * wLeaf) := by
  intro P4
  set qLen := 4 ^ r
  set kScale : ℕ := 2 ^ (r + 1)
  dsimp only [P4]
  change probExpect (AdaptiveBatchProtocol.transcriptLaw
        (protoBind (Q idx false kScale st) fun o0 =>
          protoBind (Q (idx + qLen) false kScale o0.passedState) fun o1 =>
          protoBind (Q (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
          protoMap (fun o3 =>
            RetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
            (Q (idx + 3 * qLen) isFinal E_end o2.passedState)) (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
      retryMissCoeff kScale * (st.active.card : ℝ) +
        (kScale : ℝ) * (charge st + if isFinal then τ_thr else 0) ∧
    probExpect (AdaptiveBatchProtocol.transcriptLaw
        (protoBind (Q idx false kScale st) fun o0 =>
          protoBind (Q (idx + qLen) false kScale o0.passedState) fun o1 =>
          protoBind (Q (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
          protoMap (fun o3 =>
            RetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
            (Q (idx + 3 * qLen) isFinal E_end o2.passedState)) (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
      (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (E_end : ℝ))) ∧
    (∀ τ : AdaptiveBatchProtocol.Transcript
        (protoBind (Q idx false kScale st) fun o0 =>
          protoBind (Q (idx + qLen) false kScale o0.passedState) fun o1 =>
          protoBind (Q (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
          protoMap (fun o3 =>
            RetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
            (Q (idx + 3 * qLen) isFinal E_end o2.passedState)),
      wf (idx + 4 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
      (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ st.active) ∧
    (isFinal = true → E_end = ν → ∀ i : Fin m₀,
      probEvent (AdaptiveBatchProtocol.transcriptLaw
          (protoBind (Q idx false kScale st) fun o0 =>
            protoBind (Q (idx + qLen) false kScale o0.passedState) fun o1 =>
            protoBind (Q (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
            protoMap (fun o3 =>
              RetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
              (Q (idx + 3 * qLen) isFinal E_end o2.passedState)) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ) i) ≤
        (kScale : ℝ) * wLeaf)
  have hkS_pos : 1 ≤ kScale := Nat.one_le_pow _ 2 (by norm_num)
  have hhalf_pos : 1 ≤ 2 ^ r := Nat.one_le_pow _ 2 (by norm_num)
  have h4r : 4 ^ (r + 1) = 4 * qLen := by dsimp only [qLen]; rw [pow_succ']
  have hq_pos : 1 ≤ qLen := Nat.one_le_pow r 4 (by norm_num)
  have hidx_4 : idx + 4 * qLen ≤ H := h4r ▸ hidx_le
  have hq0_le : idx + qLen ≤ H := by omega
  have hq1_le : idx + qLen + qLen ≤ H := by omega
  have hq2_le : idx + 2 * qLen + qLen ≤ H := by omega
  have hq3_le : idx + 3 * qLen + qLen ≤ H := by omega
  have hq0_nf : (false = true ↔ idx + qLen = H) := by simp; omega
  have hq1_nf : (false = true ↔ idx + qLen + qLen = H) := by simp; omega
  have hq2_nf : (false = true ↔ idx + 2 * qLen + qLen = H) := by simp; omega
  have hq3_f : (isFinal = true ↔ idx + 3 * qLen + qLen = H) := by rw [hfin_iff]; omega
  have hq0 := hquarter idx false kScale st hq0_le hq0_nf hkS_pos hwf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ))]
    have hstep1 : ∀ τ₀ : AdaptiveBatchProtocol.Transcript (Q idx false kScale st),
        probExpect (AdaptiveBatchProtocol.transcriptLaw
            (protoBind (Q (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState) fun o1 =>
             protoBind (Q (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
             protoMap (fun o3 =>
               ({ passedState := o3.passedState
                  missed := (AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
                  voteSign := o3.voteSign } : RetryTreeOut n m₀))
               (Q (idx + 3 * qLen) isFinal E_end o2.passedState))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τrest => ((AdaptiveBatchProtocol.transcriptOut τrest).missed.card : ℝ)) ≤
        ((AdaptiveBatchProtocol.transcriptOut τ₀).missed.card : ℝ) +
        3 * (retryMissCoeff (2 ^ r)) ^ 2 * (st.active.card : ℝ) +
        (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) *
          (charge (AdaptiveBatchProtocol.transcriptOut τ₀).passedState +
            2 * (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (kScale : ℝ))) +
            if isFinal then τ_thr else 0) := by
      intro τ₀
      have hw0 := hq0.2.2.1 τ₀
      have hq1 := hquarter (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState
        hq1_le hq1_nf hkS_pos hw0.1
      rw [protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ))]
      have hstep2 : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (Q (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState),
          probExpect (AdaptiveBatchProtocol.transcriptLaw
              (protoBind (Q (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState) fun o2 =>
               protoMap (fun o3 =>
                 ({ passedState := o3.passedState
                    missed := (AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪ o2.missed ∪ o3.missed
                    voteSign := o3.voteSign } : RetryTreeOut n m₀))
                 (Q (idx + 3 * qLen) isFinal E_end o2.passedState))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τrest => ((AdaptiveBatchProtocol.transcriptOut τrest).missed.card : ℝ)) ≤
          ((AdaptiveBatchProtocol.transcriptOut τ₀).missed.card : ℝ) +
          ((AdaptiveBatchProtocol.transcriptOut τ₁).missed.card : ℝ) +
          2 * (retryMissCoeff (2 ^ r)) ^ 2 * (st.active.card : ℝ) +
          (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) *
            (charge (AdaptiveBatchProtocol.transcriptOut τ₁).passedState +
              (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (kScale : ℝ))) +
              if isFinal then τ_thr else 0) := by
        intro τ₁
        have hw1 := hq1.2.2.1 τ₁
        have hq2 := hquarter (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState
          hq2_le hq2_nf hkS_pos (by rw [show idx + 2 * qLen = idx + qLen + qLen by omega]; exact hw1.1)
        rw [protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ))]
        have hstep3 : ∀ τ₂ : AdaptiveBatchProtocol.Transcript (Q (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState),
            probExpect (AdaptiveBatchProtocol.transcriptLaw
                (protoMap (fun o3 =>
                  ({ passedState := o3.passedState
                     missed := (AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₂).missed ∪ o3.missed
                     voteSign := o3.voteSign } : RetryTreeOut n m₀))
                  (Q (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState))
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ₃ => ((AdaptiveBatchProtocol.transcriptOut τ₃).missed.card : ℝ)) ≤
            ((AdaptiveBatchProtocol.transcriptOut τ₀).missed.card : ℝ) +
            ((AdaptiveBatchProtocol.transcriptOut τ₁).missed.card : ℝ) +
            ((AdaptiveBatchProtocol.transcriptOut τ₂).missed.card : ℝ) +
            (retryMissCoeff (2 ^ r)) ^ 2 * (st.active.card : ℝ) +
            (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) *
              (charge (AdaptiveBatchProtocol.transcriptOut τ₂).passedState + if isFinal then τ_thr else 0) := by
          intro τ₂
          have hw2 := hq2.2.2.1 τ₂
          have hq3 := hquarter (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState
            hq3_le hq3_f hE (by rw [show idx + 3 * qLen = idx + 2 * qLen + qLen by omega]; exact hw2.1)
          rw [protoMap_probExpect_out (h := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ))]
          have hpt : ∀ τ₃ : AdaptiveBatchProtocol.Transcript (Q (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState),
              ((((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪
              (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪
              (AdaptiveBatchProtocol.transcriptOut τ₂).missed ∪
              (AdaptiveBatchProtocol.transcriptOut τ₃).missed).card : ℕ) : ℝ) ≤
              ((AdaptiveBatchProtocol.transcriptOut τ₀).missed.card : ℝ) +
              ((AdaptiveBatchProtocol.transcriptOut τ₁).missed.card : ℝ) +
              ((AdaptiveBatchProtocol.transcriptOut τ₂).missed.card : ℝ) +
              ((AdaptiveBatchProtocol.transcriptOut τ₃).missed.card : ℝ) := fun τ₃ => by
            have h1 := Finset.card_union_le ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪
              (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₂).missed)
              (AdaptiveBatchProtocol.transcriptOut τ₃).missed
            have h2 := Finset.card_union_le ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪
              (AdaptiveBatchProtocol.transcriptOut τ₁).missed) (AdaptiveBatchProtocol.transcriptOut τ₂).missed
            have h3 := Finset.card_union_le (AdaptiveBatchProtocol.transcriptOut τ₀).missed
              (AdaptiveBatchProtocol.transcriptOut τ₁).missed
            have htot : (((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪
                (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪
                (AdaptiveBatchProtocol.transcriptOut τ₂).missed ∪
                (AdaptiveBatchProtocol.transcriptOut τ₃).missed).card) ≤
                (AdaptiveBatchProtocol.transcriptOut τ₀).missed.card +
                (AdaptiveBatchProtocol.transcriptOut τ₁).missed.card +
                (AdaptiveBatchProtocol.transcriptOut τ₂).missed.card +
                (AdaptiveBatchProtocol.transcriptOut τ₃).missed.card := by omega
            exact_mod_cast htot
          refine (probExpect_mono _ hpt).trans ?_
          rw [probExpect_add, probExpect_add, probExpect_add, probExpect_const, probExpect_const, probExpect_const]
          have hc_le : ((AdaptiveBatchProtocol.transcriptOut τ₂).passedState.active.card : ℝ) ≤ (st.active.card : ℝ) := by
            exact_mod_cast hw2.2.1.trans (hw1.2.1.trans hw0.2.1)
          nlinarith [hq3.1, hc_le, sq_nonneg (retryMissCoeff (2 ^ r))]
        refine (probExpect_mono _ hstep3).trans ?_
        simp only [mul_add, probExpect_add, probExpect_const, probExpect_smul]
        have hc1_le : ((AdaptiveBatchProtocol.transcriptOut τ₁).passedState.active.card : ℝ) ≤ (st.active.card : ℝ) := by
          exact_mod_cast hw1.2.1.trans hw0.2.1
        have hfac_nn : 0 ≤ (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) := by
          unfold retryMissCoeff; positivity
        have hq2_m : probExpect (AdaptiveBatchProtocol.transcriptLaw (Q (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
            (retryMissCoeff (2 ^ r)) ^ 2 * ((AdaptiveBatchProtocol.transcriptOut τ₁).passedState.active.card : ℝ) +
              (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) * charge (AdaptiveBatchProtocol.transcriptOut τ₁).passedState := by
          simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using hq2.1
        have hq2_c : probExpect (AdaptiveBatchProtocol.transcriptLaw (Q (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
            (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (kScale : ℝ))) :=
          hq2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1_le (Nat.cast_nonneg _)) (by positivity))
        nlinarith [hq2_m, hq2_c, hc1_le, hfac_nn, sq_nonneg (retryMissCoeff (2 ^ r))]
      refine (probExpect_mono _ hstep2).trans ?_
      simp only [mul_add, probExpect_add, probExpect_const, probExpect_smul]
      have hc0_le : ((AdaptiveBatchProtocol.transcriptOut τ₀).passedState.active.card : ℝ) ≤ (st.active.card : ℝ) := by
        exact_mod_cast hw0.2.1
      have hfac_nn : 0 ≤ (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) := by
        unfold retryMissCoeff; positivity
      have hq1_m : probExpect (AdaptiveBatchProtocol.transcriptLaw (Q (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
          (retryMissCoeff (2 ^ r)) ^ 2 * ((AdaptiveBatchProtocol.transcriptOut τ₀).passedState.active.card : ℝ) +
            (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) * charge (AdaptiveBatchProtocol.transcriptOut τ₀).passedState := by
        simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using hq1.1
      have hq1_c : probExpect (AdaptiveBatchProtocol.transcriptLaw (Q (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => charge (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
          (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (kScale : ℝ))) :=
        hq1.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0_le (Nat.cast_nonneg _)) (by positivity))
      nlinarith [hq1_m, hq1_c, hc0_le, hfac_nn, sq_nonneg (retryMissCoeff (2 ^ r))]
    refine (probExpect_mono _ hstep1).trans ?_
    simp only [mul_add, probExpect_add, probExpect_const, probExpect_smul]
    have hstep_coeff := retry_quarter_coeff_step hhalf_pos
    have h2r_eq : (2 : ℕ) * 2 ^ r = 2 ^ (r + 1) := (pow_succ' 2 r).symm
    have h2r_r : ((2 ^ (r + 1) : ℕ) : ℝ) = 2 * ((2 ^ r : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
    have hq_half : (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) ≤ (kScale : ℝ) := by
      change (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) ≤ ((2 ^ (r + 1) : ℕ) : ℝ)
      rw [h2r_r]; nlinarith [retryMissCoeff_le_one (2 ^ r), show (0 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) by positivity]
    have hD_nn : 0 ≤ charge st := hcharge_nn st
    have hif_nn : 0 ≤ (if isFinal then τ_thr else 0) := by split_ifs <;> linarith
    have hm_nn : (0 : ℝ) ≤ (st.active.card : ℝ) := Nat.cast_nonneg _
    have hbdry : (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) *
        (3 * (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (kScale : ℝ)))) ≤
        3 * ((2 * (2 ^ r : ℕ) : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-(100 * ((2 * (2 ^ r : ℕ) : ℕ) : ℤ))) * (st.active.card : ℝ) := by
      have hk_eq : (kScale : ℝ) = ((2 * (2 ^ r : ℕ) : ℕ) : ℝ) := by dsimp only [kScale]; rw [pow_succ']
      have hz_eq : (2 : ℝ) ^ (-(100 * (kScale : ℝ))) = (2 : ℝ) ^ (-(100 * ((2 * (2 ^ r : ℕ) : ℕ) : ℤ))) := by
        rw [← Real.rpow_intCast]; congr 1; dsimp only [kScale]; rw [pow_succ']; push_cast; ring
      rw [hz_eq, ← hk_eq]
      calc (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) *
            (3 * (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * ((2 * (2 ^ r : ℕ) : ℕ) : ℤ))))
          ≤ (kScale : ℝ) *
            (3 * (kScale : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * ((2 * (2 ^ r : ℕ) : ℕ) : ℤ)))) :=
            mul_le_mul_of_nonneg_right hq_half (by positivity)
        _ = 3 * (kScale : ℝ) ^ 2 * (2 : ℝ) ^ (-(100 * ((2 * (2 ^ r : ℕ) : ℕ) : ℤ))) * (st.active.card : ℝ) := by ring
    have hcoeff_m : (4 * (retryMissCoeff (2 ^ r)) ^ 2 + 3 * ((2 * (2 ^ r : ℕ) : ℕ) : ℝ) ^ 2 *
        (2 : ℝ) ^ (-(100 * ((2 * (2 ^ r : ℕ) : ℕ) : ℤ)))) * (st.active.card : ℝ) ≤
        retryMissCoeff kScale * (st.active.card : ℝ) := by
      dsimp only [kScale]; rw [← h2r_eq]; exact mul_le_mul_of_nonneg_right hstep_coeff hm_nn
    have hq0_m : probExpect (AdaptiveBatchProtocol.transcriptLaw (Q idx false kScale st) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
        (retryMissCoeff (2 ^ r)) ^ 2 * (st.active.card : ℝ) +
          (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) * charge st := by
      simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using hq0.1
    have hfac_nn0 : 0 ≤ (1 + retryMissCoeff (2 ^ r)) * ((2 ^ r : ℕ) : ℝ) := by
      unfold retryMissCoeff; positivity
    have hch0 := mul_le_mul_of_nonneg_left hq0.2.1 hfac_nn0
    nlinarith [hq0_m, hch0, hq_half, hbdry, hcoeff_m, hD_nn, hif_nn]
  · rw [protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => charge o.passedState)]
    refine (probExpect_mono _ fun τ₀ => ?_).trans_eq (probExpect_const _ _)
    have hw0 := hq0.2.2.1 τ₀
    have hq1 := hquarter (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState hq1_le hq1_nf hkS_pos hw0.1
    rw [protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => charge o.passedState)]
    refine (probExpect_mono _ fun τ₁ => ?_).trans_eq (probExpect_const _ _)
    have hw1 := hq1.2.2.1 τ₁
    have hq2 := hquarter (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState
      hq2_le hq2_nf hkS_pos (by rw [show idx + 2 * qLen = idx + qLen + qLen by omega]; exact hw1.1)
    rw [protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => charge o.passedState)]
    refine (probExpect_mono _ fun τ₂ => ?_).trans_eq (probExpect_const _ _)
    have hw2 := hq2.2.2.1 τ₂
    have hq3 := hquarter (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState
      hq3_le hq3_f hE (by rw [show idx + 3 * qLen = idx + 2 * qLen + qLen by omega]; exact hw2.1)
    rw [protoMap_probExpect_out (h := fun o : RetryTreeOut n m₀ => charge o.passedState)]
    have hc_le : ((AdaptiveBatchProtocol.transcriptOut τ₂).passedState.active.card : ℝ) ≤ (st.active.card : ℝ) := by
      exact_mod_cast hw2.2.1.trans (hw1.2.1.trans hw0.2.1)
    nlinarith [hq3.2.1, hc_le, show (0 : ℝ) ≤ (kScale : ℝ) * (2 : ℝ) ^ (-(100 * (E_end : ℝ))) by positivity]
  · intro τ
    obtain ⟨τ₀, r0, heq0⟩ := protoBind_transcriptOut_exists _ _ τ
    obtain ⟨τ₁, r1, heq1⟩ := protoBind_transcriptOut_exists _ _ r0
    obtain ⟨τ₂, r2, heq2⟩ := protoBind_transcriptOut_exists _ _ r1
    obtain ⟨τ₃, heq3⟩ := protoMap_transcriptOut_exists _ _ r2
    rw [heq0, heq1, heq2, heq3]
    have hw0 := hq0.2.2.1 τ₀
    have hq1 := hquarter (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState hq1_le hq1_nf hkS_pos hw0.1
    have hw1 := hq1.2.2.1 τ₁
    have hq2 := hquarter (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState
      hq2_le hq2_nf hkS_pos (by rw [show idx + 2 * qLen = idx + qLen + qLen by omega]; exact hw1.1)
    have hw2 := hq2.2.2.1 τ₂
    have hq3 := hquarter (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState
      hq3_le hq3_f hE (by rw [show idx + 3 * qLen = idx + 2 * qLen + qLen by omega]; exact hw2.1)
    have hw3 := hq3.2.2.1 τ₃
    have hs0 := hQ_act idx false kScale st τ₀
    have hs1 := (hQ_act (idx + qLen) false kScale _ τ₁).trans hs0
    have hs2 := (hQ_act (idx + 2 * qLen) false kScale _ τ₂).trans hs1
    refine ⟨by rw [show idx + 4 ^ (r + 1) = idx + 3 * qLen + qLen by omega]; exact hw3.1,
      Finset.union_subset (Finset.union_subset (Finset.union_subset hw0.2.2 (hw1.2.2.trans hs0))
        (hw2.2.2.trans hs1)) (hw3.2.2.trans hs2)⟩
  · intro hfin_t hEν i
    rw [protoBind_probEvent_out (E := fun o : RetryTreeOut n m₀ => wrongPred o i)]
    refine (probExpect_mono _ fun τ₀ => ?_).trans_eq (probExpect_const _ _)
    have hw0 := hq0.2.2.1 τ₀
    have hq1 := hquarter (idx + qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₀).passedState hq1_le hq1_nf hkS_pos hw0.1
    rw [protoBind_probEvent_out (E := fun o : RetryTreeOut n m₀ => wrongPred o i)]
    refine (probExpect_mono _ fun τ₁ => ?_).trans_eq (probExpect_const _ _)
    have hw1 := hq1.2.2.1 τ₁
    have hq2 := hquarter (idx + 2 * qLen) false kScale (AdaptiveBatchProtocol.transcriptOut τ₁).passedState
      hq2_le hq2_nf hkS_pos (by rw [show idx + 2 * qLen = idx + qLen + qLen by omega]; exact hw1.1)
    rw [protoBind_probEvent_out (E := fun o : RetryTreeOut n m₀ => wrongPred o i)]
    refine (probExpect_mono _ fun τ₂ => ?_).trans_eq (probExpect_const _ _)
    have hw2 := hq2.2.2.1 τ₂
    have hq3 := hquarter (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState
      hq3_le hq3_f hE (by rw [show idx + 3 * qLen = idx + 2 * qLen + qLen by omega]; exact hw2.1)
    rw [protoMap_probEvent_out (E := fun o : RetryTreeOut n m₀ => wrongPred o i)]
    have hmono : probEvent (AdaptiveBatchProtocol.transcriptLaw (Q (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ₃ => wrongPred (RetryTreeOut.mk (AdaptiveBatchProtocol.transcriptOut τ₃).passedState
          ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪
            (AdaptiveBatchProtocol.transcriptOut τ₂).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₃).missed)
          (AdaptiveBatchProtocol.transcriptOut τ₃).voteSign) i) ≤
        probEvent (AdaptiveBatchProtocol.transcriptLaw (Q (idx + 3 * qLen) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState)
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ₃ => wrongPred (AdaptiveBatchProtocol.transcriptOut τ₃) i) :=
      probEvent_mono _ fun τ₃ h =>
        (hwrong_vote (RetryTreeOut.mk (AdaptiveBatchProtocol.transcriptOut τ₃).passedState
          ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪
            (AdaptiveBatchProtocol.transcriptOut τ₂).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₃).missed)
          (AdaptiveBatchProtocol.transcriptOut τ₃).voteSign) (AdaptiveBatchProtocol.transcriptOut τ₃) i rfl).mp h
    exact hmono.trans (hq3.2.2.2 hfin_t hEν i)

/-- Full single round protocol (`lem:retry-tree`, `sec_pauli_core.tex:157–222`):
    cold-start zero-field comparison at `t₀` with confidence `ν = 2^R`, followed by
    `retryTreeSubProto R 0 true ν`. -/
def pauliRoundProto {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (_hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ) :
    AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2 :=
  let ν := 2 ^ R
  let H := ν ^ 2
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
  let C₀ := coldStartCircuit P_pos H a hH1 hm₀ ha_pos k hk
  let V_ν := pauliV a ν
  protoBind (protoRepeat V_ν C₀.bellCompareProto) fun bellOuts =>
    let z₀ : Fin m₀ → ℝ := fun i =>
      (V_ν : ℝ)⁻¹ * ∑ s' : Fin V_ν, bellPauliSign (P_pos i) (bellOuts s') / 4
    let passed₀ : Finset (Fin m₀) := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
    let missed₀ : Finset (Fin m₀) := Finset.univ \ passed₀
    let initSt : RetryTreeState n m₀ :=
      { active := passed₀
        groups := [⟨m₀, C₀⟩]
        assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
        zPrev := z₀ }
    protoMap (fun o => { o with missed := missed₀ ∪ o.missed })
      (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos R 0 true ν initSt)

set_option maxHeartbeats 3200000 in
/-- **Lemma E.2 (`lem:retry-tree`, `sec_pauli_core.tex:188–222`):**
    Unconditional, zero-oracle copy, expected-miss, and per-position wrong-vote bounds for
    the concrete recursive 4-quarter retry-tree protocol `pauliRoundProto`! -/
theorem lem_retry_tree {n M m₀ d R : ℕ}
    (hn : 4 ≤ n) (_hM : 2 ≤ M) (hm₀ : 1 ≤ m₀) (hR : 2 ≤ R)
    (P_all : Fin M → PauliString n) (hrank : (pauliCommMatrix P_all).rank = 2 * d)
    (P_pos : Fin m₀ → PauliString n) (hP_pos : ∀ i : Fin m₀, ∃ j : Fin M, P_pos i = P_all j)
    (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (M₀ : ℕ) (hM₀_lt : M₀ < 4 ^ n) (hm₀_le : m₀ ≤ 2 * M₀) (ha_gt : (2 : ℝ) ^ (-(n : ℝ)) < a)
    (h2H : (1 + (d : ℝ)) ≤ (2 : ℝ) ^ ((2 ^ R) ^ 2))
    (hH_le : (2 ^ R) ^ 2 ≤ 4 * max 16 n)
    (k : ℕ) (hk : 1 ≤ k) (hn_lt_8k : (n : ℝ) < 8 * (k : ℝ))
    (p_pos : Fin m₀ → ℝ) :
    let ν := 2 ^ R
    let prot := pauliRoundProto P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos
    -- (1) Deterministic copy cap `≤ 11 * pauliN a * ν^3`
    (∀ τ : AdaptiveBatchProtocol.Transcript prot,
      AdaptiveBatchProtocol.transcriptCopies τ ≤ 11 * pauliN a * ν ^ 3) ∧
    -- (2) For EVERY `ρ` meeting pilot accuracy on `p_pos`:
    ∀ (ρ : MState (QubitVec n)),
      let b : Fin m₀ → ℝ := fun i => ρ.exp_val (singleTestOp (P_pos i))
      (∀ i : Fin m₀, |p_pos i - (b i) ^ 2| ≤ pauliEta0 * a ^ 2 ∧ 2 * a ^ 2 ≤ p_pos i) →
      -- Expected misses `≤ Q^{-2} m₀` (`Q = 2^ν`)
      probExpect (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
        (2 : ℝ) ^ (-(2 * (ν : ℤ))) * (m₀ : ℝ) ∧
      -- Per-position wrong vote probability `≤ Q^{-100}`
      (∀ i : Fin m₀,
        probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => (AdaptiveBatchProtocol.transcriptOut τ).voteSign i = some (decide (b i < 0))) ≤
          (2 : ℝ) ^ (-(100 * (ν : ℤ)))) := by
  intro ν prot
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have h2V1 : 2 * pauliV a 1 ≤ pauliN a := hpb.2.2.2.2.1
  have hν4 : 4 ≤ ν := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hR
  have hH1 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν (by omega)
  -- Copy bound for `retryTreeSubProto` at scale `r` with incoming group count `G_in`
  -- Total copies bounded by `retryTreeCopies R (pauliN a) (pauliV a 1) ≤ 11 * pauliN a * ν^3`!
  have hV_mul : ∀ E : ℕ, 1 ≤ E → pauliV a E ≤ E * pauliV a 1 := by
    intro E hE
    unfold pauliV
    simp only [Nat.cast_one]
    have h1 : (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 =
        (E : ℝ) * ((4096 : ℝ) * 1 / ((pauliC1 * a) * a) ^ 2) := by ring
    rw [h1]
    have hceil_le : Nat.ceil ((E : ℝ) * ((4096 : ℝ) * 1 / ((pauliC1 * a) * a) ^ 2)) ≤
        E * Nat.ceil ((4096 : ℝ) * 1 / ((pauliC1 * a) * a) ^ 2) := by
      refine Nat.ceil_le.mpr ?_
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg E)
    have hmax1 : 1 ≤ E * max 1 (Nat.ceil ((4096 : ℝ) * 1 / ((pauliC1 * a) * a) ^ 2)) :=
      Nat.mul_pos hE (le_max_left 1 _)
    exact max_le hmax1 (hceil_le.trans (Nat.mul_le_mul_left E (le_max_right 1 _)))
  -- Exact recursive copy budget of `retryTreeSubProto r idx isFinal E_end st` when `st.groups.length ≤ G_in`!
  let subCap : ℕ → ℕ → Bool → ℕ → ℕ :=
    fun r => Nat.rec
      (fun G_in isFinal E_end =>
        G_in * pauliN a + pauliN a + 2 * pauliV a E_end + (if isFinal then pauliV a ν else 0))
      (fun r ih G_in isFinal E_end =>
        (ih G_in false (2 ^ (r + 1)) + ih G_in false (2 ^ (r + 1))) +
        2 * (ih (2 ^ (r + 1)) false (2 ^ (r + 1)) + ih (2 ^ (r + 1)) false (2 ^ (r + 1))) +
        (ih (2 ^ (r + 1)) isFinal E_end + ih (2 ^ (r + 1)) isFinal E_end))
      r
  have hsub_copies : ∀ (r idx : ℕ) (isFinal : Bool) (E_end G_in : ℕ) (st : RetryTreeState n m₀),
      st.groups.length ≤ G_in →
      ∀ τ : AdaptiveBatchProtocol.Transcript (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end st),
        AdaptiveBatchProtocol.transcriptCopies τ ≤ subCap r G_in isFinal E_end := by
    intro r; induction r with
    | zero =>
      intro idx isFinal E_end G_in st hG
      dsimp only [subCap]
      have ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      have ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1) := by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      by_cases hne : st.active.Nonempty
      · by_cases hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
            (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
            (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
              (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
              hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂)
        · cases isFinal
          · refine transcriptCopies_le_nat_of_proto_eq
              (retryTreeSubProto_zero_pos_false P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf ht_cur_pos ht_next_pos)
              _ fun τ => ?_
            refine protoBind_transcriptCopies_le
              (C₁ := G_in * pauliN a + pauliN a + 2 * pauliV a E_end) (C₂ := 0) _ _ (fun τ₁ =>
              (oneTransitionProto_copies_le _ _ _ _ _ _ _ _ _ _ τ₁).trans
                (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hG) _) _))
              (fun _ _ => by simp [AdaptiveBatchProtocol.transcriptCopies]) τ
          · refine transcriptCopies_le_nat_of_proto_eq
              (retryTreeSubProto_zero_pos_true P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf ht_cur_pos ht_next_pos)
              _ fun τ => ?_
            refine protoBind_transcriptCopies_le
              (C₁ := G_in * pauliN a + pauliN a + 2 * pauliV a E_end) (C₂ := pauliV a ν) _ _ (fun τ₁ =>
              (oneTransitionProto_copies_le _ _ _ _ _ _ _ _ _ _ τ₁).trans
                (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hG) _) _))
              (fun out τ₂ => by
                rw [protoMap_transcriptCopies]
                simpa [ν] using protoRepeat_copies_le (pauliV a (2 ^ R)) out.outCircuit.readoutProto (C := 1)
                  (fun τr => (out.outCircuit.readoutProto_copies τr).le) _) τ
        · refine transcriptCopies_le_nat_of_proto_eq
            (retryTreeSubProto_zero_neg_wf P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx isFinal E_end st hne hwf)
            _ fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
      · refine transcriptCopies_le_nat_of_proto_eq
          (retryTreeSubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx isFinal E_end st hne)
          _ fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
    | succ r ih =>
      intro idx isFinal E_end G_in st hG
      let sub_r := retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r
      have hq_cap : ∀ (qIdx : ℕ) (qFin : Bool) (qE G_q : ℕ) (curSt : RetryTreeState n m₀),
          curSt.groups.length ≤ G_q →
          ∀ τq : AdaptiveBatchProtocol.Transcript (retryTreeQuarter sub_r qIdx qFin qE curSt),
            AdaptiveBatchProtocol.transcriptCopies τq ≤ subCap r G_q qFin qE + subCap r G_q qFin qE := by
        intro qIdx qFin qE G_q curSt hGq
        by_cases hne : curSt.active.Nonempty
        · refine transcriptCopies_le_nat_of_proto_eq (retryTreeQuarter_pos sub_r qIdx qFin qE curSt hne) _ fun τq => ?_
          refine protoBind_transcriptCopies_le (C₁ := subCap r G_q qFin qE) (C₂ := subCap r G_q qFin qE) _ _
            (ih qIdx qFin qE G_q curSt hGq) (fun out₁ τ₂ => ?_) τq
          rw [protoMap_transcriptCopies]
          refine ih qIdx qFin qE G_q _ ?_ _
          split_ifs; · exact hGq
          · simp
        · refine transcriptCopies_le_nat_of_proto_eq (retryTreeQuarter_neg sub_r qIdx qFin qE curSt hne)
            _ fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
      have hq_grp : ∀ (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : RetryTreeState n m₀)
          (τq : AdaptiveBatchProtocol.Transcript (retryTreeQuarter sub_r qIdx qFin qE curSt)),
          (AdaptiveBatchProtocol.transcriptOut τq).passedState.groups.length ≤ 2 ^ (r + 1) := by
        intro qIdx qFin qE curSt τq
        have h := retryTreeQuarter_groups_le sub_r (2 ^ r)
          (retryTreeSubProto_groups_le P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r) qIdx qFin qE curSt τq
        rwa [pow_succ']
      refine transcriptCopies_le_nat_of_proto_eq
        (retryTreeSubProto_succ P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end st) _ fun τ => ?_
      exact retryTreeFourQuarters_copies_le (retryTreeQuarter sub_r)
        (subCap r G_in false (2 ^ (r + 1)) + subCap r G_in false (2 ^ (r + 1)))
        (subCap r (2 ^ (r + 1)) false (2 ^ (r + 1)) + subCap r (2 ^ (r + 1)) false (2 ^ (r + 1)))
        (subCap r (2 ^ (r + 1)) isFinal E_end + subCap r (2 ^ (r + 1)) isFinal E_end)
        (2 ^ (r + 1)) G_in r idx isFinal E_end st hG hq_grp
        (fun cs hcs => hq_cap idx false (2 ^ (r + 1)) G_in cs hcs)
        (fun qIdx cs hcs => hq_cap qIdx false (2 ^ (r + 1)) (2 ^ (r + 1)) cs hcs)
        (fun cs hcs => hq_cap (idx + 3 * 4 ^ r) isFinal E_end (2 ^ (r + 1)) cs hcs) τ
  -- Closed-form upper bound on `subCap`: matches `retryTreeCopies`!
  have hsubCap_eq : ∀ (r G_in : ℕ) (isFinal : Bool) (E_end : ℕ), 1 ≤ E_end →
      subCap r G_in isFinal E_end ≤
        pauliN a * (2 ^ r) ^ 3 +
        (3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * (2 ^ (j + 1)) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a)) +
        (2 ^ r * G_in * pauliN a + 2 * 2 ^ r * (E_end * pauliV a 1) + if isFinal then 2 ^ r * (ν * pauliV a 1) else 0) := by
    intro r; induction r with
    | zero =>
      intro G_in isFinal E_end hE
      have hV1 := hV_mul E_end hE
      have hVν := hV_mul ν (by omega)
      change G_in * pauliN a + pauliN a + 2 * pauliV a E_end + (if isFinal then pauliV a ν else 0) ≤ _
      simp only [pow_zero, one_pow, one_mul, mul_one, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      have h1 : 2 * pauliV a E_end ≤ 2 * (E_end * pauliV a 1) := Nat.mul_le_mul_left 2 hV1
      cases isFinal
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      · simp only [↓reduceIte]; omega
    | succ r ih =>
      intro G_in isFinal E_end hE
      have h1 := ih G_in false (2 ^ (r + 1)) (Nat.one_le_pow _ 2 (by norm_num))
      have h2 := ih (2 ^ (r + 1)) false (2 ^ (r + 1)) (Nat.one_le_pow _ 2 (by norm_num))
      have h3 := ih (2 ^ (r + 1)) isFinal E_end hE
      change (subCap r G_in false (2 ^ (r + 1)) + subCap r G_in false (2 ^ (r + 1))) +
        2 * (subCap r (2 ^ (r + 1)) false (2 ^ (r + 1)) + subCap r (2 ^ (r + 1)) false (2 ^ (r + 1))) +
        (subCap r (2 ^ (r + 1)) isFinal E_end + subCap r (2 ^ (r + 1)) isFinal E_end) ≤ _
      have hsum_split : ∑ j ∈ Finset.range (r + 1), 8 ^ (r + 1 - (j + 1)) *
            (2 * (2 ^ (j + 1)) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) =
          8 * (∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) *
            (2 * (2 ^ (j + 1)) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a)) +
          (2 * (2 ^ (r + 1)) * (2 ^ (r + 1) * pauliV a 1) + (2 ^ (r + 1)) ^ 2 * pauliN a) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < r := Finset.mem_range.mp hj
        have hexp : r + 1 - (j + 1) = (r - (j + 1)) + 1 := by omega
        rw [hexp, pow_succ', mul_assoc]
      have hcomb := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1)
        (Nat.mul_le_mul_left 2 (Nat.add_le_add h2 h2))) (Nat.add_le_add h3 h3)
      refine hcomb.trans_eq ?_
      rw [hsum_split, pow_succ' 2 r]
      cases isFinal <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;> ring
  have hcopies_total : ∀ τ : AdaptiveBatchProtocol.Transcript prot,
      AdaptiveBatchProtocol.transcriptCopies τ ≤ 11 * pauliN a * ν ^ 3 := by
    intro τ
    dsimp only [prot, pauliRoundProto] at τ
    have hVν := hV_mul ν (by omega)
    have hbound := protoBind_transcriptCopies_le (C₁ := 2 * (ν * pauliV a 1))
      (C₂ := pauliN a * (2 ^ R) ^ 3 +
        (3 * ∑ j ∈ Finset.range R, 8 ^ (R - (j + 1)) * (2 * (2 ^ (j + 1)) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a)) +
        (2 ^ R * 1 * pauliN a + 2 * 2 ^ R * (ν * pauliV a 1) + 2 ^ R * (ν * pauliV a 1))) _ _
      (fun τ₀ => (protoRepeat_copies_le (pauliV a ν) _ (C := 2) (fun τb => (PauliSavedCircuit.bellCompareProto_copies _ τb).le) τ₀).trans
        (by nlinarith [hVν]))
      (fun bellOuts τ₁ => by
        rw [protoMap_transcriptCopies]
        simpa using (hsub_copies R 0 true ν 1 _ (by simp) _).trans (hsubCap_eq R 1 true ν (by omega))) τ
    let hspec_dummy : TransitionAttemptSpec R :=
      { m₀ := 0, hm₀_nn := le_rfl, N := pauliN a, V₁ := pauliV a 1, h2V₁_le_N := h2V1
        miss := fun _ _ _ _ => 0, hmiss_nn := fun _ _ _ _ _ _ => le_rfl
        hbase := fun _ _ _ hm hD => by split_ifs <;> linarith
        hrec := fun _ _ _ _ _ _ => by norm_num
        roundMisses := 0, hroundMisses := by norm_num }
    have htree_cap := (lem_retry_tree_of_attempt hR hspec_dummy).2.2.2.1
    dsimp only [retryTreeCopies, hspec_dummy] at htree_cap
    -- Compare `hbound` with `retryTreeCopies R (pauliN a) (pauliV a 1) ≤ 11 * pauliN a * ν^3`
    have hle : 2 * (ν * pauliV a 1) +
        (pauliN a * (2 ^ R) ^ 3 +
          3 * ∑ j ∈ Finset.range R, 8 ^ (R - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
          (2 ^ R * 1 * pauliN a + 2 * 2 ^ R * (ν * pauliV a 1) + 2 ^ R * (ν * pauliV a 1))) ≤
        pauliN a * (2 ^ R) ^ 3 +
          3 * ∑ j ∈ Finset.range R, 8 ^ (R - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
          (2 * (2 ^ R * pauliV a 1) + 2 ^ R * pauliN a + 3 * 2 ^ R * (2 ^ R * pauliV a 1)) := by
      dsimp only [ν]; simp only [mul_one]; linarith
    exact hbound.trans (hle.trans htree_cap)
  refine ⟨hcopies_total, ?_⟩
  -- Part (2): Expected misses `≤ Q^{-2} m₀` and per-position wrong vote `≤ Q^{-100}` via `prop_one_transition` + `lem_retry_tree_of_attempt`!
  intro ρ b hpilot
  -- Define well-formedness of a `RetryTreeState` at schedule index `idx`
  let H := ν ^ 2
  let wfState (idx : ℕ) (st : RetryTreeState n m₀) : Prop :=
    (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength H m₀ a idx) ∧
    (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
    (∀ g : Fin st.groups.length,
      ((st.groups.get g).1 : ℝ) * (pauliScheduleStrength H m₀ a idx) ^ 2 / ((st.groups.get g).2.L : ℝ) ≤
        32 * pauliZeta * (k : ℝ)) ∧
    (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
    (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
      (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
      hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂) ∧
    (∀ i ∈ st.active, p_pos i / 2 ≤ |st.zPrev i|)
  let chargeOf (st : RetryTreeState n m₀) : ℝ :=
    ∑ i ∈ st.active,
      if hi : i ∈ st.active then
        excessCharge pauliEta0 a (st.zPrev i)
          (b i * ((st.groups.get (st.assign i hi).1).2.replayState ρ).exp_val (singleTestOp (P_pos i)))
      else 0
  let τ_thr : ℝ := (2 : ℝ) ^ (-(H : ℤ)) * (m₀ : ℝ)
  -- Inductive scale-`r` miss bound, outgoing expected charge bound, and well-formedness preservation!
  have hind : ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀),
      idx + 4 ^ r ≤ H → (isFinal = true ↔ idx + 4 ^ r = H) → 1 ≤ E_end → wfState idx st →
      let subP := retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end st
      -- (a) Expected misses `≤ retryMissCoeff (2^r) * st.active.card + 2^r * (chargeOf st + if isFinal then τ_thr else 0)`
      probExpect (AdaptiveBatchProtocol.transcriptLaw subP (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) ≤
        retryMissCoeff (2 ^ r) * (st.active.card : ℝ) +
          ((2 ^ r : ℕ) : ℝ) * (chargeOf st + if isFinal then τ_thr else 0) ∧
      -- (b) Outgoing expected charge `≤ 2^r * st.active.card * 2^{-100 E_end}`
      probExpect (AdaptiveBatchProtocol.transcriptLaw subP (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => chargeOf (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
        ((2 ^ r : ℕ) : ℝ) * (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (E_end : ℝ))) ∧
      -- (c) Output state well-formedness at `idx + 4^r` and `missed ⊆ st.active`
      (∀ τ : AdaptiveBatchProtocol.Transcript subP,
        wfState (idx + 4 ^ r) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
        (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ st.active) ∧
      -- (d) If `isFinal = true` and `E_end = ν`, per-position wrong vote `≤ 2^r * (2 ν + 1) * exp(-128 ν)`
      (isFinal = true → E_end = ν → ∀ i : Fin m₀,
        probEvent (AdaptiveBatchProtocol.transcriptLaw subP (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => (AdaptiveBatchProtocol.transcriptOut τ).voteSign i = some (decide (b i < 0))) ≤
          ((2 ^ r : ℕ) : ℝ) * ((2 * (ν : ℝ) + 1) * Real.exp (-128 * (ν : ℝ)))) := by
    intro r; induction r with
    | zero =>
      intro idx isFinal E_end st hidx_le hfin_iff hE hwf
      have hidx_lt : idx < H := by omega
      have hlog_cur := pauliScheduleStrength_log_bound hn hM₀_lt hm₀ hm₀_le ha_pos ha_gt hH1 hH_le hn_lt_8k idx
      have hlog_nxt := pauliScheduleStrength_log_bound hn hM₀_lt hm₀ hm₀_le ha_pos ha_gt hH1 hH_le hn_lt_8k (idx + 1)
      have ht0 := pauliStartStrength_spec hH1 hm₀ ha_pos
      have ht_cur_pos : 0 < pauliScheduleStrength H m₀ a idx := by
        unfold pauliScheduleStrength; rw [ite_eq_left hidx_lt]; exact mul_pos (by positivity) ht0.1
      have ht_le : pauliScheduleStrength H m₀ a idx ≤ pauliScheduleStrength H m₀ a (idx + 1) := by
        unfold pauliScheduleStrength; rw [ite_eq_left hidx_lt]; split_ifs with h1
        · rw [pow_succ']; linarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ idx) ht0.1]
        · have : idx + 1 = H := by omega
          have hpow : (2 : ℝ) ^ idx ≤ (2 : ℝ) ^ H := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith [ht0.2.2.2.2.2, ht0.1]
      have ht_nxt_le : pauliScheduleStrength H m₀ a (idx + 1) ≤ pauliC1 * a := by
        unfold pauliScheduleStrength; split_ifs with h1
        · have hpow : (2 : ℝ) ^ (idx + 1) ≤ (2 : ℝ) ^ H := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith [ht0.2.2.2.2.2, ht0.1]
        · exact le_rfl
      by_cases hne : st.active.Nonempty
      · have hcard_pos : 1 ≤ st.active.card := Finset.Nonempty.card_pos hne
        have hG_pos : 1 ≤ st.groups.length := by
          rcases hne with ⟨i₀, hi₀⟩; have := (st.assign i₀ hi₀).1.isLt; omega
        let bun := st.toBundle P_pos (pauliScheduleStrength H m₀ a idx) ht_cur_pos k hk
          hwf.1 hwf.2.1 hwf.2.2.2.1 hwf.2.2.2.2.1
        let eA := st.active.pauliActiveOrder
        -- Check `hmode`: either `idx + 1 < H` (exact doubling!) or `idx + 1 = H` (jump or doubling!)
        have hD_eq : chargeOf st = ∑ q : Fin st.active.card,
            excessCharge pauliEta0 a (st.zPrev (eA.symm q).1)
              (b (eA.symm q).1 * ((bun.circ (bun.grp q)).replayState ρ).exp_val (singleTestOp (bun.P_pos q))) := by
          unfold chargeOf
          rw [← Finset.sum_coe_sort st.active, ← Equiv.sum_comp eA.symm]
          refine Finset.sum_congr rfl fun q _ => by
            simp only [dite_eq_left (eA.symm q).2, bun, RetryTreeState.toBundle, eA]
        -- Helper: bound for `oneTransitionProto` (applies whenever `idx + 1 < H`, or `idx + 1 = H` with doubling, or `idx + 1 = H` with `st.active.card ≥ τ_thr`)
        have hmode_or_small :
            (pauliScheduleStrength H m₀ a (idx + 1) = 2 * pauliScheduleStrength H m₀ a idx ∨
             (2 * pauliScheduleStrength H m₀ a idx < pauliScheduleStrength H m₀ a (idx + 1) ∧
              pauliC1 ^ 2 * (d : ℝ) / 16 ≤ (st.active.card : ℝ) * (pauliScheduleStrength H m₀ a idx) ^ 2)) ∨
            (isFinal = true ∧ (st.active.card : ℝ) < τ_thr) := by
          by_cases h1 : idx + 1 < H
          · left; left
            unfold pauliScheduleStrength; rw [ite_eq_left h1, ite_eq_left hidx_lt, pow_succ']; ring
          · have hlast : idx + 1 = H := by omega
            have hfin_t : isFinal = true := hfin_iff.mpr (by omega)
            by_cases hbig : τ_thr ≤ (st.active.card : ℝ)
            · left
              unfold pauliScheduleStrength
              rw [ite_eq_right (by omega : ¬ idx + 1 < H), ite_eq_left hidx_lt]
              have h2H_eq : 2 * ((2 : ℝ) ^ idx * pauliStartStrength H m₀ a) =
                  (2 : ℝ) ^ H * pauliStartStrength H m₀ a := by
                rw [← mul_assoc, ← pow_succ', hlast]
              rw [h2H_eq]
              rcases lt_or_eq_of_le ht0.2.2.2.2.2 with hlt | heq
              · right; refine ⟨hlt, ?_⟩
                -- Since `a`, `pauliC1`, `t₀` are all powers of 2 and `2^H * t₀ < pauliC1 * a`, `2 * (2^H * t₀) ≤ pauliC1 * a`!
                have h2mul : 2 * ((2 : ℝ) ^ H * pauliStartStrength H m₀ a) ≤ pauliC1 * a := by
                  obtain ⟨ea, ha_eq⟩ := ha_pow
                  obtain ⟨et, ht_eq⟩ := ht0.2.2.2.1
                  have hc1_eq : pauliC1 = (2 : ℝ) ^ (-(16 : ℤ)) := by unfold pauliC1; norm_num
                  rw [ht_eq, hc1_eq, ha_eq, ← zpow_natCast (2 : ℝ) H, ← zpow_add₀ (by norm_num),
                    ← zpow_add₀ (by norm_num)] at hlt ⊢
                  have hexp_lt : (H : ℤ) + -(et : ℤ) < -(16 : ℤ) + -(ea : ℤ) := by
                    by_contra hge; push Not at hge
                    exact not_le.mpr hlt (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge)
                  have hexp_le : 1 + ((H : ℤ) + -(et : ℤ)) ≤ -(16 : ℤ) + -(ea : ℤ) := by omega
                  calc 2 * (2 : ℝ) ^ ((H : ℤ) + -(et : ℤ))
                      = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ ((H : ℤ) + -(et : ℤ)) := by rw [zpow_one]
                    _ = (2 : ℝ) ^ (1 + ((H : ℤ) + -(et : ℤ))) := (zpow_add₀ (by norm_num) _ _).symm
                    _ ≤ (2 : ℝ) ^ (-(16 : ℤ) + -(ea : ℤ)) := zpow_le_zpow_right₀ (by norm_num) hexp_le
                have hrt := retry_schedule_jump_threshold hH1 h2H (Nat.cast_pos.mpr hm₀) pauliC1_pos
                  ht0.2.2.1 h2mul hbig
                simpa [H, show H - 1 = idx by omega] using hrt.2.2
              · left; exact heq.symm
            · right; exact ⟨hfin_t, not_le.mp hbig⟩
        -- Unfold `retryTreeSubProto` at `r = 0` (`hne` and `hwf` both hold!)
        have hwf_cond : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength H m₀ a idx) ∧
            (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
            (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
              (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
              hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂) :=
          ⟨hwf.1, hwf.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1⟩
        -- Prove (c) well-formedness preservation, (b) outgoing charge, (a) misses, and (d) wrong votes!
        have hmiss_eq : ∀ (out : TransitionAttemptOut n st.active.card),
            (st.active \ (st.active.filter fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false)).card =
            (Finset.univ.filter fun q : Fin st.active.card => out.passed q = false).card := fun out => by
          let eSub : {i : Fin m₀ // i ∈ st.active \ (st.active.filter fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false)} ≃
              {q : Fin st.active.card // out.passed q = false} :=
            { toFun := fun ⟨i, hi⟩ =>
                have hiA : i ∈ st.active := (Finset.mem_sdiff.mp hi).1
                ⟨eA ⟨i, hiA⟩, by
                  have hnot := (Finset.mem_sdiff.mp hi).2
                  simp only [Finset.mem_filter, dite_eq_left hiA] at hnot
                  exact Bool.eq_false_iff.mpr fun ht => hnot ⟨hiA, ht⟩⟩
              invFun := fun ⟨q, hq⟩ =>
                ⟨(eA.symm q).1, Finset.mem_sdiff.mpr ⟨(eA.symm q).2, by
                  simp [Finset.mem_filter, (eA.symm q).2, hq]⟩⟩
              left_inv := fun ⟨i, hi⟩ => Subtype.ext (by simp [eA])
              right_inv := fun ⟨q, hq⟩ => Subtype.ext (by simp [eA]) }
          rw [← Fintype.card_coe, Fintype.card_congr eSub, Fintype.card_subtype]
        -- Use `bell_comparison_charge_tail` for outgoing charge (b) & `prop_one_transition` for misses (a)!
        have htr_charge_all : ∀ i : Fin st.active.card,
            probEvent (AdaptiveBatchProtocol.transcriptLaw
                (oneTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) (lt_of_lt_of_le ht_cur_pos ht_le)
                  E_end ha_pos ha_le ha_pow bun (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1))
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => 0 < excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ).zNew i)
                (b (eA.symm i).1 * ((AdaptiveBatchProtocol.transcriptOut τ).outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))) +
            probExpect (AdaptiveBatchProtocol.transcriptLaw
                (oneTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) (lt_of_lt_of_le ht_cur_pos ht_le)
                  E_end ha_pos ha_le ha_pow bun (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1))
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ).zNew i)
                (b (eA.symm i).1 * ((AdaptiveBatchProtocol.transcriptOut τ).outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))) ≤
              (2 : ℝ) ^ (-(100 * (E_end : ℝ))) := by
          -- Directly from `bell_comparison_charge_tail` on `oneTransitionProto`'s Bell step (needs NO `hmode`!)
          intro i
          unfold oneTransitionProto; dsimp only
          rw [protoBind_probEvent_out (E := fun o : TransitionAttemptOut n st.active.card =>
                0 < excessCharge pauliEta0 a (o.zNew i) (b (eA.symm i).1 * (o.outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))),
              protoBind_probExpect_out (g := fun o : TransitionAttemptOut n st.active.card =>
                excessCharge pauliEta0 a (o.zNew i) (b (eA.symm i).1 * (o.outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))),
              ← probExpect_add]
          refine (probExpect_mono _ fun τ₁ => ?_).trans_eq (probExpect_const _ _)
          rw [protoMap_probEvent_out (E := fun o : TransitionAttemptOut n st.active.card =>
                0 < excessCharge pauliEta0 a (o.zNew i) (b (eA.symm i).1 * (o.outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))),
              protoMap_probExpect_out (h := fun o : TransitionAttemptOut n st.active.card =>
                excessCharge pauliEta0 a (o.zNew i) (b (eA.symm i).1 * (o.outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos i))))]
          dsimp only
          let C_out := oneTransitionBuildCircuit a (pauliScheduleStrength H m₀ a (idx + 1))
            (lt_of_lt_of_le ht_cur_pos ht_le) ha_pos ha_le ha_pow bun
            (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1) (AdaptiveBatchProtocol.transcriptOut τ₁)
          rw [probEvent_transcript_eq_output (P := protoRepeat (pauliV a E_end) C_out.bellCompareProto)
                (E := fun xs : Fin (pauliV a E_end) → (Fin n → Qubit × Qubit) =>
                  0 < excessCharge pauliEta0 a ((pauliV a E_end : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E_end),
                    bellPauliSign (bun.P_pos i) (xs r') / 4) (b (eA.symm i).1 * (C_out.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))),
              probExpect_transcript_eq_output (P := protoRepeat (pauliV a E_end) C_out.bellCompareProto)
                (f := fun xs : Fin (pauliV a E_end) → (Fin n → Qubit × Qubit) =>
                  excessCharge pauliEta0 a ((pauliV a E_end : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E_end),
                    bellPauliSign (bun.P_pos i) (xs r') / 4) (b (eA.symm i).1 * (C_out.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))),
              protoRepeat_outputLaw]
          have hsw : probProdPi (fun _ : Fin (pauliV a E_end) =>
                AdaptiveBatchProtocol.outputLaw C_out.bellCompareProto (AdaptiveBatchProtocol.iidSupply ρ)) =
              probProdPi (fun _ : Fin (pauliV a E_end) => (bellPOVM n).measure (ρ ⊗ᴹ C_out.replayState ρ)) := by
            refine congrArg probProdPi (funext fun _ => ?_)
            rw [PauliSavedCircuit.bellCompareProto_outputLaw, bellPOVM_measure_swap]
          rw [hsw]
          exact (bell_comparison_charge_tail ρ (C_out.replayState ρ) (bun.P_pos i) pauliEta0_pos pauliC1_pos pauliC1_le
            ha_pos hE (le_max_left 1 _) (hpb.2.2.2.2.2.2 E_end hE).1).2.2
        have hsub0_eq := retryTreeSubProto_zero_pos P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos
          idx isFinal E_end st hne hwf_cond ht_cur_pos (lt_of_lt_of_le ht_cur_pos ht_le)
        refine ⟨?_, ?_, ?_, ?_⟩
        · -- (a) Expected misses
          simp only [pow_zero, retryMissCoeff_one, Nat.cast_one, one_mul]
          have hexp_eq : probExpect (AdaptiveBatchProtocol.transcriptLaw
                (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos 0 idx isFinal E_end st)
                (AdaptiveBatchProtocol.iidSupply ρ))
                (fun τ => ((AdaptiveBatchProtocol.transcriptOut τ).missed.card : ℝ)) =
              probExpect (AdaptiveBatchProtocol.transcriptLaw
                (oneTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) (lt_of_lt_of_le ht_cur_pos ht_le) E_end
                  ha_pos ha_le ha_pow bun (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1))
                (AdaptiveBatchProtocol.iidSupply ρ))
                (fun τ₁ => ∑ q : Fin st.active.card, if (AdaptiveBatchProtocol.transcriptOut τ₁).passed q = false then (1 : ℝ) else 0) := by
            have hval : ∀ out : TransitionAttemptOut n st.active.card,
                ((st.active \ st.active.filter fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false).card : ℝ) =
                ∑ q : Fin st.active.card, if out.passed q = false then (1 : ℝ) else 0 := fun out => by
              rw [hmiss_eq out, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
            cases isFinal
            · rw [probExpect_eq_of_proto_eq (retryTreeSubProto_zero_pos_false P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf_cond ht_cur_pos (lt_of_lt_of_le ht_cur_pos ht_le))
                  (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ)),
                protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ))]
              refine Finset.sum_congr rfl fun τ₁ _ => congrArg _ ?_
              dsimp only; rw [halt_probExpect (f := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ))]
              exact hval (AdaptiveBatchProtocol.transcriptOut τ₁)
            · rw [probExpect_eq_of_proto_eq (retryTreeSubProto_zero_pos_true P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf_cond ht_cur_pos (lt_of_lt_of_le ht_cur_pos ht_le))
                  (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ)),
                protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ))]
              refine Finset.sum_congr rfl fun τ₁ _ => congrArg _ ?_
              dsimp only; rw [protoMap_probExpect_out (h := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ))]
              dsimp only; rw [probExpect_const]
              exact hval (AdaptiveBatchProtocol.transcriptOut τ₁)
          rw [hexp_eq]
          rcases hmode_or_small with hmode | ⟨hfin_t, hsmall⟩
          · have hpot := (prop_one_transition hn hcard_pos hG_pos hE P_all hrank a
              (pauliScheduleStrength H m₀ a idx) (pauliScheduleStrength H m₀ a (idx + 1))
              ha_pos ha_le ha_pow ht_cur_pos ht_le ht_nxt_le bun rfl (fun q => hP_pos (eA.symm q).1)
              hn_lt_8k hlog_cur hlog_nxt hwf.2.2.1 (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1)
              (fun q => hwf.2.2.2.2.2 (eA.symm q).1 (eA.symm q).2) hmode).2 ρ
              (fun q => hpilot (eA.symm q).1)
            have h1 := hpot.1
            have hD_eq' : chargeOf st = ∑ q : Fin st.active.card,
                excessCharge pauliEta0 a (st.zPrev (eA.symm q).1)
                  (ρ.exp_val (singleTestOp (bun.P_pos q)) * ((bun.circ (bun.grp q)).replayState ρ).exp_val (singleTestOp (bun.P_pos q))) :=
              hD_eq
            rw [← hD_eq'] at h1
            have hD_nn : 0 ≤ chargeOf st := Finset.sum_nonneg fun i hi => by
              simp [hi, excessCharge_nonneg]
            have hτ_nn : 0 ≤ (if isFinal then τ_thr else 0) := by
              split_ifs; · dsimp only [τ_thr]; positivity
              · exact le_rfl
            linarith
          · -- Small final active set `st.active.card < τ_thr`: trivial bound `≤ st.active.card ≤ τ_thr`!
            have hpt : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (oneTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1))
                (lt_of_lt_of_le ht_cur_pos ht_le) E_end ha_pos ha_le ha_pow bun (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1)),
                (∑ q : Fin st.active.card,
                  if (AdaptiveBatchProtocol.transcriptOut τ₁).passed q = false then (1 : ℝ) else 0) ≤ (st.active.card : ℝ) := fun τ₁ => by
              calc ∑ q : Fin st.active.card, (if (AdaptiveBatchProtocol.transcriptOut τ₁).passed q = false then (1 : ℝ) else 0)
                  ≤ ∑ _q : Fin st.active.card, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
                _ = (st.active.card : ℝ) := by simp
            have hD_nn : 0 ≤ chargeOf st := Finset.sum_nonneg fun i hi => by
              simp [hi, excessCharge_nonneg]
            calc probExpect _ _ ≤ probExpect _ (fun _ => (st.active.card : ℝ)) := probExpect_mono _ hpt
              _ = (st.active.card : ℝ) := probExpect_const _ _
              _ ≤ 1 / 32 * (st.active.card : ℝ) + (chargeOf st + if isFinal then τ_thr else 0) := by
                  rw [hfin_t, ite_eq_left rfl]; linarith
        · -- (b) Outgoing expected charge `≤ st.active.card * 2^{-100 E_end}`
          simp only [pow_zero, Nat.cast_one, one_mul]
          have hch_le : ∀ out : TransitionAttemptOut n st.active.card,
              chargeOf
                { active := st.active.filter fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false
                  groups := [⟨st.active.card, out.outCircuit⟩]
                  assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                  zPrev := fun i => if hi : i ∈ st.active then out.zNew (eA ⟨i, hi⟩) else st.zPrev i } ≤
              ∑ q : Fin st.active.card, excessCharge pauliEta0 a (out.zNew q)
                (b (eA.symm q).1 * (out.outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos q))) := fun out => by
            unfold chargeOf
            calc ∑ i ∈ st.active.filter _, _
                ≤ ∑ i ∈ st.active, if hi : i ∈ st.active then
                    excessCharge pauliEta0 a (out.zNew (eA ⟨i, hi⟩))
                      (b i * (out.outCircuit.replayState ρ).exp_val (singleTestOp (P_pos i))) else 0 := by
                  refine le_trans (le_of_eq ?_)
                    (Finset.sum_le_sum_of_subset_of_nonneg
                      (Finset.filter_subset (fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false) st.active)
                      (fun i _ _ => by by_cases h : i ∈ st.active <;> simp [h, excessCharge_nonneg]))
                  refine Finset.sum_congr rfl fun i hi => ?_
                  have hiA : i ∈ st.active := (Finset.mem_filter.mp hi).1
                  dsimp only
                  rw [dite_eq_left hi, dite_eq_left hiA, dite_eq_left hiA]
                  simp only [List.get_eq_getElem, List.getElem_cons_zero]
              _ = ∑ q : Fin st.active.card, _ := by
                  rw [← Finset.sum_coe_sort st.active, ← Equiv.sum_comp eA.symm]
                  refine Finset.sum_congr rfl fun q _ => by
                    have hPq : bun.P_pos q = P_pos (eA.symm q).1 := rfl
                    simp [hPq]
          have hstep_le : probExpect (AdaptiveBatchProtocol.transcriptLaw
                (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos 0 idx isFinal E_end st)
                (AdaptiveBatchProtocol.iidSupply ρ))
                (fun τ => chargeOf (AdaptiveBatchProtocol.transcriptOut τ).passedState) ≤
              probExpect (AdaptiveBatchProtocol.transcriptLaw
                (oneTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) (lt_of_lt_of_le ht_cur_pos ht_le) E_end
                  ha_pos ha_le ha_pow bun (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1))
                (AdaptiveBatchProtocol.iidSupply ρ))
                (fun τ₁ => ∑ q : Fin st.active.card, excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ₁).zNew q)
                  (b (eA.symm q).1 * ((AdaptiveBatchProtocol.transcriptOut τ₁).outCircuit.replayState ρ).exp_val (singleTestOp (bun.P_pos q)))) := by
            cases isFinal
            · rw [probExpect_eq_of_proto_eq (retryTreeSubProto_zero_pos_false P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf_cond ht_cur_pos (lt_of_lt_of_le ht_cur_pos ht_le))
                  (AdaptiveBatchProtocol.iidSupply ρ) (fun o => chargeOf o.passedState),
                protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => chargeOf o.passedState)]
              refine probExpect_mono _ fun τ₁ => ?_
              dsimp only; rw [halt_probExpect (f := fun o : RetryTreeOut n m₀ => chargeOf o.passedState)]
              exact hch_le (AdaptiveBatchProtocol.transcriptOut τ₁)
            · rw [probExpect_eq_of_proto_eq (retryTreeSubProto_zero_pos_true P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf_cond ht_cur_pos (lt_of_lt_of_le ht_cur_pos ht_le))
                  (AdaptiveBatchProtocol.iidSupply ρ) (fun o => chargeOf o.passedState),
                protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => chargeOf o.passedState)]
              refine probExpect_mono _ fun τ₁ => ?_
              dsimp only; rw [protoMap_probExpect_out (h := fun o : RetryTreeOut n m₀ => chargeOf o.passedState)]
              dsimp only; rw [probExpect_const]
              exact hch_le (AdaptiveBatchProtocol.transcriptOut τ₁)
          refine hstep_le.trans ?_
          have hswap : ∀ {α β : Type} [Fintype α] [Fintype β] (μ : ProbDistribution α) (f : α → β → ℝ),
              probExpect μ (fun x => ∑ q : β, f x q) = ∑ q : β, probExpect μ (fun x => f x q) :=
            fun μ f => by unfold probExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          rw [hswap]
          calc ∑ q : Fin st.active.card, probExpect _ _
              ≤ ∑ _q : Fin st.active.card, (2 : ℝ) ^ (-(100 * (E_end : ℝ))) := by
                refine Finset.sum_le_sum fun q _ => ?_
                exact (le_add_of_nonneg_left (probEvent_nonneg _ _)).trans (htr_charge_all q)
            _ = (st.active.card : ℝ) * (2 : ℝ) ^ (-(100 * (E_end : ℝ))) := by simp
        · -- (c) Well-formedness at `idx + 1` and `missed ⊆ st.active`
          have hwf_one : ∀ (τ₁ : AdaptiveBatchProtocol.Transcript (oneTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1))
              (lt_of_lt_of_le ht_cur_pos ht_le) E_end ha_pos ha_le ha_pow bun (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1))),
              let out := AdaptiveBatchProtocol.transcriptOut τ₁
              let targetPassed : RetryTreeState n m₀ :=
                { active := st.active.filter fun i => if hi : i ∈ st.active then out.passed (eA ⟨i, hi⟩) = true else false
                  groups := [⟨st.active.card, out.outCircuit⟩]
                  assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                  zPrev := fun i => if hi : i ∈ st.active then out.zNew (eA ⟨i, hi⟩) else st.zPrev i }
              wfState (idx + 4 ^ 0) targetPassed := by
            intro τ₁ out targetPassed
            have hof := oneTransitionProto_out_fields a (pauliScheduleStrength H m₀ a (idx + 1))
              (lt_of_lt_of_le ht_cur_pos ht_le) E_end ha_pos ha_le ha_pow bun
              (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1) τ₁
            have hout_wf : out.outCircuit.u = pauliScheduleStrength H m₀ a (idx + 1) ∧
                out.outCircuit.k = k ∧
                (st.active.card : ℝ) * (pauliScheduleStrength H m₀ a (idx + 1)) ^ 2 / (out.outCircuit.L : ℝ) ≤
                  32 * pauliZeta * (k : ℝ) ∧
                out.outCircuit.P_pos = fun q => P_pos (eA.symm q).1 :=
              ⟨hof.1, hof.2.1, hof.2.2.1 ▸ (pauliSlotCount_spec hk _).2.choose_spec.2.1, hof.2.2.2.1⟩
            exact ⟨fun g => by fin_cases g; exact hout_wf.1,
              fun g => by fin_cases g; exact hout_wf.2.1,
              fun g => by fin_cases g; exact hout_wf.2.2.1,
              fun i hi => by
                have hiA := (Finset.mem_filter.mp hi).1
                simp only [targetPassed, List.get_eq_getElem, List.getElem_cons_zero, hout_wf.2.2.2, Equiv.symm_apply_apply],
              fun i₁ h₁ i₂ h₂ _ hpos => by simpa [targetPassed] using hpos,
              fun i hi => by
                have hiA := (Finset.mem_filter.mp hi).1
                have hpass := (Finset.mem_filter.mp hi).2
                simp only [targetPassed, dite_eq_left hiA] at hpass ⊢
                exact of_decide_eq_true (by
                  have hp := hof.2.2.2.2.1 (eA ⟨i, hiA⟩)
                  simp only [Equiv.symm_apply_apply] at hp
                  rwa [← hp])⟩
          cases isFinal
          · refine forall_transcriptOut_of_proto_eq
              (retryTreeSubProto_zero_pos_false P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf_cond ht_cur_pos (lt_of_lt_of_le ht_cur_pos ht_le))
              (fun o => wfState (idx + 4 ^ 0) o.passedState ∧ o.missed ⊆ st.active) fun τ => ?_
            obtain ⟨τ₁, _, heq⟩ := protoBind_transcriptOut_exists _ _ τ
            rw [heq]; exact ⟨hwf_one τ₁, Finset.sdiff_subset⟩
          · refine forall_transcriptOut_of_proto_eq
              (retryTreeSubProto_zero_pos_true P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf_cond ht_cur_pos (lt_of_lt_of_le ht_cur_pos ht_le))
              (fun o => wfState (idx + 4 ^ 0) o.passedState ∧ o.missed ⊆ st.active) fun τ => ?_
            obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ
            rw [heq, protoMap_transcriptOut]; exact ⟨hwf_one τ₁, Finset.sdiff_subset⟩
        · -- (d) Per-position wrong vote bound when `isFinal = true` and `E_end = ν`:
          intro hfin_t hEν i
          subst hfin_t; subst hEν
          have hlast : idx + 1 = H := by have := hfin_iff.mp rfl; omega
          have hphi_eq : pauliScheduleStrength H m₀ a (idx + 1) = pauliC1 * a := by
            unfold pauliScheduleStrength; rw [ite_eq_right (by omega)]
          rw [probEvent_eq_of_proto_eq (retryTreeSubProto_zero_pos_true P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx ν st hne hwf_cond ht_cur_pos (lt_of_lt_of_le ht_cur_pos ht_le))
              (AdaptiveBatchProtocol.iidSupply ρ) (fun o => o.voteSign i = some (decide (b i < 0)))]
          simp only [pow_zero, Nat.cast_one, one_mul]
          rw [protoBind_probEvent_out (E := fun o : RetryTreeOut n m₀ => o.voteSign i = some (decide (b i < 0)))]
          by_cases hiA : i ∈ st.active
          · let q := eA ⟨i, hiA⟩
            -- Split on comparison charge `D_new q > 0` vs `D_new q = 0` + sub-Gaussian `V(ν)` reading error!
            have hcond_err : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (oneTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1))
                (lt_of_lt_of_le ht_cur_pos ht_le) ν ha_pos ha_le ha_pow bun (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1)),
                let out := AdaptiveBatchProtocol.transcriptOut τ₁
                let passedSet : Finset (Fin m₀) := st.active.filter fun i' => if hi : i' ∈ st.active then out.passed (eA ⟨i', hi⟩) = true else false
                probEvent (AdaptiveBatchProtocol.transcriptLaw
                    (protoMap (fun reads : Fin (pauliV a (2 ^ R)) → (Fin out.outCircuit.L → SlotOutcome st.active.card out.outCircuit.k) =>
                      ({ passedState :=
                          { active := passedSet
                            groups := [⟨st.active.card, out.outCircuit⟩]
                            assign := fun i' hi => ⟨⟨0, by simp⟩, eA ⟨i', (Finset.mem_filter.mp hi).1⟩⟩
                            zPrev := fun i' => if hi : i' ∈ st.active then out.zNew (eA ⟨i', hi⟩) else st.zPrev i' }
                         missed := st.active \ passedSet
                         voteSign := fun i' =>
                           if hi : i' ∈ passedSet then
                             let q' := eA ⟨i', (Finset.mem_filter.mp hi).1⟩
                             some (decide (0 ≤ out.zNew q' * ∑ s' : Fin (pauliV a (2 ^ R)), hashedYOut out.outCircuit.L (reads s') q'))
                           else none } : RetryTreeOut n m₀))
                      (protoRepeat (pauliV a (2 ^ R)) out.outCircuit.readoutProto))
                    (AdaptiveBatchProtocol.iidSupply ρ))
                  (fun τ₂ => (AdaptiveBatchProtocol.transcriptOut τ₂).voteSign i = some (decide (b i < 0))) ≤
                (if 0 < excessCharge pauliEta0 a (out.zNew q)
                    (b i * (out.outCircuit.replayState ρ).exp_val (singleTestOp (P_pos i)))
                  then (1 : ℝ) else Real.exp (-128 * (ν : ℝ))) := by
              intro τ₁ out passedSet
              by_cases hD0 : 0 < excessCharge pauliEta0 a (out.zNew q)
                  (b i * (out.outCircuit.replayState ρ).exp_val (singleTestOp (P_pos i)))
              · rw [ite_eq_left hD0]; exact probEvent_le_one _ _
              · rw [ite_eq_right hD0]
                have hDeq : excessCharge pauliEta0 a (out.zNew q)
                    (b i * (out.outCircuit.replayState ρ).exp_val (singleTestOp (P_pos i))) = 0 :=
                  le_antisymm (not_lt.mp hD0) (excessCharge_nonneg _ _ _ _)
                rw [protoMap_probEvent_out (E := fun o : RetryTreeOut n m₀ => o.voteSign i = some (decide (b i < 0)))]
                by_cases hpass : out.passed q = true
                · -- Zero-charge pass at strength `φ = c₁ a`!
                  classical
                  have hfld := oneTransitionProto_out_fields a (pauliScheduleStrength H m₀ a (idx + 1))
                    (lt_of_lt_of_le ht_cur_pos ht_le) ν ha_pos ha_le ha_pow bun
                    (fun q' => p_pos (eA.symm q').1) (fun q' => st.zPrev (eA.symm q').1) τ₁
                  have hout_u : out.outCircuit.u = pauliC1 * a := hfld.1.trans hphi_eq
                  have hout_k : out.outCircuit.k = k := hfld.2.1
                  have hout_L : out.outCircuit.L = pauliSlotCount st.active.card k (pauliC1 * a) := by
                    rw [hfld.2.2.1, hphi_eq]; rfl
                  have hout_P : out.outCircuit.P_pos q = P_pos i := by
                    rw [hfld.2.2.2.1]; dsimp only [bun, RetryTreeState.toBundle, q, eA]; rw [Equiv.symm_apply_apply]
                  have hz_ge : p_pos i / 2 ≤ |out.zNew q| := by
                    have hdetp : out.passed q = decide (p_pos i / 2 ≤ |out.zNew q|) := by
                      simpa [q] using hfld.2.2.2.2.1 q
                    rw [hdetp] at hpass; exact of_decide_eq_true hpass
                  have hsr := savedCircuit_readout_properties out.outCircuit
                    (by rw [hout_u]; unfold pauliC1; linarith)
                    (by rw [hout_u, hout_k, ← hphi_eq]; exact hlog_nxt)
                    (by rw [hout_u, hout_k, hout_L]; exact (pauliSlotCount_spec hk _).2.choose_spec.2.1) ρ
                  let P_read := AdaptiveBatchProtocol.outputLaw out.outCircuit.readoutProto (AdaptiveBatchProtocol.iidSupply ρ)
                  let μ_raw := probExpect P_read (fun traj => hashedYOut out.outCircuit.L traj q)
                  let hbar := μ_raw / (2 * (pauliC1 * a))
                  let mbar := (out.outCircuit.replayState ρ).exp_val (singleTestOp (P_pos i))
                  have hbias_hm : |hbar - mbar| ≤ (pauliC1 * a) ^ 2 := by
                    have h1 := hsr.1 q
                    rw [hout_u, PauliSavedCircuit.tests, hout_P] at h1; exact h1
                  have hrr2 := (rescaled_ratio_bias pauliEta0_pos pauliEta0_le pauliC1_pos pauliC1_le
                    ha_pos ha_le (mul_nonneg pauliC1_pos.le ha_pos.le) le_rfl).2.1
                    (b i) (p_pos i) (out.zNew q) mbar hbar (hpilot i).1 (hpilot i).2 hz_ge hbias_hm hDeq
                  have hraw_mag : (pauliC1 * a) * a / 2 ≤ |μ_raw| := by
                    have h2 : 2 * (pauliC1 * a) * hbar = μ_raw := by
                      dsimp only [hbar]; exact mul_div_cancel₀ μ_raw (by have := pauliC1_pos; positivity)
                    rw [← h2]; exact hrr2.2
                  -- Wrong vote implies `|∑ Y_s - V_ν μ_raw| ≥ V_ν |μ_raw| ≥ V_ν (φ a / 2)` → Chernoff-MGF bound `≤ exp(-128 ν)`!
                  have hp_pos : 0 < p_pos i := by linarith [(hpilot i).2, sq_pos_of_pos ha_pos]
                  have hsign_prod : 0 < (out.zNew q * μ_raw) * b i := by
                    have hz_ne : out.zNew q ≠ 0 := fun h0 => by rw [h0, abs_zero] at hz_ge; linarith
                    have hrew : (out.zNew q * μ_raw) * b i =
                        ((2 * (pauliC1 * a)) * (out.zNew q) ^ 2 / p_pos i) * (((p_pos i / out.zNew q) * hbar) * b i) := by
                      dsimp only [hbar]; field_simp [hz_ne, hp_pos.ne', pauliC1_pos.ne', ha_pos.ne']
                    rw [hrew]
                    exact mul_pos (div_pos (mul_pos (by have := pauliC1_pos; positivity) (sq_pos_of_ne_zero hz_ne)) hp_pos) hrr2.1
                  -- Apply exponential Markov (Chernoff) with `t_ch = ± (pauliC1 * a * a / 8)` on `probProdPi` of `P_read`!
                  have hVν_ge := (hpb.2.2.2.2.2.2 ν (by omega)).1
                  have hVν_pos : 0 < pauliV a ν := le_max_left 1 _
                  let μ_rep := AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a ν) out.outCircuit.readoutProto)
                    (AdaptiveBatchProtocol.iidSupply ρ)
                  have hμ_rep : μ_rep = probProdPi (fun _ : Fin (pauliV a ν) => P_read) := protoRepeat_outputLaw _ _ _
                  let θ : ℝ := (pauliC1 * a) * a / 2
                  have hθ_pos : 0 < θ := by have := pauliC1_pos; positivity
                  -- Sign of `μ_raw`: if wrong vote, `sign(μ_raw) * (∑ Y_s - V_ν μ_raw) ≤ - V_ν θ`!
                  let sgn_μ : ℝ := if 0 ≤ μ_raw then -1 else 1
                  have hsgn_abs : |sgn_μ| = 1 := by dsimp only [sgn_μ]; split_ifs <;> norm_num
                  have hwrong_imp : ∀ reads : Fin (pauliV a ν) → (Fin out.outCircuit.L → SlotOutcome st.active.card out.outCircuit.k),
                      (if hi' : i ∈ st.active.filter (fun j => if hj : j ∈ st.active then out.passed (eA ⟨j, hj⟩) = true else false)
                        then some (decide (0 ≤ out.zNew q * ∑ s' : Fin (pauliV a ν), hashedYOut out.outCircuit.L (reads s') q))
                        else none) = some (decide (b i < 0)) →
                      (pauliV a ν : ℝ) * θ ≤ sgn_μ * ∑ s' : Fin (pauliV a ν), (hashedYOut out.outCircuit.L (reads s') q - μ_raw) := by
                    intro reads hwr
                    have hi_mem : i ∈ st.active.filter (fun j => if hj : j ∈ st.active then out.passed (eA ⟨j, hj⟩) = true else false) := by
                      simp [hiA, hpass, q]
                    rw [dite_eq_left hi_mem, Option.some.injEq] at hwr
                    -- Case split on `b i < 0` vs `0 ≤ b i`: in both cases `(out.zNew q * rawSum)` has opposite sign to `(out.zNew q * μ_raw)`!
                    have hsum_opp : (∑ s' : Fin (pauliV a ν), hashedYOut out.outCircuit.L (reads s') q) * μ_raw ≤ 0 := by
                      by_cases hbi : b i < 0
                      · rw [decide_eq_true hbi, decide_eq_true_iff] at hwr
                        have hzm_neg : out.zNew q * μ_raw < 0 := by nlinarith [hsign_prod, hbi]
                        have hprod : (out.zNew q * ∑ s', hashedYOut out.outCircuit.L (reads s') q) * (out.zNew q * μ_raw) ≤ 0 :=
                          mul_nonpos_of_nonneg_of_nonpos hwr hzm_neg.le
                        have hz2_pos : 0 < (out.zNew q) ^ 2 := sq_pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hzm_neg; linarith)
                        nlinarith [show (out.zNew q * ∑ s', hashedYOut out.outCircuit.L (reads s') q) * (out.zNew q * μ_raw) =
                          (out.zNew q) ^ 2 * ((∑ s', hashedYOut out.outCircuit.L (reads s') q) * μ_raw) by ring]
                      · push Not at hbi
                        have hbi_pos : 0 < b i := lt_of_le_of_ne hbi (fun h0 => by
                          rw [← h0, mul_zero] at hsign_prod; linarith)
                        rw [decide_eq_false (not_lt.mpr hbi), decide_eq_false_iff_not, not_le] at hwr
                        have hzm_pos : 0 < out.zNew q * μ_raw := by nlinarith [hsign_prod, hbi_pos]
                        have hprod : (out.zNew q * ∑ s', hashedYOut out.outCircuit.L (reads s') q) * (out.zNew q * μ_raw) ≤ 0 :=
                          mul_nonpos_of_nonpos_of_nonneg hwr.le hzm_pos.le
                        have hz2_pos : 0 < (out.zNew q) ^ 2 := sq_pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hzm_pos; linarith)
                        nlinarith [show (out.zNew q * ∑ s', hashedYOut out.outCircuit.L (reads s') q) * (out.zNew q * μ_raw) =
                          (out.zNew q) ^ 2 * ((∑ s', hashedYOut out.outCircuit.L (reads s') q) * μ_raw) by ring]
                    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    dsimp only [sgn_μ]
                    split_ifs with hμ0
                    · have hμ_ge : θ ≤ μ_raw := by rwa [abs_of_nonneg hμ0] at hraw_mag
                      have hraw_le : ∑ s', hashedYOut out.outCircuit.L (reads s') q ≤ 0 := by
                        nlinarith [hsum_opp, hθ_pos, hμ_ge]
                      nlinarith [hμ_ge, hraw_le, show (0 : ℝ) ≤ (pauliV a ν : ℝ) by positivity]
                    · push Not at hμ0
                      have hμ_le : μ_raw ≤ -θ := by rw [abs_of_neg hμ0] at hraw_mag; dsimp only [θ]; linarith
                      have hraw_ge : 0 ≤ ∑ s', hashedYOut out.outCircuit.L (reads s') q := by
                        nlinarith [hsum_opp, hθ_pos, hμ_le]
                      nlinarith [hμ_le, hraw_ge, show (0 : ℝ) ≤ (pauliV a ν : ℝ) by positivity]
                  -- Chernoff bound with `t_ch = θ / 4 > 0` using `hsr.2.2 q (t_ch * sgn_μ)`!
                  let t_ch : ℝ := θ / 4
                  have ht_ch_pos : 0 < t_ch := by positivity
                  have hev_eq : probEvent (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a ν) out.outCircuit.readoutProto)
                        (AdaptiveBatchProtocol.iidSupply ρ))
                        (fun τ =>
                          (if hi' : i ∈ st.active.filter (fun j => if hj : j ∈ st.active then out.passed (eA ⟨j, hj⟩) = true else false)
                            then some (decide (0 ≤ out.zNew q * ∑ s' : Fin (pauliV a ν), hashedYOut out.outCircuit.L (AdaptiveBatchProtocol.transcriptOut τ s') q))
                            else none) = some (decide (b i < 0))) ≤
                      probEvent μ_rep (fun reads => (pauliV a ν : ℝ) * θ ≤ sgn_μ * ∑ s', (hashedYOut out.outCircuit.L (reads s') q - μ_raw)) := by
                    have hmap_ev : probEvent (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a ν) out.outCircuit.readoutProto)
                          (AdaptiveBatchProtocol.iidSupply ρ))
                          (fun τ =>
                            (if hi' : i ∈ st.active.filter (fun j => if hj : j ∈ st.active then out.passed (eA ⟨j, hj⟩) = true else false)
                              then some (decide (0 ≤ out.zNew q * ∑ s' : Fin (pauliV a ν), hashedYOut out.outCircuit.L (AdaptiveBatchProtocol.transcriptOut τ s') q))
                              else none) = some (decide (b i < 0))) =
                        probEvent μ_rep (fun reads =>
                          (if hi' : i ∈ st.active.filter (fun j => if hj : j ∈ st.active then out.passed (eA ⟨j, hj⟩) = true else false)
                            then some (decide (0 ≤ out.zNew q * ∑ s' : Fin (pauliV a ν), hashedYOut out.outCircuit.L (reads s') q))
                            else none) = some (decide (b i < 0))) := by
                      dsimp only [μ_rep]
                      exact probEvent_transcript_eq_output (protoRepeat (pauliV a ν) out.outCircuit.readoutProto)
                        (AdaptiveBatchProtocol.iidSupply ρ)
                        (fun reads : Fin (pauliV a ν) → (Fin out.outCircuit.L → SlotOutcome st.active.card out.outCircuit.k) =>
                          (if hi' : i ∈ st.active.filter (fun j => if hj : j ∈ st.active then out.passed (eA ⟨j, hj⟩) = true else false)
                            then some (decide (0 ≤ out.zNew q * ∑ s' : Fin (pauliV a ν), hashedYOut out.outCircuit.L (reads s') q))
                            else none) = some (decide (b i < 0)))
                    rw [hmap_ev]
                    exact probEvent_mono μ_rep hwrong_imp
                  have hmarkov : probEvent μ_rep (fun reads => (pauliV a ν : ℝ) * θ ≤ sgn_μ * ∑ s', (hashedYOut out.outCircuit.L (reads s') q - μ_raw)) ≤
                      Real.exp (-t_ch * ((pauliV a ν : ℝ) * θ)) *
                        probExpect μ_rep (fun reads => Real.exp (t_ch * (sgn_μ * ∑ s', (hashedYOut out.outCircuit.L (reads s') q - μ_raw)))) := by
                    have hpt_m : ∀ reads : Fin (pauliV a ν) → (Fin out.outCircuit.L → SlotOutcome st.active.card out.outCircuit.k),
                        (if (pauliV a ν : ℝ) * θ ≤ sgn_μ * ∑ s', (hashedYOut out.outCircuit.L (reads s') q - μ_raw) then (1 : ℝ) else 0) ≤
                        Real.exp (-t_ch * ((pauliV a ν : ℝ) * θ)) *
                          Real.exp (t_ch * (sgn_μ * ∑ s', (hashedYOut out.outCircuit.L (reads s') q - μ_raw))) := fun reads => by
                      split_ifs with hcond
                      · rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [ht_ch_pos, hcond])
                      · positivity
                    rw [probEvent_eq_expect, ← probExpect_smul]
                    exact probExpect_mono μ_rep hpt_m
                  have hmgf_prod : probExpect μ_rep (fun reads => Real.exp (t_ch * (sgn_μ * ∑ s', (hashedYOut out.outCircuit.L (reads s') q - μ_raw)))) ≤
                      Real.exp ((pauliV a ν : ℝ) * (2 * t_ch ^ 2)) := by
                    rw [hμ_rep]
                    have hexp_prod : ∀ reads : Fin (pauliV a ν) → (Fin out.outCircuit.L → SlotOutcome st.active.card out.outCircuit.k),
                        Real.exp (t_ch * (sgn_μ * ∑ s' : Fin (pauliV a ν), (hashedYOut out.outCircuit.L (reads s') q - μ_raw))) =
                        ∏ s' : Fin (pauliV a ν), Real.exp ((t_ch * sgn_μ) * (hashedYOut out.outCircuit.L (reads s') q - μ_raw)) := fun reads => by
                      rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum]
                      congr 1; refine Finset.sum_congr rfl fun s' _ => by ring
                    simp_rw [hexp_prod]
                    -- Factor expectation of product over `probProdPi`
                    have hfac : probExpect (probProdPi (fun _ : Fin (pauliV a ν) => P_read))
                          (fun reads => ∏ s' : Fin (pauliV a ν), Real.exp ((t_ch * sgn_μ) * (hashedYOut out.outCircuit.L (reads s') q - μ_raw))) =
                        ∏ _s' : Fin (pauliV a ν), probExpect P_read (fun traj => Real.exp ((t_ch * sgn_μ) * (hashedYOut out.outCircuit.L traj q - μ_raw))) := by
                      unfold probExpect
                      simp_rw [probProdPi_apply, ← Finset.prod_mul_distrib]
                      exact (Fintype.prod_sum (fun _ traj => (P_read traj : ℝ) * Real.exp ((t_ch * sgn_μ) * (hashedYOut out.outCircuit.L traj q - μ_raw)))).symm
                    rw [hfac]
                    calc ∏ _s' : Fin (pauliV a ν),
                          probExpect P_read (fun traj => Real.exp ((t_ch * sgn_μ) * (hashedYOut out.outCircuit.L traj q - μ_raw)))
                        ≤ ∏ _s' : Fin (pauliV a ν), Real.exp (4 * (t_ch * sgn_μ) ^ 2 / 2) := by
                          rw [Finset.prod_const, Finset.prod_const]
                          exact pow_le_pow_left₀ (probExpect_nonneg _ fun _ => (Real.exp_pos _).le)
                            (hsr.2.2 q (t_ch * sgn_μ)) _
                      _ = Real.exp ((pauliV a ν : ℝ) * (2 * t_ch ^ 2)) := by
                          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
                          congr 1
                          have hs2 : sgn_μ ^ 2 = 1 := by rw [← sq_abs, hsgn_abs]; norm_num
                          rw [mul_pow, hs2]; ring
                  calc probEvent _ _ ≤ Real.exp (-t_ch * ((pauliV a ν : ℝ) * θ)) * Real.exp ((pauliV a ν : ℝ) * (2 * t_ch ^ 2)) :=
                        hev_eq.trans (hmarkov.trans (mul_le_mul_of_nonneg_left hmgf_prod (Real.exp_pos _).le))
                    _ = Real.exp (-(pauliV a ν : ℝ) * θ ^ 2 / 8) := by
                        rw [← Real.exp_add]; congr 1; dsimp only [t_ch]; ring
                    _ ≤ Real.exp (-128 * (ν : ℝ)) := by
                        refine Real.exp_le_exp.mpr ?_
                        have hθ2 : θ ^ 2 = ((pauliC1 * a) * a) ^ 2 / 4 := by dsimp only [θ]; ring
                        have hmul := mul_le_mul_of_nonneg_right hVν_ge (show 0 ≤ ((pauliC1 * a) * a) ^ 2 by positivity)
                        rw [div_mul_cancel₀ _ (by have := pauliC1_pos; positivity)] at hmul
                        rw [hθ2]; linarith
                · -- Did not pass → `voteSign i = none ≠ some _` → probability `0 ≤ exp(-128 ν)`!
                  have hnot : i ∉ st.active.filter (fun j => if hj : j ∈ st.active then out.passed (eA ⟨j, hj⟩) = true else false) := by
                    simp [hiA, hpass, q]
                  have hzero : probEvent (AdaptiveBatchProtocol.transcriptLaw
                      (protoRepeat (pauliV a ν) out.outCircuit.readoutProto) (AdaptiveBatchProtocol.iidSupply ρ))
                      (fun τ₂ => (if hi' : i ∈ passedSet then
                        some (decide (0 ≤ out.zNew (eA ⟨i, (Finset.mem_filter.mp hi').1⟩) *
                          ∑ s' : Fin (pauliV a ν), hashedYOut out.outCircuit.L (AdaptiveBatchProtocol.transcriptOut τ₂ s') (eA ⟨i, (Finset.mem_filter.mp hi').1⟩)))
                        else none) = some (decide (b i < 0))) = 0 := by
                    refine Finset.sum_eq_zero fun τ₂ hτ₂ => ?_
                    exfalso; have hm := (Finset.mem_filter.mp hτ₂).2
                    dsimp only [passedSet] at hm; rw [dite_eq_right hnot] at hm; cases hm
                  rw [hzero]; positivity
            refine (probExpect_mono _ hcond_err).trans ?_
            -- Bound `E[if D_new > 0 then 1 else exp(-128 ν)] ≤ Pr[D_new > 0] + exp(-128 ν) ≤ 2 exp(-128 ν) + exp(-128 ν) ≤ (2 ν + 1) exp(-128 ν)`!
            have hpt_add : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (oneTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1))
                (lt_of_lt_of_le ht_cur_pos ht_le) ν ha_pos ha_le ha_pow bun (fun q' => p_pos (eA.symm q').1) (fun q' => st.zPrev (eA.symm q').1)),
                (if 0 < excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ₁).zNew q)
                  (b i * ((AdaptiveBatchProtocol.transcriptOut τ₁).outCircuit.replayState ρ).exp_val (singleTestOp (P_pos i)))
                then (1 : ℝ) else Real.exp (-128 * (ν : ℝ))) ≤
                (if 0 < excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ₁).zNew q)
                  (b i * ((AdaptiveBatchProtocol.transcriptOut τ₁).outCircuit.replayState ρ).exp_val (singleTestOp (P_pos i)))
                then (1 : ℝ) else 0) + Real.exp (-128 * (ν : ℝ)) := fun τ₁ => by
              split_ifs <;> linarith [Real.exp_pos (-128 * (ν : ℝ))]
            refine (probExpect_mono _ hpt_add).trans ?_
            rw [probExpect_add, probExpect_const, ← probEvent_eq_expect]
            -- `Pr[D_new > 0] ≤ 2 exp(-128 ν)` from `bell_comparison_charge_tail` at `x = 1`!
            have hD_tail : probEvent (AdaptiveBatchProtocol.transcriptLaw
                  (oneTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) (lt_of_lt_of_le ht_cur_pos ht_le)
                    ν ha_pos ha_le ha_pow bun (fun q' => p_pos (eA.symm q').1) (fun q' => st.zPrev (eA.symm q').1))
                  (AdaptiveBatchProtocol.iidSupply ρ))
                (fun τ₁ => 0 < excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ₁).zNew q)
                  (b i * ((AdaptiveBatchProtocol.transcriptOut τ₁).outCircuit.replayState ρ).exp_val (singleTestOp (P_pos i)))) ≤
                2 * Real.exp (-128 * (ν : ℝ)) := by
              unfold oneTransitionProto; dsimp only
              rw [protoBind_probEvent_out (E := fun o : TransitionAttemptOut n st.active.card =>
                0 < excessCharge pauliEta0 a (o.zNew q) (b i * (o.outCircuit.replayState ρ).exp_val (singleTestOp (P_pos i))))]
              refine (probExpect_mono _ fun τ₁ => ?_).trans_eq (probExpect_const _ _)
              let C_out := oneTransitionBuildCircuit a (pauliScheduleStrength H m₀ a (idx + 1))
                (lt_of_lt_of_le ht_cur_pos ht_le) ha_pos ha_le ha_pow bun
                (fun q' => p_pos (eA.symm q').1) (fun q' => st.zPrev (eA.symm q').1) (AdaptiveBatchProtocol.transcriptOut τ₁)
              rw [protoMap_probEvent_out (E := fun o : TransitionAttemptOut n st.active.card =>
                    0 < excessCharge pauliEta0 a (o.zNew q) (b i * (o.outCircuit.replayState ρ).exp_val (singleTestOp (P_pos i)))),
                  probEvent_transcript_eq_output (P := protoRepeat (pauliV a ν) C_out.bellCompareProto)
                    (E := fun xs : Fin (pauliV a ν) → (Fin n → Qubit × Qubit) =>
                      0 < excessCharge pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ r' : Fin (pauliV a ν),
                        bellPauliSign (bun.P_pos q) (xs r') / 4) (b i * (C_out.replayState ρ).exp_val (singleTestOp (P_pos i)))),
                  protoRepeat_outputLaw]
              have hsw : probProdPi (fun _ : Fin (pauliV a ν) =>
                    AdaptiveBatchProtocol.outputLaw C_out.bellCompareProto (AdaptiveBatchProtocol.iidSupply ρ)) =
                  probProdPi (fun _ : Fin (pauliV a ν) => (bellPOVM n).measure (ρ ⊗ᴹ C_out.replayState ρ)) := by
                refine congrArg probProdPi (funext fun _ => ?_)
                rw [PauliSavedCircuit.bellCompareProto_outputLaw, bellPOVM_measure_swap]
              rw [hsw]
              have hsub : probEvent (probProdPi fun _ : Fin (pauliV a ν) => (bellPOVM n).measure (ρ ⊗ᴹ C_out.replayState ρ))
                    (fun xs => 0 < excessCharge pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ t' : Fin (pauliV a ν),
                      bellPauliSign (bun.P_pos q) (xs t') / 4) (b i * (C_out.replayState ρ).exp_val (singleTestOp (P_pos i)))) ≤
                  probEvent (probProdPi fun _ : Fin (pauliV a ν) => (bellPOVM n).measure (ρ ⊗ᴹ C_out.replayState ρ))
                    (fun xs => 1 * pauliEta0 * a ^ 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ t' : Fin (pauliV a ν),
                      bellPauliSign (bun.P_pos q) (xs t') / 4 - b i * (C_out.replayState ρ).exp_val (singleTestOp (P_pos i))|) := by
                refine probEvent_mono _ fun xs hpos => ?_
                by_contra hlt
                push Not at hlt
                have hden : 0 < pauliEta0 ^ 2 * a ^ 4 := by have := pauliEta0_pos; positivity
                have hsq : (((pauliV a ν : ℝ)⁻¹ * ∑ t', bellPauliSign (bun.P_pos q) (xs t') / 4) -
                    b i * (C_out.replayState ρ).exp_val (singleTestOp (P_pos i))) ^ 2 < pauliEta0 ^ 2 * a ^ 4 := by
                  have h1 : |((pauliV a ν : ℝ)⁻¹ * ∑ t', bellPauliSign (bun.P_pos q) (xs t') / 4) -
                      b i * (C_out.replayState ρ).exp_val (singleTestOp (P_pos i))| < pauliEta0 * a ^ 2 := by linarith
                  have h2 := sq_lt_sq' (by
                    linarith [abs_nonneg (((pauliV a ν : ℝ)⁻¹ * ∑ t', bellPauliSign (bun.P_pos q) (xs t') / 4) -
                      b i * (C_out.replayState ρ).exp_val (singleTestOp (P_pos i))),
                      show (0 : ℝ) < pauliEta0 * a ^ 2 by have := pauliEta0_pos; positivity]) h1
                  rw [sq_abs] at h2; nlinarith
                have hdiv : (((pauliV a ν : ℝ)⁻¹ * ∑ t', bellPauliSign (bun.P_pos q) (xs t') / 4) -
                    b i * (C_out.replayState ρ).exp_val (singleTestOp (P_pos i))) ^ 2 / (pauliEta0 ^ 2 * a ^ 4) < 1 :=
                  (div_lt_one hden).mpr hsq
                unfold excessCharge at hpos
                rw [max_eq_left (by linarith)] at hpos
                exact lt_irrefl 0 hpos
              have hPq : bun.P_pos q = P_pos i := by
                dsimp only [bun, RetryTreeState.toBundle, q, eA]; rw [Equiv.symm_apply_apply]
              have htail1 := (bell_comparison_charge_tail ρ (C_out.replayState ρ) (P_pos i) pauliEta0_pos pauliC1_pos pauliC1_le
                ha_pos (by omega) (le_max_left 1 _) (hpb.2.2.2.2.2.2 ν (by omega)).1).2.1 1 zero_le_one
              rw [hPq] at hsub ⊢
              exact (hsub.trans htail1).trans_eq (by simp only [one_pow, mul_one])
            have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast (show 1 ≤ ν by omega)
            nlinarith [hD_tail, Real.exp_pos (-128 * (ν : ℝ))]
          · -- `i ∉ st.active` → `voteSign i = none` → prob `0`!
            have h0 : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (oneTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1))
                (lt_of_lt_of_le ht_cur_pos ht_le) ν ha_pos ha_le ha_pow bun (fun q => p_pos (eA.symm q).1) (fun q => st.zPrev (eA.symm q).1)),
                let out := AdaptiveBatchProtocol.transcriptOut τ₁
                let passedSet : Finset (Fin m₀) := st.active.filter fun i' => if hi : i' ∈ st.active then out.passed (eA ⟨i', hi⟩) = true else false
                probEvent (AdaptiveBatchProtocol.transcriptLaw
                    (protoMap (fun reads : Fin (pauliV a (2 ^ R)) → (Fin out.outCircuit.L → SlotOutcome st.active.card out.outCircuit.k) =>
                      ({ passedState :=
                          { active := passedSet
                            groups := [⟨st.active.card, out.outCircuit⟩]
                            assign := fun i' hi => ⟨⟨0, by simp⟩, eA ⟨i', (Finset.mem_filter.mp hi).1⟩⟩
                            zPrev := fun i' => if hi : i' ∈ st.active then out.zNew (eA ⟨i', hi⟩) else st.zPrev i' }
                         missed := st.active \ passedSet
                         voteSign := fun i' =>
                           if hi : i' ∈ passedSet then
                             let q' := eA ⟨i', (Finset.mem_filter.mp hi).1⟩
                             some (decide (0 ≤ out.zNew q' * ∑ s' : Fin (pauliV a (2 ^ R)), hashedYOut out.outCircuit.L (reads s') q'))
                           else none } : RetryTreeOut n m₀))
                      (protoRepeat (pauliV a (2 ^ R)) out.outCircuit.readoutProto))
                    (AdaptiveBatchProtocol.iidSupply ρ))
                  (fun τ₂ => (AdaptiveBatchProtocol.transcriptOut τ₂).voteSign i = some (decide (b i < 0))) = 0 := fun τ₁ => by
              dsimp only
              rw [protoMap_probEvent_out (E := fun o : RetryTreeOut n m₀ => o.voteSign i = some (decide (b i < 0)))]
              have hnot : i ∉ st.active.filter (fun i' => if hi : i' ∈ st.active then (AdaptiveBatchProtocol.transcriptOut τ₁).passed (eA ⟨i', hi⟩) = true else false) :=
                fun hm => hiA (Finset.mem_filter.mp hm).1
              refine Finset.sum_eq_zero fun τ₂ hτ₂ => ?_
              exfalso; have hm := (Finset.mem_filter.mp hτ₂).2
              dsimp only at hm; rw [dite_eq_right hnot] at hm; cases hm
            refine (probExpect_mono _ fun τ₁ => (h0 τ₁).le).trans ?_
            rw [probExpect_const]
            positivity
      · -- Empty active set (`st.active = ∅`): trivial `0 ≤ ...`!
        have hemp : st.active = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hsub0_eq := retryTreeSubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx isFinal E_end st hne
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [probExpect_eq_of_proto_eq hsub0_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ))]
          simp only [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add, pow_zero, Nat.cast_one,
            one_mul, AdaptiveBatchProtocol.transcriptLaw, AdaptiveBatchProtocol.transcriptOut, probExpect,
            ProbDistribution.constant, Finset.sum_empty, chargeOf, Finset.sum_const_zero]
          split_ifs
          · dsimp only [τ_thr]; positivity
          · exact le_rfl
        · rw [probExpect_eq_of_proto_eq hsub0_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => chargeOf o.passedState)]
          simp only [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, pow_zero, Nat.cast_one,
            AdaptiveBatchProtocol.transcriptLaw, AdaptiveBatchProtocol.transcriptOut, probExpect,
            ProbDistribution.constant, Finset.sum_empty, chargeOf, Finset.sum_const_zero, zero_mul]
          exact le_rfl
        · refine forall_transcriptOut_of_proto_eq hsub0_eq (fun o => wfState (idx + 4 ^ 0) o.passedState ∧ o.missed ⊆ st.active) (fun _ => ?_)
          exact ⟨⟨fun g => Fin.elim0 g, fun g => Fin.elim0 g, fun g => Fin.elim0 g,
            fun _ h => False.elim (Finset.notMem_empty _ h),
            fun _ h => False.elim (Finset.notMem_empty _ h),
            fun _ h => False.elim (Finset.notMem_empty _ h)⟩, Finset.empty_subset _⟩
        · intro _ _ i
          rw [probEvent_eq_of_proto_eq hsub0_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => o.voteSign i = some (decide (b i < 0)))]
          simp only [AdaptiveBatchProtocol.transcriptLaw, AdaptiveBatchProtocol.transcriptOut, probEvent,
            ProbDistribution.constant]
          simp; positivity
    | succ r ih =>
      -- 4-quarter inductive step via opaque-`sub` `retryTreeQuarter_bounds` + `retryTreeFourQuarters_bounds`!
      intro idx isFinal E_end st hidx_le hfin_iff hE hwf
      have hwf_restrict : ∀ qIdx (cs : RetryTreeState n m₀) (S : Finset (Fin m₀)) (hsub : S ⊆ cs.active),
          wfState qIdx cs → wfState qIdx (cs.restrict S hsub) ∧ chargeOf (cs.restrict S hsub) ≤ chargeOf cs := by
        intro qIdx cs S hsub hqwf
        refine ⟨⟨hqwf.1, hqwf.2.1, hqwf.2.2.1,
          fun i hi => hqwf.2.2.2.1 i (hsub hi),
          fun i₁ h₁ i₂ h₂ hg hp => hqwf.2.2.2.2.1 i₁ (hsub h₁) i₂ (hsub h₂) hg hp,
          fun i hi => hqwf.2.2.2.2.2 i (hsub hi)⟩, ?_⟩
        unfold chargeOf RetryTreeState.restrict
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by
          by_cases h : i ∈ cs.active <;> simp [h, excessCharge_nonneg]) |>.trans_eq' ?_
        refine Finset.sum_congr rfl fun i hi => by simp [hi, hsub hi]
      have hwf_merge : ∀ idx' (st₁ st₂ : RetryTreeState n m₀),
          wfState idx' st₁ → wfState idx' st₂ →
          wfState idx' (st₁.merge st₂) ∧ chargeOf (st₁.merge st₂) ≤ chargeOf st₁ + chargeOf st₂ := by
        intro idx' st₁ st₂ hw₁ hw₂
        have hget_left : ∀ (j : ℕ) (hj : j < st₁.groups.length) (hj' : j < (st₁.groups ++ st₂.groups).length),
            (st₁.groups ++ st₂.groups).get ⟨j, hj'⟩ = st₁.groups.get ⟨j, hj⟩ := fun j hj hj' => by
          simp only [List.get_eq_getElem, List.getElem_append_left hj]
        have hget_right : ∀ (j : ℕ) (hj : j < st₂.groups.length) (hj' : st₁.groups.length + j < (st₁.groups ++ st₂.groups).length),
            (st₁.groups ++ st₂.groups).get ⟨st₁.groups.length + j, hj'⟩ = st₂.groups.get ⟨j, hj⟩ := fun j hj hj' => by
          simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
        have hP_cast_val : ∀ {g₁ g₂ : Σ m, PauliSavedCircuit n m} (heq : g₁ = g₂) (x : Fin g₁.1) (y : Fin g₂.1),
            x.val = y.val → g₂.2.P_pos y = g₁.2.P_pos x := fun heq x y hv => by
          cases heq; congr 1; exact Fin.ext hv.symm
        have hval_cast : ∀ {α : Type} {f : α → ℕ} {a b : α} (h : a = b) (x : Fin (f a)),
            (h ▸ x).val = x.val := fun h x => by cases h; rfl
        have hval_cast_fin : ∀ {a b : ℕ} (h : a = b) (x : Fin a),
            (h ▸ x).val = x.val := fun h x => by cases h; rfl
        refine ⟨⟨fun g => by
          by_cases hg : g.val < st₁.groups.length
          · exact (congrArg (fun x => x.2.u) (hget_left g.val hg g.isLt)).trans (hw₁.1 ⟨g.val, hg⟩)
          · have hge : st₁.groups.length ≤ g.val := Nat.le_of_not_lt hg
            have hj : g.val - st₁.groups.length < st₂.groups.length := by
              have := g.isLt; change g.val < (st₁.groups ++ st₂.groups).length at this
              rw [List.length_append] at this; omega
            have hg_eq : (st₁.groups ++ st₂.groups).get g = st₂.groups.get ⟨g.val - st₁.groups.length, hj⟩ := by
              have h1 := hget_right (g.val - st₁.groups.length) hj (by rw [List.length_append]; omega)
              have hfin : (⟨st₁.groups.length + (g.val - st₁.groups.length), by rw [List.length_append]; omega⟩ :
                  Fin (st₁.groups ++ st₂.groups).length) = g := Fin.ext (by dsimp only; omega)
              rwa [hfin] at h1
            exact (congrArg (fun x => x.2.u) hg_eq).trans (hw₂.1 ⟨g.val - st₁.groups.length, hj⟩),
          fun g => by
          by_cases hg : g.val < st₁.groups.length
          · exact (congrArg (fun x => x.2.k) (hget_left g.val hg g.isLt)).trans (hw₁.2.1 ⟨g.val, hg⟩)
          · have hge : st₁.groups.length ≤ g.val := Nat.le_of_not_lt hg
            have hj : g.val - st₁.groups.length < st₂.groups.length := by
              have := g.isLt; change g.val < (st₁.groups ++ st₂.groups).length at this
              rw [List.length_append] at this; omega
            have hg_eq : (st₁.groups ++ st₂.groups).get g = st₂.groups.get ⟨g.val - st₁.groups.length, hj⟩ := by
              have h1 := hget_right (g.val - st₁.groups.length) hj (by rw [List.length_append]; omega)
              have hfin : (⟨st₁.groups.length + (g.val - st₁.groups.length), by rw [List.length_append]; omega⟩ :
                  Fin (st₁.groups ++ st₂.groups).length) = g := Fin.ext (by dsimp only; omega)
              rwa [hfin] at h1
            exact (congrArg (fun x => x.2.k) hg_eq).trans (hw₂.2.1 ⟨g.val - st₁.groups.length, hj⟩),
          fun g => by
          by_cases hg : g.val < st₁.groups.length
          · have h1 : (st₁.groups ++ st₂.groups).get g = st₁.groups.get ⟨g.val, hg⟩ :=
              hget_left g.val hg g.isLt
            dsimp only [RetryTreeState.merge]; rw [h1]; exact hw₁.2.2.1 ⟨g.val, hg⟩
          · have hge : st₁.groups.length ≤ g.val := Nat.le_of_not_lt hg
            have hj : g.val - st₁.groups.length < st₂.groups.length := by
              have := g.isLt; change g.val < (st₁.groups ++ st₂.groups).length at this
              rw [List.length_append] at this; omega
            have hg_eq : (st₁.groups ++ st₂.groups).get g = st₂.groups.get ⟨g.val - st₁.groups.length, hj⟩ := by
              have h1 := hget_right (g.val - st₁.groups.length) hj (by rw [List.length_append]; omega)
              have hfin : (⟨st₁.groups.length + (g.val - st₁.groups.length), by rw [List.length_append]; omega⟩ :
                  Fin (st₁.groups ++ st₂.groups).length) = g := Fin.ext (by dsimp only; omega)
              rwa [hfin] at h1
            dsimp only [RetryTreeState.merge]; rw [hg_eq]; exact hw₂.2.2.1 ⟨g.val - st₁.groups.length, hj⟩,
          fun i hi => by
            by_cases h1 : i ∈ st₁.active
            · have hv := RetryTreeState.merge_assign_left_val st₁ st₂ i h1 hi
              have hget : ((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hi).1) = st₁.groups.get (st₁.assign i h1).1 := by
                simp only [RetryTreeState.merge, dite_eq_left h1]
                exact hget_left (st₁.assign i h1).1.val (st₁.assign i h1).1.isLt
                  (by rw [List.length_append]; exact Nat.lt_add_right _ (st₁.assign i h1).1.isLt)
              exact (hP_cast_val hget.symm (st₁.assign i h1).2 ((st₁.merge st₂).assign i hi).2 hv.symm).trans (hw₁.2.2.2.1 i h1)
            · have h2 : i ∈ st₂.active := (Finset.mem_union.mp hi).resolve_left h1
              have hv := RetryTreeState.merge_assign_right_val st₁ st₂ i h1 h2 hi
              have hget : ((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hi).1) = st₂.groups.get (st₂.assign i h2).1 := by
                simp only [RetryTreeState.merge, dite_eq_right h1]
                exact hget_right (st₂.assign i h2).1.val (st₂.assign i h2).1.isLt
                  (by rw [List.length_append]; exact Nat.add_lt_add_left (st₂.assign i h2).1.isLt _)
              exact (hP_cast_val hget.symm (st₂.assign i h2).2 ((st₁.merge st₂).assign i hi).2 hv.symm).trans (hw₂.2.2.2.1 i h2),
          fun i₁ h₁ i₂ h₂ hg hp => by
            have hval_eq : ((st₁.merge st₂).assign i₁ h₁).2.val = ((st₁.merge st₂).assign i₂ h₂).2.val := by
              have := congrArg Fin.val hp
              rwa [hval_cast (f := fun idx : Fin (st₁.merge st₂).groups.length => ((st₁.merge st₂).groups.get idx).1) hg] at this
            by_cases ha : i₁ ∈ st₁.active <;> by_cases hb : i₂ ∈ st₁.active
            · have hg' : (st₁.assign i₁ ha).1 = (st₁.assign i₂ hb).1 := Fin.ext (by
                have := congrArg Fin.val hg; simpa [RetryTreeState.merge, dite_eq_left ha, dite_eq_left hb] using this)
              have hv1 := RetryTreeState.merge_assign_left_val st₁ st₂ i₁ ha h₁
              have hv2 := RetryTreeState.merge_assign_left_val st₁ st₂ i₂ hb h₂
              exact hw₁.2.2.2.2.1 i₁ ha i₂ hb hg' (Fin.ext (by
                rw [hval_cast (f := fun idx : Fin st₁.groups.length => (st₁.groups.get idx).1) hg', ← hv1, hval_eq, hv2]))
            · exfalso
              have := congrArg Fin.val hg
              simp only [RetryTreeState.merge, dite_eq_left ha, dite_eq_right hb] at this
              have := (st₁.assign i₁ ha).1.isLt; omega
            · exfalso
              have := congrArg Fin.val hg
              simp only [RetryTreeState.merge, dite_eq_right ha, dite_eq_left hb] at this
              have := (st₁.assign i₂ hb).1.isLt; omega
            · have h1b : i₁ ∈ st₂.active := (Finset.mem_union.mp h₁).resolve_left ha
              have h2b : i₂ ∈ st₂.active := (Finset.mem_union.mp h₂).resolve_left hb
              have hg' : (st₂.assign i₁ h1b).1 = (st₂.assign i₂ h2b).1 := Fin.ext (by
                have := congrArg Fin.val hg; simp only [RetryTreeState.merge, dite_eq_right ha, dite_eq_right hb] at this; omega)
              have hv1 := RetryTreeState.merge_assign_right_val st₁ st₂ i₁ ha h1b h₁
              have hv2 := RetryTreeState.merge_assign_right_val st₁ st₂ i₂ hb h2b h₂
              exact hw₂.2.2.2.2.1 i₁ h1b i₂ h2b hg' (Fin.ext (by
                rw [hval_cast (f := fun idx : Fin st₂.groups.length => (st₂.groups.get idx).1) hg', ← hv1, hval_eq, hv2])),
          fun i hi => by
            dsimp only [RetryTreeState.merge]; split_ifs with h1
            · exact hw₁.2.2.2.2.2 i h1
            · exact hw₂.2.2.2.2.2 i ((Finset.mem_union.mp hi).resolve_left h1)⟩, ?_⟩
        unfold chargeOf
        have h1_eq : ∑ i ∈ st₁.active, (if hi : i ∈ (st₁.merge st₂).active then
            excessCharge pauliEta0 a ((st₁.merge st₂).zPrev i)
              (b i * (((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hi).1).2.replayState ρ).exp_val (singleTestOp (P_pos i)))
            else 0) = chargeOf st₁ := by
          unfold chargeOf; refine Finset.sum_congr rfl fun i hi => by
            have hmem : i ∈ (st₁.merge st₂).active := Finset.mem_union_left _ hi
            simp only [dite_eq_left hi, dite_eq_left hmem]
            have hget := hget_left (st₁.assign i hi).1.val (st₁.assign i hi).1.isLt
              (by rw [List.length_append]; exact Nat.lt_add_right _ (st₁.assign i hi).1.isLt)
            have hrep : (((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hmem).1).2.replayState ρ) =
                (st₁.groups.get (st₁.assign i hi).1).2.replayState ρ := by
              have hasg : ((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hmem).1) = st₁.groups.get (st₁.assign i hi).1 := by
                simp [RetryTreeState.merge, dite_eq_left hi]
              exact congrArg (fun g => g.2.replayState ρ) hasg
            have hz : (st₁.merge st₂).zPrev i = st₁.zPrev i := by simp [RetryTreeState.merge, ite_eq_left hi]
            rw [hrep, hz]
        have h2_le : ∑ i ∈ st₂.active \ st₁.active, (if hi : i ∈ (st₁.merge st₂).active then
            excessCharge pauliEta0 a ((st₁.merge st₂).zPrev i)
              (b i * (((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hi).1).2.replayState ρ).exp_val (singleTestOp (P_pos i)))
            else 0) ≤ chargeOf st₂ := by
          unfold chargeOf
          refine le_trans (le_of_eq ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := st₂.active) (t := st₁.active)) (fun i _ _ => by
              by_cases h : i ∈ st₂.active <;> simp [h, excessCharge_nonneg]))
          refine Finset.sum_congr rfl fun i hi => by
            have hi2 := (Finset.mem_sdiff.mp hi).1
            have hi1 := (Finset.mem_sdiff.mp hi).2
            have hmem : i ∈ (st₁.merge st₂).active := Finset.mem_union_right _ hi2
            simp only [dite_eq_left hi2, dite_eq_left hmem]
            have hrep : (((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hmem).1).2.replayState ρ) =
                (st₂.groups.get (st₂.assign i hi2).1).2.replayState ρ := by
              have hasg : ((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hmem).1) = st₂.groups.get (st₂.assign i hi2).1 := by
                simp [RetryTreeState.merge, dite_eq_right hi1]
              exact congrArg (fun g => g.2.replayState ρ) hasg
            have hz : (st₁.merge st₂).zPrev i = st₂.zPrev i := by simp [RetryTreeState.merge, ite_eq_right hi1]
            rw [hrep, hz]
        have hdisj : ∑ i ∈ (st₁.merge st₂).active,
            (if hi : i ∈ (st₁.merge st₂).active then
              excessCharge pauliEta0 a ((st₁.merge st₂).zPrev i)
                (b i * (((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hi).1).2.replayState ρ).exp_val (singleTestOp (P_pos i)))
            else 0) =
            (∑ i ∈ st₁.active, if hi : i ∈ (st₁.merge st₂).active then
              excessCharge pauliEta0 a ((st₁.merge st₂).zPrev i)
                (b i * (((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hi).1).2.replayState ρ).exp_val (singleTestOp (P_pos i)))
            else 0) +
            (∑ i ∈ st₂.active \ st₁.active, if hi : i ∈ (st₁.merge st₂).active then
              excessCharge pauliEta0 a ((st₁.merge st₂).zPrev i)
                (b i * (((st₁.merge st₂).groups.get ((st₁.merge st₂).assign i hi).1).2.replayState ρ).exp_val (singleTestOp (P_pos i)))
            else 0) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]; rfl
        rw [hdisj, h1_eq]; linarith [h2_le]
      let sub_r := retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r
      let wrongPred : RetryTreeOut n m₀ → Fin m₀ → Prop := fun o i => o.voteSign i = some (decide (b i < 0))
      have hτ_nn : 0 ≤ τ_thr := by dsimp only [τ_thr]; positivity
      have hwLeaf_nn : 0 ≤ (2 * (ν : ℝ) + 1) * Real.exp (-128 * (ν : ℝ)) := by positivity
      have hcharge_empty : ∀ cs : RetryTreeState n m₀, cs.active = ∅ → chargeOf cs = 0 := fun cs he => by
        simp [chargeOf, he]
      have hcharge_nn : ∀ cs : RetryTreeState n m₀, 0 ≤ chargeOf cs := fun cs =>
        Finset.sum_nonneg fun i _ => by by_cases h : i ∈ cs.active <;> simp [h, excessCharge_nonneg]
      have hwf_empty : ∀ idx' zPrev, wfState idx' ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), zPrev⟩ :=
        fun _ _ => ⟨fun g => Fin.elim0 g, fun g => Fin.elim0 g, fun g => Fin.elim0 g,
          fun _ h => False.elim (Finset.notMem_empty _ h),
          fun _ h => False.elim (Finset.notMem_empty _ h),
          fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      have hq_all := retryTreeQuarter_bounds sub_r ρ wfState chargeOf wrongPred H r ν τ_thr
        ((2 * (ν : ℝ) + 1) * Real.exp (-128 * (ν : ℝ))) hτ_nn hwLeaf_nn hcharge_empty hwf_empty
        (fun o i hnone hwr => by dsimp only [wrongPred] at hwr; rw [hnone] at hwr; cases hwr)
        (fun o₁ o₂ i hwr => by
          dsimp only [wrongPred] at hwr ⊢
          cases hv : o₁.voteSign i with
          | none => right; exact ⟨by simp, by simpa [hv] using hwr⟩
          | some v => left; simpa [hv] using hwr)
        hwf_restrict hwf_merge (retryTreeSubProto_active_subset P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r) ih
      have h4 := retryTreeFourQuarters_bounds (retryTreeQuarter sub_r) ρ wfState chargeOf wrongPred H r ν τ_thr
        ((2 * (ν : ℝ) + 1) * Real.exp (-128 * (ν : ℝ))) hτ_nn hwLeaf_nn hcharge_nn
        (fun _ _ _ h => by simp [wrongPred, h])
        (retryTreeQuarter_active_subset sub_r (retryTreeSubProto_active_subset P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r))
        hq_all idx isFinal E_end st hidx_le hfin_iff hE hwf
      have hsucc_eq := retryTreeSubProto_succ P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end st
      exact ⟨by rw [probExpect_eq_of_proto_eq hsucc_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ))]; exact h4.1,
        by rw [probExpect_eq_of_proto_eq hsucc_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => chargeOf o.passedState)]; exact h4.2.1,
        forall_transcriptOut_of_proto_eq hsucc_eq (fun o => wfState (idx + 4 ^ (r + 1)) o.passedState ∧ o.missed ⊆ st.active) h4.2.2.1,
        fun hf hEν i => by
          rw [probEvent_eq_of_proto_eq hsucc_eq (AdaptiveBatchProtocol.iidSupply ρ) (fun o => wrongPred o i)]
          exact h4.2.2.2 hf hEν i⟩
  -- Combine cold start (`C₀`) + `hind R 0 true ν initSt`!
  let C₀ := coldStartCircuit P_pos H a hH1 hm₀ ha_pos k hk
  have hC₀_tail : ∀ i : Fin m₀,
      let μV := AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ)
      let z₀ := fun (xs : Fin (pauliV a ν) → (Fin n → Qubit × Qubit)) =>
        (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (xs s') / 4
      let D₀ := fun xs => excessCharge pauliEta0 a (z₀ xs) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)))
      probEvent μV (fun xs => 0 < D₀ xs) + probExpect μV D₀ ≤ (2 : ℝ) ^ (-(100 * (ν : ℝ))) := by
    intro i μV z₀ D₀
    have hμV : μV = probProdPi (fun _ : Fin (pauliV a ν) => (bellPOVM n).measure (ρ ⊗ᴹ C₀.replayState ρ)) := by
      dsimp only [μV]; rw [protoRepeat_outputLaw]
      refine congrArg probProdPi (funext fun _ => ?_)
      rw [C₀.bellCompareProto_outputLaw, bellPOVM_measure_swap]
    rw [hμV]
    exact (bell_comparison_charge_tail ρ (C₀.replayState ρ) (P_pos i) pauliEta0_pos pauliC1_pos pauliC1_le
      ha_pos (by omega) (le_max_left 1 _) (hpb.2.2.2.2.2.2 ν (by omega)).1).2.2
  -- Cold-start zero-charge implies pass (`|z₀ i| ≥ p_pos i / 2`)!
  have hcold_pass : ∀ (i : Fin m₀) (z_val : ℝ),
      excessCharge pauliEta0 a z_val (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) = 0 →
      p_pos i / 2 ≤ |z_val| := by
    intro i z_val hD0
    have hz_err := abs_sub_le_of_excessCharge (z := z_val)
      (target := b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) pauliEta0_pos ha_pos
    rw [hD0, add_zero, Real.sqrt_one, mul_one] at hz_err
    have hbias : |(C₀.replayState ρ).exp_val (singleTestOp (P_pos i)) - b i| ≤ 2 * pauliC1 ^ 2 * |b i| :=
      coldStartCircuit_replay_bias P_pos H a hH1 hm₀ ha_pos k hk ρ i
    have hb_ge : a ≤ |b i| := by
      have hp1 := (hpilot i).1; have hp2 := (hpilot i).2
      have h1 : b i ^ 2 ≥ p_pos i - pauliEta0 * a ^ 2 := by linarith [(abs_sub_le_iff.mp hp1).1]
      have h2 : a ^ 2 ≤ (b i) ^ 2 := by unfold pauliEta0 at h1; nlinarith [sq_pos_of_pos ha_pos]
      nlinarith [sq_abs (b i), abs_nonneg (b i), ha_pos]
    have hbm_ge : (1 - 2 * pauliC1 ^ 2) * (b i) ^ 2 ≤ |b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))| := by
      rw [abs_mul]
      have h1 : |b i| - 2 * pauliC1 ^ 2 * |b i| ≤ |(C₀.replayState ρ).exp_val (singleTestOp (P_pos i))| := by
        have := abs_sub_abs_le_abs_sub (b i) ((C₀.replayState ρ).exp_val (singleTestOp (P_pos i)))
        rw [abs_sub_comm] at this
        linarith
      calc (1 - 2 * pauliC1 ^ 2) * (b i) ^ 2 = |b i| * (|b i| - 2 * pauliC1 ^ 2 * |b i|) := by rw [← sq_abs (b i)]; ring
        _ ≤ |b i| * |(C₀.replayState ρ).exp_val (singleTestOp (P_pos i))| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hp_le : p_pos i ≤ (b i) ^ 2 + pauliEta0 * a ^ 2 := by linarith [(abs_sub_le_iff.mp (hpilot i).1).1]
    have htri : |b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))| - |z_val| ≤
        |z_val - b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) z_val
    have ha2_le_b2 : a ^ 2 ≤ (b i) ^ 2 := by nlinarith [sq_abs (b i), hb_ge, ha_pos]
    have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
    have hb2_nn : 0 ≤ (b i) ^ 2 := sq_nonneg (b i)
    have hbm_num : (3 / 4 : ℝ) * (b i) ^ 2 ≤ |b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))| := by
      have hc1 : (2 : ℝ) * pauliC1 ^ 2 ≤ 1 / 4 := by unfold pauliC1; norm_num
      nlinarith
    have hpe_num : pauliEta0 * a ^ 2 ≤ (1 / 8 : ℝ) * (b i) ^ 2 := by
      have he0 : pauliEta0 ≤ 1 / 8 := by unfold pauliEta0; norm_num
      nlinarith
    linarith
  have hwf_init : ∀ bellOuts : Fin (pauliV a ν) → (Fin n → Qubit × Qubit),
      let z₀ : Fin m₀ → ℝ := fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4
      wfState 0 ⟨Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|, [⟨m₀, C₀⟩], fun i _ => ⟨⟨0, by simp⟩, i⟩, z₀⟩ := by
    intro bellOuts z₀
    have hH0 : 0 < H := by omega
    refine ⟨fun g => by fin_cases g; simp [C₀, coldStartCircuit, pauliScheduleStrength, hH0],
      fun g => by fin_cases g; rfl,
      fun g => by
        rcases g with ⟨gv, hgv⟩
        have hg0 : gv = 0 := by simpa using hgv
        subst hg0
        have h1 := (pauliSlotCount_spec (m := m₀) hk (pauliStartStrength H m₀ a)).2.choose_spec.2.1
        simpa [C₀, coldStartCircuit, pauliScheduleStrength, hH0, List.get_eq_getElem, List.getElem_cons_zero] using h1,
      fun i _ => rfl,
      fun _ _ _ _ _ hp => by simpa using hp,
      fun i hi => (Finset.mem_filter.mp hi).2⟩
  have hprot_round : prot = protoBind (protoRepeat (pauliV a ν) C₀.bellCompareProto) (fun bellOuts =>
      let z₀ : Fin m₀ → ℝ := fun i =>
        (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4
      let initPassed : Finset (Fin m₀) := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
      let initMissed : Finset (Fin m₀) := Finset.univ \ initPassed
      let initSt : RetryTreeState n m₀ :=
        { active := initPassed
          groups := [⟨m₀, C₀⟩]
          assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
          zPrev := z₀ }
      protoMap (fun o =>
        { passedState := o.passedState
          missed := initMissed ∪ o.missed
          voteSign := o.voteSign })
        (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos R 0 true ν initSt)) := rfl
  refine ⟨?_, ?_⟩
  · -- Full round expected misses `≤ Q^{-2} * m₀`
    rw [probExpect_eq_of_proto_eq hprot_round (AdaptiveBatchProtocol.iidSupply ρ) (fun o => (o.missed.card : ℝ)),
      protoBind_probExpect_out (g := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ))]
    have hinner : ∀ bellOuts : Fin (pauliV a ν) → (Fin n → Qubit × Qubit),
        let z₀ : Fin m₀ → ℝ := fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4
        let initPassed : Finset (Fin m₀) := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
        let initMissed : Finset (Fin m₀) := Finset.univ \ initPassed
        let initSt : RetryTreeState n m₀ := ⟨initPassed, [⟨m₀, C₀⟩], fun i _ => ⟨⟨0, by simp⟩, i⟩, z₀⟩
        probExpect (AdaptiveBatchProtocol.transcriptLaw
            (protoMap (fun o : RetryTreeOut n m₀ =>
              ({ passedState := o.passedState, missed := initMissed ∪ o.missed, voteSign := o.voteSign } : RetryTreeOut n m₀))
              (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos R 0 true ν initSt))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ₂ => ((AdaptiveBatchProtocol.transcriptOut τ₂).missed.card : ℝ)) ≤
        (∑ i : Fin m₀, if 0 < excessCharge pauliEta0 a (z₀ i) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) then (1 : ℝ) else 0) +
        retryMissCoeff ν * (m₀ : ℝ) +
        (ν : ℝ) * ((∑ i : Fin m₀, excessCharge pauliEta0 a (z₀ i) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)))) + τ_thr) := by
      intro bellOuts z₀ initPassed initMissed initSt
      rw [protoMap_probExpect_out (h := fun o : RetryTreeOut n m₀ => (o.missed.card : ℝ))]
      have hR_eq : 0 + 4 ^ R = H := by dsimp only [H, ν]; rw [zero_add, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hihR := (hind R 0 true ν initSt hR_eq.le (by simp [hR_eq]) (by omega) (hwf_init bellOuts)).1
      have hpt : ∀ τ₂ : AdaptiveBatchProtocol.Transcript (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos R 0 true ν initSt),
          ((((Finset.univ \ initSt.active) ∪ (AdaptiveBatchProtocol.transcriptOut τ₂).missed).card : ℕ) : ℝ) ≤
          ((Finset.univ \ initSt.active).card : ℝ) + ((AdaptiveBatchProtocol.transcriptOut τ₂).missed.card : ℝ) := fun τ₂ => by
        exact_mod_cast Finset.card_union_le _ _
      refine (probExpect_mono _ hpt).trans ?_
      rw [probExpect_add, probExpect_const]
      have hm0_le : ((Finset.univ \ initSt.active).card : ℝ) ≤
          ∑ i : Fin m₀, if 0 < excessCharge pauliEta0 a (z₀ i) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) then (1 : ℝ) else 0 := by
        have hsub : Finset.univ \ initSt.active ⊆ Finset.univ.filter fun i : Fin m₀ =>
            0 < excessCharge pauliEta0 a (z₀ i) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) := by
          intro i hi
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hc; push Not at hc
          have hD0 := le_antisymm hc (excessCharge_nonneg _ _ _ _)
          have hp := hcold_pass i (z₀ i) hD0
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        have hc := Finset.card_le_card hsub
        have hcr : ((Finset.univ \ initSt.active).card : ℝ) ≤
            ((Finset.univ.filter fun i : Fin m₀ =>
              0 < excessCharge pauliEta0 a (z₀ i) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)))).card : ℝ) := by
          exact_mod_cast hc
        rw [Finset.card_filter, Nat.cast_sum] at hcr
        exact hcr.trans_eq (Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp)
      have hact_le : (initSt.active.card : ℝ) ≤ (m₀ : ℝ) := by
        exact_mod_cast (Finset.card_le_univ initSt.active).trans_eq (Fintype.card_fin m₀)
      have hchg_le : chargeOf initSt ≤
          ∑ i : Fin m₀, excessCharge pauliEta0 a (z₀ i) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) := by
        unfold chargeOf
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => by simp [dite_eq_left hi, initSt]))
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ initSt.active)
            (fun _ _ _ => excessCharge_nonneg _ _ _ _))
      have hrm_nn : 0 ≤ retryMissCoeff ν := by unfold retryMissCoeff; positivity
      have hν_nn : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
      simp only [↓reduceIte] at hihR
      dsimp only [ν] at *
      nlinarith [hihR, hm0_le, hact_le, hchg_le, hrm_nn, hν_nn]
    refine (probExpect_mono _ fun τ₀ => hinner (AdaptiveBatchProtocol.transcriptOut τ₀)).trans ?_
    simp only [mul_add, probExpect_add, probExpect_const, probExpect_smul]
    have hmap_sum : ∀ f : (Fin (pauliV a ν) → (Fin n → Qubit × Qubit)) → Fin m₀ → ℝ,
        probExpect (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ₀ => ∑ i : Fin m₀, f (AdaptiveBatchProtocol.transcriptOut τ₀) i) =
        ∑ i : Fin m₀, probExpect (AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun xs => f xs i) := fun f => by
      have h1 : probExpect (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ₀ => ∑ i : Fin m₀, f (AdaptiveBatchProtocol.transcriptOut τ₀) i) =
          ∑ i : Fin m₀, probExpect (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₀ => f (AdaptiveBatchProtocol.transcriptOut τ₀) i) := by
        unfold probExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => probExpect_transcript_eq_output _ _ (fun xs => f xs i)
    rw [hmap_sum (f := fun xs i => if 0 < excessCharge pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν),
            bellPauliSign (P_pos i) (xs s') / 4) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))) then (1 : ℝ) else 0),
        hmap_sum (f := fun xs i => excessCharge pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν),
            bellPauliSign (P_pos i) (xs s') / 4) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))))]
    let μ₀ := AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a ν) C₀.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ)
    let D₀_fn : (Fin (pauliV a ν) → (Fin n → Qubit × Qubit)) → Fin m₀ → ℝ := fun xs i =>
      excessCharge pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (xs s') / 4)
        (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i)))
    have hsum_tail : ∑ i : Fin m₀, probExpect μ₀ (fun xs => if 0 < D₀_fn xs i then (1 : ℝ) else 0) +
        (ν : ℝ) * ∑ i : Fin m₀, probExpect μ₀ (fun xs => D₀_fn xs i) ≤
        (1 + (ν : ℝ)) * (m₀ : ℝ) * (2 : ℝ) ^ (-(100 * (ν : ℝ))) := by
      have h1 : ∑ i : Fin m₀, probEvent μ₀ (fun xs => 0 < D₀_fn xs i) ≤
          (m₀ : ℝ) * (2 : ℝ) ^ (-(100 * (ν : ℝ))) := by
        calc ∑ i : Fin m₀, probEvent μ₀ (fun xs => 0 < D₀_fn xs i) ≤ ∑ _i : Fin m₀, (2 : ℝ) ^ (-(100 * (ν : ℝ))) :=
              Finset.sum_le_sum fun i _ => by linarith [hC₀_tail i, probExpect_nonneg μ₀ (fun xs => excessCharge_nonneg pauliEta0 a ((pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (xs s') / 4) (b i * (C₀.replayState ρ).exp_val (singleTestOp (P_pos i))))]
          _ = (m₀ : ℝ) * (2 : ℝ) ^ (-(100 * (ν : ℝ))) := by simp
      have h2 : ∑ i : Fin m₀, probExpect μ₀ (fun xs => D₀_fn xs i) ≤
          (m₀ : ℝ) * (2 : ℝ) ^ (-(100 * (ν : ℝ))) := by
        calc ∑ i : Fin m₀, probExpect μ₀ (fun xs => D₀_fn xs i) ≤ ∑ _i : Fin m₀, (2 : ℝ) ^ (-(100 * (ν : ℝ))) :=
              Finset.sum_le_sum fun i _ => by linarith [hC₀_tail i, probEvent_nonneg μ₀ (fun xs => 0 < D₀_fn xs i)]
          _ = (m₀ : ℝ) * (2 : ℝ) ^ (-(100 * (ν : ℝ))) := by simp
      simp_rw [← probEvent_eq_expect]
      nlinarith [h1, h2, show (0 : ℝ) ≤ (ν : ℝ) by positivity]
    have hfrac := retry_round_miss_frac_le hν4
    have hpow1 : (2 : ℝ) ^ (-(100 * (ν : ℝ))) = (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by
      rw [← Real.rpow_intCast]; congr 1; push_cast; ring
    rw [hpow1] at hsum_tail
    have hm₀_nn : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
    dsimp only [τ_thr, H]
    nlinarith [hsum_tail, hfrac, hm₀_nn]
  · -- Per-position wrong vote probability `≤ Q^{-100}`
    intro i
    rw [probEvent_eq_of_proto_eq hprot_round (AdaptiveBatchProtocol.iidSupply ρ) (fun o => o.voteSign i = some (decide (b i < 0))),
      protoBind_probEvent_out (E := fun o : RetryTreeOut n m₀ => o.voteSign i = some (decide (b i < 0)))]
    refine (probExpect_mono _ fun τ₀ => ?_).trans_eq (probExpect_const _ _)
    dsimp only
    rw [protoMap_probEvent_out (E := fun o : RetryTreeOut n m₀ => o.voteSign i = some (decide (b i < 0)))]
    have hR_eq : 0 + 4 ^ R = H := by dsimp only [H, ν]; rw [zero_add, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hwr := (hind R 0 true ν _ hR_eq.le (by simp [hR_eq]) (by omega) (hwf_init (AdaptiveBatchProtocol.transcriptOut τ₀))).2.2.2 rfl rfl i
    have hle_Q := (single_label_wrong_vote_le_Q_neg_100 (show 1 ≤ ν by omega)).2
    have hpow : (2 : ℝ) ^ (-(100 * (ν : ℝ))) = (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by
      rw [← Real.rpow_intCast]; congr 1; push_cast; ring
    have h1 : (ν : ℝ) * ((2 * (ν : ℝ) + 1) * Real.exp (-128 * (ν : ℝ))) ≤ (2 : ℝ) ^ (-(100 * (ν : ℤ))) := by
      -- Since `ν * (2 ν + 1) * exp(-128 ν) ≤ 3 ν^2 exp(-128 ν) ≤ 6 ν exp(-128 ν)?` Wait: for `ν ≥ 4`,
      -- `ν (2 ν + 1) ≤ 3 ν^2 ≤ 2^(2 ν)`, while `exp(-128 ν) = (exp(-128))^ν ≤ (2^(-184))^ν`, so `3 ν^2 exp(-128 ν) ≤ 2^(-182 ν) ≤ 2^(-100 ν)`!
      have he128 : (2 : ℝ) ^ 180 ≤ Real.exp 128 := by
        have hln2 : Real.log 2 < 7 / 10 := log_two_lt_seven_tenths
        have h1 : (180 : ℝ) * Real.log 2 < 128 := by linarith
        calc (2 : ℝ) ^ 180 = Real.exp ((180 : ℝ) * Real.log 2) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
          _ ≤ Real.exp 128 := Real.exp_le_exp.mpr h1.le
      have hν2 : (ν : ℝ) * (2 * (ν : ℝ) + 1) ≤ (2 : ℝ) ^ (3 * ν) := by
        have hnat : ν * (2 * ν + 1) ≤ 2 ^ (3 * ν) := by
          have h1 : ν < 2 ^ ν := Nat.lt_two_pow_self
          have h2 : 2 * ν + 1 ≤ 2 ^ (2 * ν) := by
            have : 2 ^ (2 * ν) = 2 ^ ν * 2 ^ ν := by rw [two_mul, pow_add]
            have h16 : 4 ≤ 2 ^ ν := le_trans hν4 h1.le
            nlinarith
          calc ν * (2 * ν + 1) ≤ 2 ^ ν * 2 ^ (2 * ν) := Nat.mul_le_mul h1.le h2
            _ = 2 ^ (3 * ν) := by rw [← pow_add, show ν + 2 * ν = 3 * ν by omega]
        exact_mod_cast hnat
      have hexp_ν : Real.exp (-128 * (ν : ℝ)) ≤ (2 : ℝ) ^ (-(180 * (ν : ℤ))) := by
        rw [show -128 * (ν : ℝ) = (ν : ℝ) * (-128) by ring, Real.exp_nat_mul, Real.exp_neg]
        have hinv : (Real.exp 128)⁻¹ ≤ ((2 : ℝ) ^ 180)⁻¹ := inv_anti₀ (by positivity) he128
        calc ((Real.exp 128)⁻¹) ^ ν ≤ (((2 : ℝ) ^ 180)⁻¹) ^ ν := pow_le_pow_left₀ (by positivity) hinv ν
          _ = (2 : ℝ) ^ (-(180 * (ν : ℤ))) := by
              rw [inv_pow, ← pow_mul, ← zpow_natCast, ← _root_.zpow_neg]; congr 1
      calc (ν : ℝ) * ((2 * (ν : ℝ) + 1) * Real.exp (-128 * (ν : ℝ)))
          = ((ν : ℝ) * (2 * (ν : ℝ) + 1)) * Real.exp (-128 * (ν : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (3 * ν) * (2 : ℝ) ^ (-(180 * (ν : ℤ))) :=
            mul_le_mul hν2 hexp_ν (Real.exp_pos _).le (by positivity)
        _ = (2 : ℝ) ^ ((3 * (ν : ℤ)) + -(180 * (ν : ℤ))) := by
            rw [← zpow_natCast (2 : ℝ) (3 * ν), ← zpow_add₀ (by norm_num)]; congr 1
        _ ≤ (2 : ℝ) ^ (-(100 * (ν : ℤ))) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact hwr.trans h1

/-- Adaptive `T`-round weighted-voting loop on `M₀_act` screened labels (`sec_pauli_core.tex:237–278`),
    accumulating `(voted, voteSign)` over `T` rounds of `pauliRoundProto`! -/
def pauliVotingLoopProto {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool) :
    (tLeft : ℕ) → (voteCounts : Fin (max 2 L) → ℕ) →
      AdaptiveBatchProtocol (QubitVec n) (Fin tLeft → Fin L → Option Bool) 2
  | 0, _ => .halt Fin.elim0
  | tLeft + 1, voteCounts =>
      let M₀ := max 2 L
      let ν := 2 ^ R
      let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (ν : ℤ)))
      let w : Fin M₀ → ℝ := fun i => Q_inv2 ^ (voteCounts i)
      let r_cnt : Fin M₀ → ℕ := fun i =>
        if hi : i.val < L then
          if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0
        else 0
      let m₀ := ∑ i : Fin M₀, r_cnt i
      if hm₀ : 1 ≤ m₀ then
        let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
        let p_pos : Fin m₀ → ℝ := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else 1
        protoBind (pauliRoundProto P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos) fun roundOut =>
          -- Each active label uses its first position's vote (all positions of label `l` share Bell comparisons)
          let roundVote : Fin L → Option Bool := fun l =>
            if hl : l.val < M₀ then
              let i : Fin M₀ := ⟨l.val, hl⟩
              if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
              else none
            else none
          let nextCounts : Fin M₀ → ℕ := fun i =>
            voteCounts i +
              if (if hi : i.val < L then
                    if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                  else true) then 1 else 0
          protoMap (fun rest => Fin.cons roundVote rest)
            (pauliVotingLoopProto labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask tLeft nextCounts)
      else
        .halt (fun _ _ => none)

lemma pauliVotingLoopProto_succ_pos {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ)
    (hm₀ : 1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0) :
    let M₀ := max 2 L
    let ν := 2 ^ R
    let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (ν : ℤ)))
    let w : Fin M₀ → ℝ := fun i => Q_inv2 ^ (voteCounts i)
    let r_cnt : Fin M₀ → ℕ := fun i =>
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0
      else 0
    let m₀ := ∑ i : Fin M₀, r_cnt i
    let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
      Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
    let P_pos : Fin m₀ → PauliString n := fun q =>
      let i := (ePos.symm q).1
      if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
    let p_pos : Fin m₀ → ℝ := fun q =>
      let i := (ePos.symm q).1
      if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else 1
    pauliVotingLoopProto labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask (tLeft + 1) voteCounts =
      protoBind (pauliRoundProto P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos) fun roundOut =>
        let roundVote : Fin L → Option Bool := fun l =>
          if hl : l.val < M₀ then
            let i : Fin M₀ := ⟨l.val, hl⟩
            if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
            else none
          else none
        let nextCounts : Fin M₀ → ℕ := fun i =>
          voteCounts i +
            if (if hi : i.val < L then
                  if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                else true) then 1 else 0
        protoMap (fun rest => Fin.cons roundVote rest)
          (pauliVotingLoopProto labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask tLeft nextCounts) := by
  dsimp only [pauliVotingLoopProto]; exact dite_eq_left hm₀

lemma pauliVotingLoopProto_succ_neg {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ)
    (hm₀ : ¬ (1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0)) :
    pauliVotingLoopProto labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask (tLeft + 1) voteCounts =
      .halt (fun _ _ => none) := by
  dsimp only [pauliVotingLoopProto]; exact dite_eq_right hm₀

/-- **One full ideal Pauli run (`pauliRunProto`, Proposition E.3, `sec_pauli_core.tex:14–38, 233–279`):**
    Deduplicates `P : Fin M → PauliString n` (answering `pauliId n` as `1`), runs direct readings
    if `M₀ ≤ a⁻²`, or Bell pilot + `T = 16 J / ν` weighted-voting rounds of `pauliRoundProto`
    if `M₀ > a⁻²`, returning an estimate in `Fin M → ℝ` with batch size `B ≤ 2`! -/
def pauliRunProto {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) :
    AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
  -- Step 1: Canonical deduplicated non-identity label list `labels : Fin L → PauliString n`
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let eL := labelSet.pauliLabelOrder
  let labels : Fin L → PauliString n := fun l => (eL.symm l).1
  let d := (pauliCommMatrix P).rank / 2
  -- Canonical accuracy parameter `a = 2^(-aExp) ≤ min(ε/4, 1/8)` (so `a > ε/16` and `a⁻¹^2 ≥ 64`)
  let eps_eff := min ε (1 / 2)
  have heps0 : 0 < eps_eff := lt_min hε0 (by norm_num)
  have heps1 : eps_eff < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ max 2 L by omega) d heps0 heps1)
  let M₀ := max 2 L
  let a := prm.a
  let J := prm.J
  let R := prm.hExp
  let ν := prm.ν
  let T := 16 * J / ν
  let mapBack : (Fin L → ℝ) → (Fin M → ℝ) := fun est i =>
    if hId : P i = pauliId n then 1
    else
      have hmem : P i ∈ labelSet := Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
      est (eL ⟨P i, hmem⟩)
  if hsmall : (M₀ : ℝ) ≤ a⁻¹ ^ 2 then
    -- Direct single-copy Pauli measurement branch (`B = 1 ≤ 2`)
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    protoMap (fun res : Fin L → Fin K_dir → Qubit =>
      mapBack fun l => (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res l s' = 0 then (1 : ℝ) else -1)
      (protoSeq L fun l => protoRepeat K_dir (pauliDirectStep (labels l)))
  else
    -- Large-list branch (`M₀ > a⁻² ≥ 64` → `4 ≤ n` automatically!)
    if hcond : 4 ≤ n ∧ 2 ≤ R then
      let k := (pauli_countsketch_width_le_two_n hcond.1).choose_spec.choose
      have hk : 1 ≤ k := (pauli_countsketch_width_le_two_n hcond.1).choose_spec.choose_spec.2.1
      have ha_pos : 0 < a := prm.ha_pos
      have ha_le : a ≤ 1 / 8 := le_trans prm.ha_le (by linarith [min_le_right ε (1 / 2 : ℝ)])
      have ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
      let V_J := pauliV a J
      protoBind (protoRepeat V_J (bellPilotStep n)) fun pilotOuts =>
        let p_pilot : Fin L → ℝ := fun l =>
          (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (labels l) (pilotOuts s') / 4
        let activeMask : Fin L → Bool := fun l => decide (2 * a ^ 2 ≤ p_pilot l)
        protoMap (fun roundVotes : Fin T → Fin L → Option Bool =>
          mapBack fun l =>
            if activeMask l = false then 0
            else
              let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
              let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
              let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
              sgn * (a * (Int.floor (2 * Real.sqrt (p_pilot l) / a) : ℝ)))
          (pauliVotingLoopProto labels R hcond.2 a ha_pos ha_le ha_pow k hk p_pilot activeMask T (fun _ : Fin (max 2 L) => 0))
    else
      .halt (fun _ => 0)

end RetryTreeAndRun

section PauliRunProof

/-- Rank of deduplicated non-identity label matrix is at most rank of original `pauliCommMatrix P`. -/
lemma pauliCommMatrix_labels_rank_le {n M L : ℕ}
    (P : Fin M → PauliString n) (labels : Fin L → PauliString n)
    (hsub : ∀ l : Fin L, ∃ i : Fin M, labels l = P i) :
    (pauliCommMatrix labels).rank ≤ (pauliCommMatrix P).rank := by
  let idx : Fin L → Fin M := fun l => Classical.choose (hsub l)
  have hidx : ∀ l : Fin L, labels l = P (idx l) := fun l => Classical.choose_spec (hsub l)
  -- `pauliCommMatrix labels = A * pauliCommMatrix P * Aᵀ` where `A l i = if i = idx l then 1 else 0`
  let A : Matrix (Fin L) (Fin M) (ZMod 2) := Matrix.of fun l i => if i = idx l then 1 else 0
  have hfac : pauliCommMatrix labels = A * (pauliCommMatrix P * Aᵀ) := by
    ext l₁ l₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply]
    rw [Finset.sum_eq_single (idx l₁)]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (idx l₂)]
      · simp [pauliCommMatrix, hidx]
      · intro i₂ _ hne; simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro i₁ _ hne; simp [hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [hfac]
  exact (Matrix.rank_mul_le_right A _).trans (Matrix.rank_mul_le_left _ Aᵀ)

set_option maxHeartbeats 800000 in
/-- Abstract 4-quarter chaining synchronization lemma (opaque `Q`, zero `whnf` blowup). -/
lemma retryTreeFourQuarters_sync {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (i₁ i₂ : Fin m₀)
    (hQ : ∀ (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (cs : RetryTreeState n m₀),
      (i₁ ∈ cs.active ↔ i₂ ∈ cs.active) →
      ∀ τ : AdaptiveBatchProtocol.Transcript (Q qIdx qFin qE cs),
        let o := AdaptiveBatchProtocol.transcriptOut τ
        (i₁ ∈ o.passedState.active ↔ i₂ ∈ o.passedState.active) ∧
        (i₁ ∈ o.missed ↔ i₂ ∈ o.missed) ∧
        (qFin = true → ((o.voteSign i₁).isSome ↔ i₁ ∈ o.passedState.active)) ∧
        (o.passedState.active ∪ o.missed = cs.active))
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀)
    (hact : i₁ ∈ st.active ↔ i₂ ∈ st.active)
    (τ : AdaptiveBatchProtocol.Transcript (
      protoBind (Q idx false (2 ^ (r + 1)) st) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        ({ passedState := o3.passedState
           missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
           voteSign := o3.voteSign } : RetryTreeOut n m₀))
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))) :
    let out := AdaptiveBatchProtocol.transcriptOut τ
    (i₁ ∈ out.passedState.active ↔ i₂ ∈ out.passedState.active) ∧
    (i₁ ∈ out.missed ↔ i₂ ∈ out.missed) ∧
    (isFinal = true → ((out.voteSign i₁).isSome ↔ i₁ ∈ out.passedState.active)) ∧
    (out.passedState.active ∪ out.missed = st.active) := by
  obtain ⟨τ₀, r0, heq0⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨τ₁, r1, heq1⟩ := protoBind_transcriptOut_exists _ _ r0
  obtain ⟨τ₂, r2, heq2⟩ := protoBind_transcriptOut_exists _ _ r1
  obtain ⟨τ₃, heq3⟩ := protoMap_transcriptOut_exists _ _ r2
  rw [heq0, heq1, heq2, heq3]
  obtain ⟨hp0, hm0, _, hu0⟩ := hQ idx false (2 ^ (r + 1)) st hact τ₀
  obtain ⟨hp1, hm1, _, hu1⟩ := hQ (idx + 4 ^ r) false (2 ^ (r + 1)) _ hp0 τ₁
  obtain ⟨hp2, hm2, _, hu2⟩ := hQ (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) _ hp1 τ₂
  obtain ⟨hp3, hm3, hv3, hu3⟩ := hQ (idx + 3 * 4 ^ r) isFinal E_end _ hp2 τ₃
  refine ⟨hp3, by simp [Finset.mem_union, hm0, hm1, hm2, hm3], hv3, ?_⟩
  ext x; simp only [Finset.mem_union]
  have hx3 := congrArg (x ∈ ·) hu3
  have hx2 := congrArg (x ∈ ·) hu2
  have hx1 := congrArg (x ∈ ·) hu1
  have hx0 := congrArg (x ∈ ·) hu0
  simp only [Finset.mem_union, eq_iff_iff] at hx0 hx1 hx2 hx3
  constructor
  · rintro (h | (((h0 | h1) | h2) | h3))
    · exact hx0.mp (Or.inl (hx1.mp (Or.inl (hx2.mp (Or.inl (hx3.mp (Or.inl h)))))))
    · exact hx0.mp (Or.inr h0)
    · exact hx0.mp (Or.inl (hx1.mp (Or.inr h1)))
    · exact hx0.mp (Or.inl (hx1.mp (Or.inl (hx2.mp (Or.inr h2)))))
    · exact hx0.mp (Or.inl (hx1.mp (Or.inl (hx2.mp (Or.inl (hx3.mp (Or.inr h3)))))))
  · intro h
    rcases hx0.mpr h with hp0' | hm0'
    · rcases hx1.mpr hp0' with hp1' | hm1'
      · rcases hx2.mpr hp1' with hp2' | hm2'
        · rcases hx3.mpr hp2' with hp3' | hm3'
          · exact Or.inl hp3'
          · exact Or.inr (Or.inr hm3')
        · exact Or.inr (Or.inl (Or.inr hm2'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr hm1')))
    · exact Or.inr (Or.inl (Or.inl (Or.inl hm0')))

set_option maxHeartbeats 800000 in
/-- Synchronization of positions carrying identical `(P_pos, p_pos)` across `pauliRoundProto`:
    whenever `P_pos i₁ = P_pos i₂` and `p_pos i₁ = p_pos i₂`, both positions are simultaneously
    in `missed` (or neither is), and `voteSign i₁` is `some _` iff `voteSign i₂` is `some _`. -/
lemma retryTreeSubProto_sync {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    {i₁ i₂ : Fin m₀} (hP : P_pos i₁ = P_pos i₂) (hp : p_pos i₁ = p_pos i₂) :
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (st : RetryTreeState n m₀),
      (i₁ ∈ st.active ↔ i₂ ∈ st.active) →
      ∀ τ : AdaptiveBatchProtocol.Transcript (retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end st),
        let out := AdaptiveBatchProtocol.transcriptOut τ
        (i₁ ∈ out.passedState.active ↔ i₂ ∈ out.passedState.active) ∧
        (i₁ ∈ out.missed ↔ i₂ ∈ out.missed) ∧
        (isFinal = true → ((out.voteSign i₁).isSome ↔ i₁ ∈ out.passedState.active)) ∧
        (out.passedState.active ∪ out.missed = st.active) := by
  intro r; induction r with
  | zero =>
    intro idx isFinal E_end st hact
    have hH1 : 1 ≤ (2 ^ R) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
    have ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx := by
      unfold pauliScheduleStrength; split_ifs
      · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
      · exact mul_pos pauliC1_pos ha_pos
    have ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1) := by
      unfold pauliScheduleStrength; split_ifs
      · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
      · exact mul_pos pauliC1_pos ha_pos
    by_cases hne : st.active.Nonempty
    · by_cases hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
          (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
          (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
          (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
            (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
            hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂)
      · have hpass_sync : ∀ (τ₁ : AdaptiveBatchProtocol.Transcript (oneTransitionProto a (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) ht_next_pos E_end
            ha_pos ha_le ha_pow
            (st.toBundle P_pos (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ht_cur_pos k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2)
            (fun q => p_pos (st.active.pauliActiveOrder.symm q).1) (fun q => st.zPrev (st.active.pauliActiveOrder.symm q).1))),
            let out₁ := AdaptiveBatchProtocol.transcriptOut τ₁
            let passedSet := st.active.filter fun i => if hi : i ∈ st.active then out₁.passed (st.active.pauliActiveOrder ⟨i, hi⟩) = true else false
            (i₁ ∈ passedSet ↔ i₂ ∈ passedSet) ∧
            (i₁ ∈ st.active \ passedSet ↔ i₂ ∈ st.active \ passedSet) ∧
            passedSet ∪ (st.active \ passedSet) = st.active := by
          intro τ₁ out₁ passedSet
          have hof := oneTransitionProto_out_fields a (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1))
            ht_next_pos E_end ha_pos ha_le ha_pow
            (st.toBundle P_pos (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ht_cur_pos k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2)
            (fun q => p_pos (st.active.pauliActiveOrder.symm q).1) (fun q => st.zPrev (st.active.pauliActiveOrder.symm q).1) τ₁
          have hpass_eq : ∀ (h₁ : i₁ ∈ st.active) (h₂ : i₂ ∈ st.active),
              out₁.passed (st.active.pauliActiveOrder ⟨i₁, h₁⟩) = out₁.passed (st.active.pauliActiveOrder ⟨i₂, h₂⟩) := fun h₁ h₂ =>
            hof.2.2.2.2.2 _ _ (by simp [RetryTreeState.toBundle, hP]) (by simp [hp])
          have hiff_p : i₁ ∈ passedSet ↔ i₂ ∈ passedSet := by
            simp only [passedSet, Finset.mem_filter]
            constructor
            · rintro ⟨h1, hp1⟩; have h2 := hact.mp h1; refine ⟨h2, ?_⟩
              simp only [dite_eq_left h1, dite_eq_left h2] at hp1 ⊢; rwa [← hpass_eq h1 h2]
            · rintro ⟨h2, hp2⟩; have h1 := hact.mpr h2; refine ⟨h1, ?_⟩
              simp only [dite_eq_left h1, dite_eq_left h2] at hp2 ⊢; rwa [hpass_eq h1 h2]
          exact ⟨hiff_p, by simp only [Finset.mem_sdiff, hact, hiff_p], Finset.union_sdiff_of_subset (Finset.filter_subset _ _)⟩
        cases isFinal
        · refine forall_transcriptOut_of_proto_eq
            (retryTreeSubProto_zero_pos_false P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf ht_cur_pos ht_next_pos)
            (fun out =>
              (i₁ ∈ out.passedState.active ↔ i₂ ∈ out.passedState.active) ∧
              (i₁ ∈ out.missed ↔ i₂ ∈ out.missed) ∧
              (false = true → ((out.voteSign i₁).isSome ↔ i₁ ∈ out.passedState.active)) ∧
              (out.passedState.active ∪ out.missed = st.active)) fun τ => ?_
          obtain ⟨τ₁, _, heq⟩ := protoBind_transcriptOut_exists _ _ τ
          rw [heq]; obtain ⟨hp, hm, hu⟩ := hpass_sync τ₁
          exact ⟨hp, hm, fun h => Bool.noConfusion h, hu⟩
        · refine forall_transcriptOut_of_proto_eq
            (retryTreeSubProto_zero_pos_true P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end st hne hwf ht_cur_pos ht_next_pos)
            (fun out =>
              (i₁ ∈ out.passedState.active ↔ i₂ ∈ out.passedState.active) ∧
              (i₁ ∈ out.missed ↔ i₂ ∈ out.missed) ∧
              (true = true → ((out.voteSign i₁).isSome ↔ i₁ ∈ out.passedState.active)) ∧
              (out.passedState.active ∪ out.missed = st.active)) fun τ => ?_
          obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ
          rw [heq, protoMap_transcriptOut]; obtain ⟨hp, hm, hu⟩ := hpass_sync τ₁
          exact ⟨hp, hm, fun _ => by
            dsimp only
            by_cases hmem : i₁ ∈ st.active.filter (fun i => if hi : i ∈ st.active then (AdaptiveBatchProtocol.transcriptOut τ₁).passed (st.active.pauliActiveOrder ⟨i, hi⟩) = true else false)
            · simp
            · simp, hu⟩
      · refine forall_transcriptOut_of_proto_eq
          (retryTreeSubProto_zero_neg_wf P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx isFinal E_end st hne hwf)
          (fun out =>
            (i₁ ∈ out.passedState.active ↔ i₂ ∈ out.passedState.active) ∧
            (i₁ ∈ out.missed ↔ i₂ ∈ out.missed) ∧
            (isFinal = true → ((out.voteSign i₁).isSome ↔ i₁ ∈ out.passedState.active)) ∧
            (out.passedState.active ∪ out.missed = st.active)) fun _ => ?_
        simp only [AdaptiveBatchProtocol.transcriptOut, Finset.notMem_empty, Finset.empty_union, hact, true_and, and_true]
        intro _; simp
    · refine forall_transcriptOut_of_proto_eq
        (retryTreeSubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx isFinal E_end st hne)
        (fun out =>
          (i₁ ∈ out.passedState.active ↔ i₂ ∈ out.passedState.active) ∧
          (i₁ ∈ out.missed ↔ i₂ ∈ out.missed) ∧
          (isFinal = true → ((out.voteSign i₁).isSome ↔ i₁ ∈ out.passedState.active)) ∧
          (out.passedState.active ∪ out.missed = st.active)) fun _ => ?_
      have hemp : st.active = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp only [AdaptiveBatchProtocol.transcriptOut, hemp, Finset.notMem_empty, Finset.empty_union, true_and, and_true]
      intro _; simp
  | succ r ih =>
    intro idx isFinal E_end st hact
    let sub_r := retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r
    have hq_sync := retryTreeQuarter_sync sub_r i₁ i₂ ih
    refine forall_transcriptOut_of_proto_eq
      (retryTreeSubProto_succ P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end st)
      (fun out =>
        (i₁ ∈ out.passedState.active ↔ i₂ ∈ out.passedState.active) ∧
        (i₁ ∈ out.missed ↔ i₂ ∈ out.missed) ∧
        (isFinal = true → ((out.voteSign i₁).isSome ↔ i₁ ∈ out.passedState.active)) ∧
        (out.passedState.active ∪ out.missed = st.active))
      (retryTreeFourQuarters_sync (retryTreeQuarter sub_r) i₁ i₂ hq_sync r idx isFinal E_end st hact)

set_option maxHeartbeats 3200000 in
/-- **Proposition E.3 (`prop:pauli-run`, `sec_pauli_core.tex:233–279`):**
    Unconditional, zero-oracle guarantee for `pauliRunProto`:
    1. Exact deterministic copy cap `≤ C_run * ε⁻¹^4 * J * paperLog (2 + d)` (for universal `C_run > 0`),
    2. For EVERY unknown `n`-qubit state `ρ`, simultaneous estimation failure probability is `≤ 4 * 2^(-8 J)`! -/
theorem prop_pauli_run :
    ∃ (C_run : ℝ), 0 < C_run ∧
    ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
      {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1),
      let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
      let L := labelSet.card
      let d := (pauliCommMatrix P).rank / 2
      let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ max 2 L by omega) d
        (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
      let prot := pauliRunProto hM P ε hε0 hε1
      -- (1) Deterministic copy bound along EVERY transcript
      (∀ τ : AdaptiveBatchProtocol.Transcript prot,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d : ℝ))) ∧
      -- (2) Single-run failure probability `≤ 4 * 2^(-8 J)` on EVERY state `ρ`!
      ∀ (ρ : MState (QubitVec n)),
        probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))|) ≤
          4 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by
  let C_V : ℝ := 8192 / pauliC1 ^ 2
  let C_N : ℝ := 2 ^ 55 * pauliLambda
  let C_run : ℝ := (max 80 (2 * C_V + 176 * C_N)) * 65536 * 68
  have hCrun_pos : 0 < C_run := by
    have h1 : 0 < pauliLambda := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have h2 : 0 < pauliC1 := pauliC1_pos
    have h3 : (0 : ℝ) < max 80 (2 * C_V + 176 * C_N) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    dsimp only [C_run]; positivity
  refine ⟨C_run, hCrun_pos, ?_⟩
  intro n M hM P ε hε0 hε1 labelSet L d prm prot
  have hM0_ge2 : 2 ≤ max 2 L := by omega
  have heps0 : 0 < min ε (1 / 2) := lt_min hε0 (by norm_num)
  have heps1 : min ε (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let M₀ := max 2 L
  let eL := labelSet.pauliLabelOrder
  let labels : Fin L → PauliString n := fun l => (eL.symm l).1
  have hlabels_inj : Function.Injective labels := fun l₁ l₂ h => eL.symm.injective (Subtype.ext h)
  have hlabels_ne_id : ∀ l : Fin L, labels l ≠ pauliId n := fun l => (Finset.mem_erase.mp (eL.symm l).2).1
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le_eps : prm.a ≤ min ε (1 / 2) / 4 := prm.ha_le
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans ha_le_eps (by linarith [min_le_right ε (1 / 2 : ℝ)])
  have ha_ge_eps16 : ε / 16 ≤ prm.a := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    rcases le_total ε (1 / 2) with h | h
    · have hm := min_eq_left h; linarith
    · have hm := min_eq_right h; linarith
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hpb := pauliParams_bounds ha_pos ha_le8 ha_pow
  have hJ_ge1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hMJ : 2 * M₀ + 2 ≤ 2 ^ prm.J := by
    have h1 := prm.hJ_ge
    have h2 : Real.logb 2 (2 * (M₀ : ℝ) + 2) ≤ (prm.J : ℝ) := by simpa [prm.hM₀_eq, M₀] using h1
    have h3 : 2 * (M₀ : ℝ) + 2 ≤ (2 : ℝ) ^ (prm.J : ℝ) := by
      have := (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp h2; exact this
    rw [Real.rpow_natCast] at h3; exact_mod_cast h3
  have hpow_z : (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) = (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) := by
    rw [← Real.rpow_intCast]; congr 1; push_cast; ring
  have hlog_ge1 : 1 ≤ paperLog (2 + (d : ℝ)) := by
    unfold paperLog; exact le_max_left 1 _
  have hlog2_le : 64 + 4 * Real.logb 2 (2 + (d : ℝ)) ≤ 68 * paperLog (2 + (d : ℝ)) := by
    have hlb : Real.logb 2 (2 + (d : ℝ)) ≤ paperLog (2 + (d : ℝ)) := by
      unfold paperLog; exact le_max_right 1 _
    linarith
  have ha_inv4 : prm.a⁻¹ ^ 4 ≤ 65536 * ε⁻¹ ^ 4 := by
    have h1 : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
      have h := inv_anti₀ (by positivity) ha_ge_eps16
      rw [inv_div] at h
      linarith [show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε]
    have h2 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) h1 4
    rw [mul_pow, show (16 : ℝ) ^ 4 = 65536 by norm_num] at h2; exact h2
  -- Split on small-list (`M₀ ≤ a⁻²`) vs large-list (`M₀ > a⁻²`) branch!
  by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
  · -- BRANCH 1: Small list (`M₀ ≤ a⁻²`) — direct single-copy Pauli readings!
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    have hK_ge : 40 * (prm.J : ℝ) / prm.a ^ 2 ≤ (K_dir : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
    have hK_pos : 0 < K_dir := le_max_left 1 _
    have hK_le : (K_dir : ℝ) ≤ 80 * (prm.J : ℝ) / prm.a ^ 2 := by
      have hbig : (1 : ℝ) ≤ 40 * (prm.J : ℝ) / prm.a ^ 2 := by
        have hJ1 : (1 : ℝ) ≤ (prm.J : ℝ) := by exact_mod_cast hJ_ge1
        rw [one_le_div (sq_pos_of_pos ha_pos)]; nlinarith [ha_pos, ha_le8, hJ1]
      have hceil_pos : 1 ≤ Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
      have hK_eq : K_dir = Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2) := max_eq_right hceil_pos
      have hK_r : (K_dir : ℝ) = (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2) : ℝ) := by exact_mod_cast hK_eq
      have hlt : (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2) : ℝ) < 40 * (prm.J : ℝ) / prm.a ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have h80 : 80 * (prm.J : ℝ) / prm.a ^ 2 = 2 * (40 * (prm.J : ℝ) / prm.a ^ 2) := by ring
      linarith [hK_r, hlt, hbig, h80]
    have hprot1 : prot = protoMap (fun res : Fin L → Fin K_dir → Qubit =>
        fun i : Fin M =>
          if hId : P i = pauliId n then (1 : ℝ)
          else
            let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
            (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res l s' = 0 then (1 : ℝ) else -1)
        (protoSeq L fun l => protoRepeat K_dir (pauliDirectStep (labels l))) := by
      dsimp only [prot, pauliRunProto]; exact dite_eq_left hsmall
    refine ⟨?_, ?_⟩
    · refine transcriptCopies_le_of_proto_eq hprot1 _ fun τ => ?_
      rw [protoMap_transcriptCopies]
      have hc := protoSeq_copies_le L (fun l => protoRepeat K_dir (pauliDirectStep (labels l))) (fun _ => K_dir)
        (fun l τl => (protoRepeat_copies_le K_dir _ (fun τ1 => (singleCopyStep_copies _ τ1).le) τl).trans_eq (mul_one _))
        (protoBindTranscriptEquiv _ _ τ).1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hc
      have hL_le : (L : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_max_right 2 L
      have hLK : ((L * K_dir : ℕ) : ℝ) ≤ 80 * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by
        push_cast
        calc (L : ℝ) * (K_dir : ℝ) ≤ (M₀ : ℝ) * (80 * (prm.J : ℝ) / prm.a ^ 2) :=
              mul_le_mul hL_le hK_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ ≤ prm.a⁻¹ ^ 2 * (80 * (prm.J : ℝ) / prm.a ^ 2) :=
              mul_le_mul_of_nonneg_right hsmall (by positivity)
          _ = 80 * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by field_simp [ha_pos.ne']
      have hc_r : (AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv _ _ τ).1 : ℝ) ≤ ((L * K_dir : ℕ) : ℝ) := by exact_mod_cast hc
      have h80 : (80 : ℝ) ≤ max 80 (2 * C_V + 176 * C_N) := le_max_left _ _
      calc (AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv _ _ τ).1 : ℝ)
          ≤ 80 * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := hc_r.trans hLK
        _ ≤ 80 * (65536 * ε⁻¹ ^ 4) * (prm.J : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_inv4 (by norm_num)) (Nat.cast_nonneg _)
        _ ≤ C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d : ℝ)) := by
            have hnn : 0 ≤ 65536 * ε⁻¹ ^ 4 * (prm.J : ℝ) := by positivity
            calc 80 * (65536 * ε⁻¹ ^ 4) * (prm.J : ℝ)
                = 80 * (65536 * ε⁻¹ ^ 4 * (prm.J : ℝ)) * 1 := by ring
              _ ≤ (max 80 (2 * C_V + 176 * C_N)) * (65536 * ε⁻¹ ^ 4 * (prm.J : ℝ)) * (68 * paperLog (2 + (d : ℝ))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right h80 hnn) (by linarith) zero_le_one (by positivity)
              _ = C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d : ℝ)) := by dsimp only [C_run]; ring
    · intro ρ
      have hscr := pauli_pilot_screening ρ (fun _ => 1) P labels hlabels_inj hlabels_ne_id
        ⟨prm.jExp, prm.hjExp_pos, prm.hJ_eq⟩ hMJ heps0 (min_le_right _ _) ha_pos ha_le_eps
        pauliEta0_pos pauliEta0_le pauliC1_pos pauliC1_le hK_pos hK_ge (le_max_left 1 _) (hpb.2.2.2.2.2.2 prm.J hJ_ge1).1
      rw [probEvent_eq_of_proto_eq hprot1 (AdaptiveBatchProtocol.iidSupply ρ)
        (fun out => ∃ i : Fin M, ε < |out i - ρ.exp_val (pauliHerm (P i))|),
        protoMap_probEvent_out (E := fun out : Fin M → ℝ => ∃ i : Fin M, ε < |out i - ρ.exp_val (pauliHerm (P i))|)]
      have hout : AdaptiveBatchProtocol.outputLaw (protoSeq L fun l => protoRepeat K_dir (pauliDirectStep (labels l)))
            (AdaptiveBatchProtocol.iidSupply ρ) =
          probProdPi fun l : Fin L => probProdPi fun _ : Fin K_dir => (pauliPOVM (labels l)).measure ρ := by
        rw [protoSeq_outputLaw]
        refine congrArg probProdPi (funext fun l => ?_)
        rw [protoRepeat_outputLaw]
        exact congrArg probProdPi (funext fun _ => singleCopyStep_outputLaw (pauliPOVM (labels l)) ρ)
      rw [probEvent_transcript_eq_output
            (E := fun res : Fin L → Fin K_dir → Qubit => ∃ i : Fin M,
              ε < |(if hId : P i = pauliId n then (1 : ℝ)
                else
                  let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
                  (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res l s' = 0 then (1 : ℝ) else -1) - ρ.exp_val (pauliHerm (P i))|),
          hout]
      have hmono : probEvent (probProdPi fun l : Fin L => probProdPi fun _ : Fin K_dir => (pauliPOVM (labels l)).measure ρ)
            (fun res : Fin L → Fin K_dir → Qubit => ∃ i : Fin M,
              ε < |(if hId : P i = pauliId n then (1 : ℝ)
                else
                  let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
                  (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res l s' = 0 then (1 : ℝ) else -1) - ρ.exp_val (pauliHerm (P i))|) ≤
          probEvent (probProdPi fun l : Fin L => probProdPi fun _ : Fin K_dir => (pauliPOVM (labels l)).measure ρ)
            (fun res : Fin L → Fin K_dir → Qubit => ∃ l : Fin L, prm.a ≤ |(K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, (if res l s' = 0 then (1 : ℝ) else -1) -
            ρ.exp_val (pauliHerm (labels l))|) := by
        refine probEvent_mono _ fun res ⟨i, hi⟩ => ?_
        by_cases hId : P i = pauliId n
        · exfalso
          have h1 : ρ.exp_val (pauliHerm (P i)) = 1 := by rw [hId]; exact pauliHerm_pauliId_exp_val ρ
          simp only [dite_eq_left hId, h1, sub_self, abs_zero] at hi; linarith
        · have hmem : P i ∈ labelSet := Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
          refine ⟨eL ⟨P i, hmem⟩, ?_⟩
          simp only [dite_eq_right hId] at hi
          have hlab : labels (eL ⟨P i, hmem⟩) = P i := by simp [labels, eL]
          rw [hlab]
          have ha_lt_eps : prm.a < ε := lt_of_le_of_lt ha_le_eps (by linarith [min_le_left ε (1 / 2 : ℝ)])
          linarith
      have h3 := hscr.2.2.1
      rw [hpow_z]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) := by positivity
      linarith [hmono.trans h3.le]
  · -- BRANCH 2: Large list (`M₀ > a⁻² ≥ 64` → `4 ≤ n`, `16 ≤ J`, `H ≤ J`, `ν ∣ J`!)
    push Not at hsmall
    have ha_inv_sq64 : (64 : ℝ) ≤ prm.a⁻¹ ^ 2 := by
      have h8 : (8 : ℝ) ≤ prm.a⁻¹ := by rw [le_inv_comm₀ (by norm_num) ha_pos]; simpa [one_div] using ha_le8
      nlinarith
    have hM0_gt64 : 64 < M₀ := by exact_mod_cast (lt_of_le_of_lt ha_inv_sq64 hsmall)
    have hscr_all := fun ρ => pauli_pilot_screening ρ (fun _ => 1) P labels hlabels_inj hlabels_ne_id
      ⟨prm.jExp, prm.hjExp_pos, prm.hJ_eq⟩ hMJ heps0 (min_le_right _ _) ha_pos ha_le_eps
      pauliEta0_pos pauliEta0_le pauliC1_pos pauliC1_le (le_max_left 1 _)
      (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _)))
      (le_max_left 1 _) (hpb.2.2.2.2.2.2 prm.J hJ_ge1).1
    -- Extract deterministic `4 ≤ n`, `M₀ < 4^n`, `2^(-n) < a`, `16 ≤ J` using any dummy state (pure `|0^n⟩`)!
    have hlarge : M₀ < 4 ^ n ∧ 4 ≤ n ∧ (2 : ℝ) ^ (-(n : ℝ)) < prm.a ∧ 16 ≤ prm.J :=
      (hscr_all (MState.pure (ketZeroAll n))).2.1 hsmall
    obtain ⟨hM₀_lt, hn4, ha_gt_2n, hJ16⟩ := hlarge
    have h2d_le_M0 : 2 * d ≤ max 2 L := by
      have hrank_eq := pauliCommMatrix_rank_spec P
      obtain ⟨d', hd'_eq, hd'_le⟩ := hrank_eq
      have hd_eq : d = d' := by dsimp only [d]; omega
      have hlab_rank : (pauliCommMatrix labels).rank = (pauliCommMatrix P).rank := by
        refine le_antisymm (pauliCommMatrix_labels_rank_le P labels fun l => by
          have := (Finset.mem_erase.mp (eL.symm l).2).2
          rcases Finset.mem_image.mp this with ⟨i, _, hi⟩; exact ⟨i, hi.symm⟩) ?_
        -- Reverse inequality: every non-identity `P i` is in `labels`, and `pauliId` gives zero rows/cols!
        let B_mat : Matrix (Fin M) (Fin L) (ZMod 2) := Matrix.of fun i l =>
          if hId : P i = pauliId n then 0 else if labels l = P i then 1 else 0
        have hfac : pauliCommMatrix P = B_mat * (pauliCommMatrix labels * B_matᵀ) := by
          ext i₁ i₂
          simp only [Matrix.mul_apply, Matrix.transpose_apply, B_mat, Matrix.of_apply]
          by_cases h1 : P i₁ = pauliId n
          · simp [h1, pauliCommMatrix, pauliSymplectic_pauliId_left]
          · have hm1 : P i₁ ∈ labelSet := Finset.mem_erase.mpr ⟨h1, Finset.mem_image_of_mem P (Finset.mem_univ i₁)⟩
            let l₁ := eL ⟨P i₁, hm1⟩
            rw [Finset.sum_eq_single l₁]
            · simp only [dite_eq_right h1, show labels l₁ = P i₁ by simp [labels, l₁, eL], ↓reduceIte, one_mul]
              by_cases h2 : P i₂ = pauliId n
              · simp [h2, pauliCommMatrix, pauliSymplectic, pauliId, pauli1Symplectic, pauli1X, pauli1Z]
              · have hm2 : P i₂ ∈ labelSet := Finset.mem_erase.mpr ⟨h2, Finset.mem_image_of_mem P (Finset.mem_univ i₂)⟩
                let l₂ := eL ⟨P i₂, hm2⟩
                rw [Finset.sum_eq_single l₂]
                · simp [h2, pauliCommMatrix, show labels l₁ = P i₁ by simp [labels, l₁, eL],
                    show labels l₂ = P i₂ by simp [labels, l₂, eL]]
                · intro l' _ hne
                  have hne_p : labels l' ≠ P i₂ := fun heq => hne (hlabels_inj (heq.trans (by simp [labels, l₂, eL])))
                  simp [h2, hne_p]
                · intro hm; exact False.elim (hm (Finset.mem_univ _))
            · intro l' _ hne
              have hne_p : labels l' ≠ P i₁ := fun heq => hne (hlabels_inj (heq.trans (by simp [labels, l₁, eL])))
              simp [h1, hne_p]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hfac]
        exact (Matrix.rank_mul_le_right B_mat _).trans (Matrix.rank_mul_le_left _ B_matᵀ)
      have hlab_spec := pauliCommMatrix_rank_spec labels
      rcases hlab_spec with ⟨dL, hdL_eq, hdL_le⟩
      have : 2 * d = 2 * dL := by rw [hd_eq, ← hd'_eq, ← hlab_rank, hdL_eq]
      have : 2 * d ≤ L := by omega
      omega
    have hrank_div := pairNoCapParams_rank_div prm h2d_le_M0
    have hν_ge4 : 4 ≤ prm.ν := hrank_div.2.1
    have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
    have hcond : 4 ≤ n ∧ 2 ≤ prm.hExp := ⟨hn4, hR2⟩
    have hdiv_ν : prm.ν ∣ prm.J := (hrank_div.2.2 (by simpa [prm.hM₀_eq, M₀] using hM0_gt64)).2.2
    have hH_le_J : prm.H ≤ prm.J := (hrank_div.2.2 (by simpa [prm.hM₀_eq, M₀] using hM0_gt64)).2.1
    let T := 16 * prm.J / prm.ν
    have hνT : prm.ν * T = 16 * prm.J := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hdiv_ν 16)
    have h4T : 4 ∣ T := by
      rcases hdiv_ν with ⟨q, hq⟩
      have hT_eq : T = 16 * q := by
        dsimp only [T]; rw [hq, ← mul_assoc, mul_comm 16 prm.ν, mul_assoc]
        exact Nat.mul_div_cancel_left _ (by omega)
      rw [hT_eq]; exact ⟨4 * q, by ring⟩
    have hH_eq_ν2 : prm.H = (2 ^ prm.hExp) ^ 2 := by
      rw [prm.hH_eq, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hν_eq : prm.ν = 2 ^ prm.hExp := prm.hν_eq
    have hH_lt : (prm.H : ℝ) < 4 * max (16 : ℝ) (Real.logb 2 (1 + (d : ℝ))) := by
      have hmin := prm.hH_min (prm.hExp - 1) (by omega)
      have hpow : (prm.H : ℝ) = 4 * ((4 ^ (prm.hExp - 1) : ℕ) : ℝ) := by
        rw [prm.hH_eq]
        have h1 : 4 ^ prm.hExp = 4 * 4 ^ (prm.hExp - 1) := by
          conv_lhs => rw [show prm.hExp = (prm.hExp - 1) + 1 by omega, pow_succ, mul_comm]
        rw [h1]; push_cast; rfl
      linarith
    have h2H : (1 + (d : ℝ)) ≤ (2 : ℝ) ^ ((2 ^ prm.hExp) ^ 2) := by
      rw [← hH_eq_ν2]
      have h2 : Real.logb 2 (1 + (d : ℝ)) ≤ (prm.H : ℝ) := le_trans (le_max_right _ _) prm.hH_ge
      have h3 := (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp h2
      rwa [Real.rpow_natCast] at h3
    have hH_le_4n : (2 ^ prm.hExp) ^ 2 ≤ 4 * max 16 n := by
      rw [← hH_eq_ν2]
      have hd_le_n : d ≤ n := by
        obtain ⟨d', hd'_eq, hd'_le⟩ := pauliCommMatrix_rank_spec P
        have : d = d' := by dsimp only [d]; omega
        omega
      have hlog_le_n : Real.logb 2 (1 + (d : ℝ)) ≤ (n : ℝ) := by
        have h1 : 1 + (d : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
          rw [Real.rpow_natCast]
          have hnat : 1 + d ≤ 2 ^ n := by
            have := Nat.lt_two_pow_self (n := n); omega
          exact_mod_cast hnat
        exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr h1
      have : (prm.H : ℝ) < 4 * (max 16 n : ℝ) := by
        calc (prm.H : ℝ) < 4 * max 16 (Real.logb 2 (1 + (d : ℝ))) := hH_lt
          _ ≤ 4 * max 16 (n : ℝ) := mul_le_mul_of_nonneg_left (max_le_max_left 16 hlog_le_n) (by norm_num)
          _ = 4 * (max 16 n : ℝ) := by push_cast; rfl
      exact_mod_cast this.le
    have hν2_bd : ((prm.ν ^ 2 : ℕ) : ℝ) ≤ 64 + 4 * Real.logb 2 (2 + (d : ℝ)) := by
      rw [hν_eq, ← hH_eq_ν2]
      have hlog_mono : Real.logb 2 (1 + (d : ℝ)) ≤ Real.logb 2 (2 + (d : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      have hmax : max 16 (Real.logb 2 (1 + (d : ℝ))) ≤ 16 + Real.logb 2 (2 + (d : ℝ)) := by
        refine max_le (by linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1 : ℝ) ≤ 2 + (d : ℝ))]) (by linarith)
      linarith
    have hrank_P : (pauliCommMatrix P).rank = 2 * d := by
      obtain ⟨d', hd', _⟩ := pauliCommMatrix_rank_spec P
      dsimp only [d]; omega
    let k_cs := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose
    have hk_cs_spec := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose_spec
    have hk1 : 1 ≤ k_cs := hk_cs_spec.2.1
    have hn_lt_8k : (n : ℝ) < 8 * (k_cs : ℝ) := by linarith [hk_cs_spec.2.2.1]
    -- Copy bound for `pauliVotingLoopProto`: `≤ tLeft * 11 * pauliN prm.a * prm.ν ^ 3`
    have hloop_copies : ∀ (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool) (tLeft : ℕ) (vc : Fin M₀ → ℕ)
        (τ : AdaptiveBatchProtocol.Transcript (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc)),
        AdaptiveBatchProtocol.transcriptCopies τ ≤ tLeft * (11 * pauliN prm.a * prm.ν ^ 3) := by
      intro p_pilot activeMask tLeft; induction tLeft with
      | zero => intro _ _; simp [pauliVotingLoopProto, AdaptiveBatchProtocol.transcriptCopies]
      | succ tLeft ih =>
        intro vc
        by_cases hm₀ : 1 ≤ ∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
            pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
        · refine transcriptCopies_le_nat_of_proto_eq
            (pauliVotingLoopProto_succ_pos labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀)
            _ fun τ => ?_
          refine (protoBind_transcriptCopies_le (C₁ := 11 * pauliN prm.a * prm.ν ^ 3)
            (C₂ := tLeft * (11 * pauliN prm.a * prm.ν ^ 3)) _ _ (fun τr => ?_) (fun _ τrest => by
            rw [protoMap_transcriptCopies]; exact ih _ _) τ).trans_eq (by ring)
          have hw_nn : ∀ i : Fin M₀, 0 ≤ ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc i :=
            fun _ => by positivity
          have hW_pos : 0 < ∑ i : Fin M₀, ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc i := by
            have h0 : (⟨0, by omega⟩ : Fin M₀) ∈ (Finset.univ : Finset (Fin M₀)) := Finset.mem_univ _
            refine lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => hw_nn j) h0)
          have hpc_spec := pauliPositionCount_spec (show 1 ≤ M₀ by omega)
            (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) hw_nn hW_pos
          have hm₀_le : (∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
              pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0) ≤ 2 * M₀ :=
            (Finset.sum_le_sum fun i _ => by split_ifs <;> omega).trans hpc_spec.2
          let r_cnt : Fin M₀ → ℕ := fun i =>
            if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
              pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
          let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin (∑ i : Fin M₀, r_cnt i) :=
            Fintype.pauliRowsOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
          have hrt := (lem_retry_tree hn4 hM hm₀ hR2 P hrank_P
            (fun q => let i := (ePos.symm q).1; if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n)
            (fun q => by
              dsimp only; split_ifs with hi
              · have := (Finset.mem_erase.mp (eL.symm ⟨_, hi⟩).2).2
                rcases Finset.mem_image.mp this with ⟨j, _, hj⟩; exact ⟨j, hj.symm⟩
              · exfalso; have := (ePos.symm q).2.isLt; simp [r_cnt, hi] at this)
            prm.a ha_pos ha_le8 ha_pow M₀ hM₀_lt hm₀_le ha_gt_2n h2H hH_le_4n k_cs hk1 hn_lt_8k _).1 τr
          simpa [hν_eq] using hrt
        · refine transcriptCopies_le_nat_of_proto_eq
            (pauliVotingLoopProto_succ_neg labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀)
            _ fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]
    have hprot2 : prot = protoBind (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n)) fun pilotOuts =>
        let p_pilot : Fin L → ℝ := fun l =>
          (pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J), bellPauliSign (labels l) (pilotOuts s') / 4
        let activeMask : Fin L → Bool := fun l => decide (2 * prm.a ^ 2 ≤ p_pilot l)
        protoMap (fun roundVotes : Fin T → Fin L → Option Bool =>
          fun i : Fin M =>
            if hId : P i = pauliId n then (1 : ℝ)
            else
              let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
              if activeMask l = false then 0
              else
                let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
                let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
                let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
                sgn * (prm.a * (Int.floor (2 * Real.sqrt (p_pilot l) / prm.a) : ℝ)))
          (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask T (fun _ : Fin M₀ => 0)) := by
      dsimp only [prot, pauliRunProto]
      rw [dite_eq_right (not_le.mpr hsmall), dite_eq_left hcond]
    refine ⟨?_, ?_⟩
    · -- (1) Copy bound `≤ C_run * ε⁻¹^4 * J * paperLog(2 + d)`
      refine transcriptCopies_le_of_proto_eq hprot2 _ fun τ => ?_
      have htot := protoBind_transcriptCopies_le (C₁ := pauliV prm.a prm.J * 2)
        (C₂ := T * (11 * pauliN prm.a * prm.ν ^ 3)) _ _ (fun τp =>
        (protoRepeat_copies_le (pauliV prm.a prm.J) (bellPilotStep n) (C := 2)
          (fun τb => (twoCopyStep_copies _ τb).le) τp))
        (fun pilotOuts τl => by rw [protoMap_transcriptCopies]; exact hloop_copies _ _ T (fun _ => 0) _) τ
      have hcap_le : ((pauliV prm.a prm.J * 2 + T * (11 * pauliN prm.a * prm.ν ^ 3) : ℕ) : ℝ) ≤
          pauliRunCopyCap M₀ prm.J prm.ν T (pauliN prm.a) (pauliV prm.a prm.J) prm.a := by
        unfold pauliRunCopyCap; rw [ite_eq_right (not_le.mpr hsmall)]; push_cast; ring_nf; exact le_rfl
      have hdummy : RoundSpec Unit M₀ prm.J prm.ν T :=
        { μ := ProbDistribution.constant ()
          voted := fun _ _ _ => true
          wrongVote := fun _ _ _ => false
          hwrong_implies_voted := fun _ _ _ h => by simp at h
          hweight_step := fun t => by
            simp only [probExpect, Fintype.sum_unique, probConst_self, one_mul, and_true]
            have hcard : (Finset.univ.filter fun s : Fin T => s.val < t.val + 1).card =
                (Finset.univ.filter fun s : Fin T => s.val < t.val).card + 1 := by
              have hsub : (Finset.univ.filter fun s : Fin T => s.val < t.val + 1) =
                  insert t (Finset.univ.filter fun s : Fin T => s.val < t.val) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
                constructor
                · intro h; by_cases heq : s.val = t.val
                  · left; exact Fin.ext heq
                  · right; omega
                · rintro (rfl | h) <;> omega
              rw [hsub, Finset.card_insert_of_notMem (by simp)]
            rw [hcard]
            simp only [pow_succ', ← Finset.mul_sum]
            have hnn : 0 ≤ (2 : ℝ) ^ (-(2 * (prm.ν : ℤ))) *
                ∑ i : Fin M₀, ((2 : ℝ) ^ (-(2 * (prm.ν : ℤ)))) ^ (Finset.univ.filter fun s : Fin T => s.val < t.val).card :=
              mul_nonneg (zpow_nonneg (by norm_num) _)
                (Finset.sum_nonneg fun _ _ => pow_nonneg (zpow_nonneg (by norm_num) _) _)
            linarith
          hwrong_subset := fun _ S hS => by
            have hpos : 0 < T / 4 := by
              have : 4 ≤ T := by
                have h1 : prm.ν * T = 16 * prm.J := hνT
                have h2 : prm.ν ≤ prm.J := by
                  have hν2 : prm.ν ≤ prm.H := by rw [hH_eq_ν2, ← hν_eq]; exact Nat.le_self_pow (by norm_num) _
                  omega
                nlinarith
              omega
            have hne : S.Nonempty := Finset.card_pos.mp (by omega)
            rcases hne with ⟨t₀, ht₀⟩
            have h0 : probEvent (ProbDistribution.constant ()) (fun _ : Unit => ∀ t ∈ S, false = true) = 0 := by
              unfold probEvent
              rw [Finset.filter_eq_empty_iff.mpr (fun _ _ h => by simpa using h t₀ ht₀), Finset.sum_empty]
            rw [h0]; positivity }
      have hcap_bd := (prop_pauli_run_of_round (show 1 ≤ M₀ by omega) hJ_ge1 hν_ge4 hMJ hνT h4T hdummy).2.2.2
        (pauliN prm.a) (pauliV prm.a prm.J) (ε / 2) prm.a C_N C_V d (by linarith) (by linarith)
        (by dsimp only [C_N]; have hLam : (0 : ℝ) < pauliLambda := lt_of_lt_of_le (by positivity) (le_max_right (feedbackGeneralLambda 8 1 2 pauliCHol) ((2 : ℝ) ^ 36)); positivity)
        (by dsimp only [C_V]; have := pauliC1_pos; positivity)
        hpb.2.2.2.2.2.1 (hpb.2.2.2.2.2.2 prm.J hJ_ge1).2 hν2_bd
      have htot_r : (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          ((pauliV prm.a prm.J * 2 + T * (11 * pauliN prm.a * prm.ν ^ 3) : ℕ) : ℝ) := by exact_mod_cast htot
      have hfin_le : (max 40 (2 * C_V + 176 * C_N)) * 4096 * (ε / 2)⁻¹ ^ 4 * (prm.J : ℝ) *
            (64 + 4 * Real.logb 2 (2 + (d : ℝ))) ≤
          C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d : ℝ)) := by
        have h1 : (ε / 2)⁻¹ ^ 4 = 16 * ε⁻¹ ^ 4 := by rw [inv_div, div_pow, div_eq_mul_inv, inv_pow]; ring
        have h2 : max 40 (2 * C_V + 176 * C_N) ≤ max 80 (2 * C_V + 176 * C_N) := max_le_max_right _ (by norm_num)
        rw [h1]
        have hnn1 : 0 ≤ 4096 * (16 * ε⁻¹ ^ 4) * (prm.J : ℝ) := by positivity
        have hnn2 : 0 ≤ 64 + 4 * Real.logb 2 (2 + (d : ℝ)) := by
          have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1 : ℝ) ≤ 2 + (d : ℝ))
          linarith
        have hmax80 : 0 ≤ max 80 (2 * C_V + 176 * C_N) := le_trans (by norm_num) (le_max_left _ _)
        have hA : max 40 (2 * C_V + 176 * C_N) * (4096 * (16 * ε⁻¹ ^ 4) * (prm.J : ℝ)) ≤
            max 80 (2 * C_V + 176 * C_N) * (4096 * (16 * ε⁻¹ ^ 4) * (prm.J : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 hnn1
        have hB := mul_le_mul hA hlog2_le hnn2 (mul_nonneg hmax80 hnn1)
        calc (max 40 (2 * C_V + 176 * C_N)) * 4096 * (16 * ε⁻¹ ^ 4) * (prm.J : ℝ) *
              (64 + 4 * Real.logb 2 (2 + (d : ℝ)))
            = (max 40 (2 * C_V + 176 * C_N) * (4096 * (16 * ε⁻¹ ^ 4) * (prm.J : ℝ))) *
              (64 + 4 * Real.logb 2 (2 + (d : ℝ))) := by ring
          _ ≤ (max 80 (2 * C_V + 176 * C_N) * (4096 * (16 * ε⁻¹ ^ 4) * (prm.J : ℝ))) *
              (68 * paperLog (2 + (d : ℝ))) := hB
          _ = C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d : ℝ)) := by dsimp only [C_run]; ring
      exact htot_r.trans (hcap_le.trans (hcap_bd.trans hfin_le))
    · -- (2) Single-run failure probability `≤ 4 * 2^(-8 J)` via `pauli_pilot_screening` + `prop_pauli_run_of_round`!
      intro ρ
      have hscr := hscr_all ρ
      rw [probEvent_eq_of_proto_eq hprot2 (AdaptiveBatchProtocol.iidSupply ρ)
        (fun out => ∃ i : Fin M, ε < |out i - ρ.exp_val (pauliHerm (P i))|),
        protoBind_probEvent_out (E := fun out : Fin M → ℝ => ∃ i : Fin M, ε < |out i - ρ.exp_val (pauliHerm (P i))|)]
      have hpilot_ok_bound : ∀ pilotOuts : Fin (pauliV prm.a prm.J) → (Fin n → Qubit × Qubit),
          let p_pilot : Fin L → ℝ := fun l =>
            (pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J), bellPauliSign (labels l) (pilotOuts s') / 4
          let activeMask : Fin L → Bool := fun l => decide (2 * prm.a ^ 2 ≤ p_pilot l)
          (∀ l : Fin L, |p_pilot l - (ρ.exp_val (singleTestOp (labels l))) ^ 2| ≤ pauliEta0 * prm.a ^ 2) →
          probEvent (AdaptiveBatchProtocol.transcriptLaw (protoMap (fun (roundVotes : Fin T → Fin L → Option Bool) (i : Fin M) =>
                if hId : P i = pauliId n then (1 : ℝ)
                else
                  let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
                  if activeMask l = false then 0
                  else
                    let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
                    let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
                    let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
                    sgn * (prm.a * (Int.floor (2 * Real.sqrt (p_pilot l) / prm.a) : ℝ)))
              (pauliVotingLoopProto labels prm.hExp hR2
                prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask T (fun _ : Fin M₀ => 0)))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₂ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ₂ i - ρ.exp_val (pauliHerm (P i))|) ≤
          (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) := by
        intro pilotOuts p_pilot activeMask hpil_ok
        let loopP := pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask T (fun _ : Fin M₀ => 0)
        rw [protoMap_probEvent_out (E := fun out : Fin M → ℝ => ∃ i : Fin M, ε < |out i - ρ.exp_val (pauliHerm (P i))|)]
        let bLab : Fin L → ℝ := fun l => ρ.exp_val (singleTestOp (labels l))
        let votedFn : AdaptiveBatchProtocol.Transcript loopP → Fin T → Fin M₀ → Bool := fun τ t' i =>
          if hi : i.val < L then
            if activeMask ⟨i.val, hi⟩ = true then (AdaptiveBatchProtocol.transcriptOut τ t' ⟨i.val, hi⟩).isSome
            else true
          else true
        let wrongFn : AdaptiveBatchProtocol.Transcript loopP → Fin T → Fin M₀ → Bool := fun τ t' i =>
          if hi : i.val < L then
            if activeMask ⟨i.val, hi⟩ = true then
              decide (AdaptiveBatchProtocol.transcriptOut τ t' ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0)))
            else false
          else false
        -- Direct weight-contraction induction on `tLeft` and `k_r` (`0 ≤ k_r < tLeft`)!
        have hweight_ind : ∀ (tLeft : ℕ) (vc : Fin M₀ → ℕ) (k_r : ℕ) (_hkr : k_r < tLeft),
            probExpect (AdaptiveBatchProtocol.transcriptLaw
                (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc)
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => ∑ i : Fin M₀, ((2 : ℝ) ^ (-(2 * (prm.ν : ℤ)))) ^ (vc i +
                (Finset.univ.filter fun s : Fin tLeft => s.val < k_r + 1 ∧
                  (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩).isSome else true else true) = true).card)) ≤
            3 * (2 : ℝ) ^ (-(2 * (prm.ν : ℤ))) * probExpect (AdaptiveBatchProtocol.transcriptLaw
                (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc)
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => ∑ i : Fin M₀, ((2 : ℝ) ^ (-(2 * (prm.ν : ℤ)))) ^ (vc i +
                (Finset.univ.filter fun s : Fin tLeft => s.val < k_r ∧
                  (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩).isSome else true else true) = true).card)) := by
          intro tLeft; induction tLeft with
          | zero => intro _ _ hkr; omega
          | succ tLeft ih =>
            intro vc k_r hkr
            let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (prm.ν : ℤ)))
            have hQ2_pos : 0 < Q_inv2 := by positivity
            have hQ2_eq : (2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ))) = Q_inv2 := by simp [Q_inv2, hν_eq]
            set wVec : Fin M₀ → ℝ := fun i => Q_inv2 ^ vc i
            set W_sum : ℝ := ∑ i : Fin M₀, wVec i
            have hw_nn : ∀ i : Fin M₀, 0 ≤ wVec i := fun _ => pow_nonneg hQ2_pos.le _
            have hW_pos : 0 < W_sum := by
              have h0 : (⟨0, by omega⟩ : Fin M₀) ∈ (Finset.univ : Finset (Fin M₀)) := Finset.mem_univ _
              exact lt_of_lt_of_le (pow_pos hQ2_pos (vc ⟨0, by omega⟩))
                (Finset.single_le_sum (fun j _ => hw_nn j) h0)
            have hpc := pauliPositionCount_spec (show 1 ≤ M₀ by omega) wVec hw_nn hW_pos
            have hpc_pos : ∀ i : Fin M₀, 1 ≤ pauliPositionCount M₀ wVec i := fun i => by
              have hi := hpc.1 i
              have hw_pos : 0 < wVec i := pow_pos hQ2_pos (vc i)
              by_contra h0; have hz : pauliPositionCount M₀ wVec i = 0 := by omega
              rw [hz] at hi; simp at hi; linarith
            by_cases hk0 : k_r = 0
            · subst hk0
              by_cases hm₀ : 1 ≤ ∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                  pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
              · let r_cnt : Fin M₀ → ℕ := fun i =>
                  if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
                let m₀ : ℕ := ∑ i : Fin M₀, r_cnt i
                let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
                  Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
                let P_round : Fin m₀ → PauliString n := fun q =>
                  let i := (ePos.symm q).1
                  if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
                let p_round : Fin m₀ → ℝ := fun q =>
                  let i := (ePos.symm q).1
                  if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else 1
                have hlp_eq := pauliVotingLoopProto_succ_pos labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀
                rw [probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                have hm₀_le : m₀ ≤ 2 * M₀ := by
                  have hw_eq : (fun j : Fin M₀ => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) = wVec :=
                    funext fun j => by dsimp only [wVec]; rw [hQ2_eq]
                  dsimp only [m₀, r_cnt]
                  rw [hw_eq]
                  exact (Finset.sum_le_sum fun i _ => by split_ifs <;> omega).trans hpc.2
                have hRHS_eq : probExpect (AdaptiveBatchProtocol.transcriptLaw
                      (protoBind (pauliRoundProto P_round prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round)
                        fun o =>
                          let roundVote : Fin L → Option Bool := fun l =>
                            if hl : l.val < M₀ then
                              let i : Fin M₀ := ⟨l.val, hl⟩
                              if hr : 0 < r_cnt i then o.voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none
                            else none
                          let nextCounts : Fin M₀ → ℕ := fun i =>
                            vc i + if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true else true) then 1 else 0
                          protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                            (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts))
                      (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun τ => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩).isSome else true else true) = true).card)) = W_sum := by
                  simp [W_sum, wVec, probExpect_const]
                rw [hRHS_eq]
                rw [protoBind_probExpect_out (g := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                  ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                    (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                      (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                have hinner_const : ∀ τr : AdaptiveBatchProtocol.Transcript (pauliRoundProto P_round prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round),
                    let roundVote : Fin L → Option Bool := fun l =>
                      if hl : l.val < M₀ then
                        let i : Fin M₀ := ⟨l.val, hl⟩
                        if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none
                      else none
                    let nextCounts : Fin M₀ → ℕ := fun i =>
                      vc i + if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true else true) then 1 else 0
                    probExpect (AdaptiveBatchProtocol.transcriptLaw
                        (protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                          (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts))
                        (AdaptiveBatchProtocol.iidSupply ρ))
                      (fun τrest => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩).isSome
                          else true else true) = true).card)) =
                    ∑ i : Fin M₀, Q_inv2 ^ vc i *
                      (if hi : i.val < L then
                        if activeMask ⟨i.val, hi⟩ = true then
                          if (if hr : 0 < r_cnt i then
                            (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                          else none).isSome then Q_inv2 else 1
                        else Q_inv2
                      else Q_inv2) := by
                  intro τr roundVote nextCounts
                  have hconst : ∀ τrest : AdaptiveBatchProtocol.Transcript
                        (protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                          (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts)),
                      (∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩).isSome
                          else true else true) = true).card)) =
                      ∑ i : Fin M₀, Q_inv2 ^ vc i *
                        (if hi : i.val < L then
                          if activeMask ⟨i.val, hi⟩ = true then
                            if (if hr : 0 < r_cnt i then
                              (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                            else none).isSome then Q_inv2 else 1
                          else Q_inv2
                        else Q_inv2) := fun τrest => by
                    obtain ⟨τ_sub, hτ_sub⟩ := protoMap_transcriptOut_exists
                      (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                      (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts) τrest
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [hτ_sub]
                    have hcard_eq : (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (@Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote (AdaptiveBatchProtocol.transcriptOut τ_sub) s ⟨i.val, hi⟩).isSome
                          else true else true) = true).card =
                        if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          (if hr : 0 < r_cnt i then
                            (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                          else none).isSome else true else true) = true then 1 else 0 := by
                      have hset : (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (@Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote (AdaptiveBatchProtocol.transcriptOut τ_sub) s ⟨i.val, hi⟩).isSome
                          else true else true) = true) =
                          if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (if hr : 0 < r_cnt i then
                              (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                            else none).isSome else true else true) = true then {0} else ∅ := by
                        ext s; by_cases hs0 : s = 0
                        · subst hs0
                          have hrv : ∀ hi : i.val < L, roundVote ⟨i.val, hi⟩ =
                              if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none := fun hi => by
                            simp only [roundVote, dite_eq_left i.isLt, Fin.eta]
                          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, Nat.zero_lt_succ, Fin.cons_zero]
                          by_cases hi : i.val < L
                          · simp only [dite_eq_left hi, hrv hi]
                            by_cases hact : activeMask ⟨i.val, hi⟩ = true
                            · simp only [hact, ↓reduceIte]
                              by_cases hsm : (if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none).isSome = true
                              · simp [hsm]
                              · simp [hsm]
                            · simp [hact]
                          · simp [dite_eq_right hi]
                        · have h1 : ¬ s.val < 1 := by intro h; exact hs0 (Fin.ext (by change s.val = 0; omega))
                          split_ifs <;> simp [hs0]
                      rw [hset]; split_ifs <;> simp
                    rw [hcard_eq]
                    by_cases hi : i.val < L
                    · simp only [dite_eq_left hi]
                      by_cases hact : activeMask ⟨i.val, hi⟩ = true
                      · simp only [hact, ↓reduceIte]
                        by_cases hs : (if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none).isSome = true
                        · simp [hs, pow_add, pow_one]
                        · simp [hs]
                      · simp [hact, pow_add, pow_one]
                    · simp [dite_eq_right hi, pow_add, pow_one]
                  simp_rw [hconst, probExpect_const]
                have hpt_w : ∀ τr : AdaptiveBatchProtocol.Transcript (pauliRoundProto P_round prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round),
                    (∑ i : Fin M₀, Q_inv2 ^ vc i *
                      (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        if (if hr : 0 < r_cnt i then
                          (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                        else none).isSome then Q_inv2 else 1 else Q_inv2 else Q_inv2)) ≤
                    Q_inv2 * W_sum + (W_sum / (M₀ : ℝ)) * ((AdaptiveBatchProtocol.transcriptOut τr).missed.card : ℝ) := by
                  intro τr
                  have hall_miss : ∀ (i : Fin M₀) (hi : i.val < L), activeMask ⟨i.val, hi⟩ = true →
                      (if hr : 0 < r_cnt i then
                        (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                      else none).isSome = false →
                      ∀ (t' : Fin (r_cnt i)),
                        ePos ⟨i, t'⟩ ∈ (AdaptiveBatchProtocol.transcriptOut τr).missed := by
                    intro i hi hact hnone t'
                    have hpos_i : 0 < r_cnt i := Nat.pos_of_ne_zero (by have := t'.isLt; omega)
                    have hv0 : ((AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hpos_i⟩⟩)).isSome = false := by
                      simpa [dite_eq_left hpos_i] using hnone
                    obtain ⟨τ_bell, τ_map, hτr_out⟩ := protoBind_transcriptOut_exists _ _ τr
                    let ν_r := 2 ^ prm.hExp
                    let H_r := ν_r ^ 2
                    have hHr1 : 1 ≤ H_r := Nat.one_le_pow 2 ν_r (Nat.one_le_pow prm.hExp 2 (by norm_num))
                    let C₀_r := coldStartCircuit P_round H_r prm.a hHr1 hm₀ ha_pos k_cs hk1
                    let V_νr := pauliV prm.a ν_r
                    let bellOuts := AdaptiveBatchProtocol.transcriptOut τ_bell
                    let z₀ : Fin m₀ → ℝ := fun q => (V_νr : ℝ)⁻¹ * ∑ s' : Fin V_νr, bellPauliSign (P_round q) (bellOuts s') / 4
                    let passed₀ : Finset (Fin m₀) := Finset.univ.filter fun q => p_round q / 2 ≤ |z₀ q|
                    let missed₀ : Finset (Fin m₀) := Finset.univ \ passed₀
                    let initSt : RetryTreeState n m₀ :=
                      { active := passed₀, groups := [⟨m₀, C₀_r⟩], assign := fun q _ => ⟨⟨0, by simp⟩, q⟩, zPrev := z₀ }
                    obtain ⟨τ_sub, hτ_map⟩ := protoMap_transcriptOut_exists
                      (fun o : RetryTreeOut n m₀ => { o with missed := missed₀ ∪ o.missed })
                      (retryTreeSubProto P_round prm.hExp prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round prm.hExp 0 true ν_r initSt) τ_map
                    have hout_eq : AdaptiveBatchProtocol.transcriptOut τr =
                        { AdaptiveBatchProtocol.transcriptOut τ_sub with missed := missed₀ ∪ (AdaptiveBatchProtocol.transcriptOut τ_sub).missed } :=
                      hτr_out.trans hτ_map
                    rw [hout_eq] at hv0 ⊢
                    simp only [Finset.mem_union]
                    set q0 := ePos ⟨i, ⟨0, hpos_i⟩⟩
                    set qt := ePos ⟨i, t'⟩
                    have hP_eq : P_round q0 = P_round qt := by simp [P_round, q0, qt, Equiv.symm_apply_apply]
                    have hp_eq : p_round q0 = p_round qt := by simp [p_round, q0, qt, Equiv.symm_apply_apply]
                    have hz0_eq : z₀ q0 = z₀ qt := by dsimp only [z₀]; rw [hP_eq]
                    have hinit_iff : q0 ∈ passed₀ ↔ qt ∈ passed₀ := by simp [passed₀, Finset.mem_filter, hp_eq, hz0_eq]
                    have hsync := retryTreeSubProto_sync P_round prm.hExp prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round hP_eq hp_eq
                      prm.hExp 0 true ν_r initSt hinit_iff τ_sub
                    by_cases h0 : q0 ∈ passed₀
                    · right
                      have hnot_p : q0 ∉ (AdaptiveBatchProtocol.transcriptOut τ_sub).passedState.active := fun hc => by
                        have := (hsync.2.2.1 rfl).mpr hc; rw [hv0] at this; exact Bool.noConfusion this
                      have hq0_m : q0 ∈ (AdaptiveBatchProtocol.transcriptOut τ_sub).missed := by
                        have hmem : q0 ∈ (AdaptiveBatchProtocol.transcriptOut τ_sub).passedState.active ∪ (AdaptiveBatchProtocol.transcriptOut τ_sub).missed := by
                          rw [hsync.2.2.2]; exact h0
                        exact (Finset.mem_union.mp hmem).resolve_left hnot_p
                      exact hsync.2.1.mp hq0_m
                    · left; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc => h0 (hinit_iff.mpr hc)⟩
                  have hcard_ge : ∑ i : Fin M₀, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      if (if hr : 0 < r_cnt i then
                        (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                      else none).isSome = false then
                        (r_cnt i : ℝ) else 0 else 0 else 0) ≤
                      ((AdaptiveBatchProtocol.transcriptOut τr).missed.card : ℝ) := by
                    have hnat : (∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        if (if hr : 0 < r_cnt i then
                          (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                        else none).isSome = false then
                          r_cnt i else 0 else 0 else 0) ≤
                        (AdaptiveBatchProtocol.transcriptOut τr).missed.card := by
                      let badSet : Finset (Fin m₀) := Finset.univ.filter fun q =>
                        let i := (ePos.symm q).1
                        if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          (if hr : 0 < r_cnt i then
                            (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                          else none).isSome = false
                        else False else False
                      have hsub : badSet ⊆ (AdaptiveBatchProtocol.transcriptOut τr).missed := by
                        intro q hq
                        have hf := (Finset.mem_filter.mp hq).2
                        generalize hsq : ePos.symm q = it at hf
                        cases it with | mk i t' =>
                          dsimp only at hf
                          by_cases hi : i.val < L
                          · by_cases hact : activeMask ⟨i.val, hi⟩ = true
                            · simp only [dite_eq_left hi, ite_eq_left hact] at hf
                              have hq_eq : q = ePos ⟨i, t'⟩ := by rw [← hsq, Equiv.apply_symm_apply]
                              rw [hq_eq]; exact hall_miss i hi hact hf t'
                            · simp only [dite_eq_left hi, ite_eq_right hact] at hf
                          · simp only [dite_eq_right hi] at hf
                      have hle := Finset.card_le_card hsub
                      have hcard_eq : badSet.card = ∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          if (if hr : 0 < r_cnt i then
                            (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                          else none).isSome = false then
                            r_cnt i else 0 else 0 else 0 := by
                        dsimp only [badSet]
                        rw [Finset.card_filter, ← Equiv.sum_comp ePos, Fintype.sum_sigma]
                        refine Finset.sum_congr rfl fun i _ => ?_
                        have hinner : ∀ x : Fin (r_cnt i),
                            (if (let i' := (ePos.symm (ePos ⟨i, x⟩)).1
                              if hi : i'.val < L then if activeMask ⟨i'.val, hi⟩ = true then
                                (if hr : 0 < r_cnt i' then
                                  (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i', ⟨0, hr⟩⟩)
                                else none).isSome = false
                              else False else False) then 1 else 0) =
                            (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                              if (if hr : 0 < r_cnt i then
                                (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                              else none).isSome = false then 1 else 0 else 0 else 0) := fun x => by
                          have heq : (ePos.symm (ePos ⟨i, x⟩)).1 = i := by rw [Equiv.symm_apply_apply]
                          dsimp only
                          rw [heq]
                          by_cases hi : i.val < L
                          · by_cases hact : activeMask ⟨i.val, hi⟩ = true
                            · by_cases hnone : (if hr : 0 < r_cnt i then
                                  (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                                else none).isSome = false
                              · simp [dite_eq_left hi, ite_eq_left hact, hnone]
                              · simp [dite_eq_left hi, hnone]
                            · simp [dite_eq_left hi, ite_eq_right hact]
                          · simp [dite_eq_right hi]
                        simp_rw [hinner]
                        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                        by_cases hi : i.val < L
                        · by_cases hact : activeMask ⟨i.val, hi⟩ = true
                          · by_cases hnone : (if hr : 0 < r_cnt i then
                                (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                              else none).isSome = false
                            · simp [dite_eq_left hi, ite_eq_left hact, hnone]
                            · simp [dite_eq_left hi, hnone]
                          · simp [dite_eq_left hi, ite_eq_right hact]
                        · simp [dite_eq_right hi]
                      omega
                    have hcast : ((∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        if (if hr : 0 < r_cnt i then
                          (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                        else none).isSome = false then
                          r_cnt i else 0 else 0 else 0 : ℕ) : ℝ) =
                      ∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        if (if hr : 0 < r_cnt i then
                          (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                        else none).isSome = false then
                          (r_cnt i : ℝ) else 0 else 0 else 0 := by
                      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
                    rw [← hcast]; exact_mod_cast hnat
                  have hsum_split : (∑ i : Fin M₀, Q_inv2 ^ vc i *
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          if (if hr : 0 < r_cnt i then
                            (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                          else none).isSome then Q_inv2 else 1 else Q_inv2 else Q_inv2)) ≤
                      Q_inv2 * W_sum +
                      (W_sum / (M₀ : ℝ)) * ∑ i : Fin M₀, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        if (if hr : 0 < r_cnt i then
                          (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                        else none).isSome = false then
                          (r_cnt i : ℝ) else 0 else 0 else 0) := by
                    dsimp only [W_sum, wVec]
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_le_sum fun i _ => ?_
                    by_cases hi : i.val < L
                    · by_cases hact : activeMask ⟨i.val, hi⟩ = true
                      · by_cases hs : (if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none).isSome = true
                        · simp only [dite_eq_left hi, ite_eq_left hact, hs, ↓reduceIte, Bool.true_eq_false, mul_zero, add_zero]
                          linarith
                        · have hfalse : (if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none).isSome = false :=
                            Bool.eq_false_iff.mpr hs
                          simp only [dite_eq_left hi, ite_eq_left hact, hfalse, Bool.false_eq_true, ↓reduceIte, mul_one]
                          have hrc_eq : r_cnt i = pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i := by
                            dsimp only [r_cnt]; simp [hi, hact]
                          have hle_pc : wVec i ≤ (r_cnt i : ℝ) * W_sum / (M₀ : ℝ) := by
                            rw [hrc_eq]; simpa [hQ2_eq, wVec, W_sum] using hpc.1 i
                          have h1 : wVec i ≤ (W_sum / (M₀ : ℝ)) * (r_cnt i : ℝ) := by
                            linarith [show (r_cnt i : ℝ) * W_sum / (M₀ : ℝ) = (W_sum / (M₀ : ℝ)) * (r_cnt i : ℝ) by ring]
                          dsimp only [wVec, W_sum] at h1
                          linarith [mul_nonneg hQ2_pos.le (pow_nonneg hQ2_pos.le (vc i))]
                      · simp only [dite_eq_left hi, ite_eq_right hact, mul_zero, add_zero]; linarith
                    · simp only [dite_eq_right hi, mul_zero, add_zero]; linarith
                  exact hsum_split.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcard_ge (div_nonneg hW_pos.le (Nat.cast_nonneg M₀))))
                refine (probExpect_mono _ fun τr => (hinner_const τr).le.trans (hpt_w τr)).trans ?_
                rw [probExpect_add, probExpect_const, probExpect_smul]
                have hrt := (lem_retry_tree hn4 hM hm₀ hR2 P hrank_P P_round (fun q => by
                  dsimp only [P_round]; split_ifs with hi
                  · have := (Finset.mem_erase.mp (eL.symm ⟨_, hi⟩).2).2
                    rcases Finset.mem_image.mp this with ⟨j, _, hj⟩; exact ⟨j, hj.symm⟩
                  · exfalso; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hi] at this)
                  prm.a ha_pos ha_le8 ha_pow M₀ hM₀_lt hm₀_le ha_gt_2n h2H hH_le_4n k_cs hk1 hn_lt_8k p_round).2 ρ
                  (fun q => by
                    dsimp only [P_round, p_round]; split_ifs with hi
                    · have hact_i : activeMask ⟨(ePos.symm q).1.val, hi⟩ = true := by
                        by_contra hna; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hi, hna] at this
                      exact ⟨hpil_ok _, of_decide_eq_true hact_i⟩
                    · exfalso; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hi] at this)
                have hm₀_r : (m₀ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hm₀_le
                have hQ_m : (W_sum / (M₀ : ℝ)) * (Q_inv2 * (m₀ : ℝ)) ≤ 2 * Q_inv2 * W_sum := by
                  have hM0_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (by omega)
                  calc (W_sum / (M₀ : ℝ)) * (Q_inv2 * (m₀ : ℝ)) ≤ (W_sum / (M₀ : ℝ)) * (Q_inv2 * (2 * (M₀ : ℝ))) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm₀_r hQ2_pos.le) (div_nonneg hW_pos.le (Nat.cast_nonneg M₀))
                    _ = 2 * Q_inv2 * W_sum := by field_simp [hM0_pos.ne']
                have hmiss_bd : probExpect (AdaptiveBatchProtocol.transcriptLaw (pauliRoundProto P_round prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round) (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun τr => ((AdaptiveBatchProtocol.transcriptOut τr).missed.card : ℝ)) ≤ Q_inv2 * (m₀ : ℝ) := by
                  rw [← hQ2_eq]; exact hrt.1
                have hmul_bd : (W_sum / (M₀ : ℝ)) * probExpect (AdaptiveBatchProtocol.transcriptLaw
                      (pauliRoundProto P_round prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1 p_round)
                      (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun τr => ((AdaptiveBatchProtocol.transcriptOut τr).missed.card : ℝ)) ≤ 2 * Q_inv2 * W_sum :=
                  (mul_le_mul_of_nonneg_left hmiss_bd (div_nonneg hW_pos.le (Nat.cast_nonneg M₀))).trans hQ_m
                change Q_inv2 * W_sum + (W_sum / (M₀ : ℝ)) * probExpect _ _ ≤ 3 * Q_inv2 * W_sum
                linarith [hmul_bd]
              · -- `m₀ = 0`: no active labels (`activeMask l = false` for all `l`)!
                have hlp_eq := pauliVotingLoopProto_succ_neg labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀
                rw [probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                have hno_act : ∀ l : Fin L, activeMask l = false := by
                  intro l; by_contra hna
                  have htr : activeMask l = true := Bool.eq_true_of_not_eq_false hna
                  let i : Fin M₀ := ⟨l.val, lt_of_lt_of_le l.isLt (le_max_right 2 L)⟩
                  have hpc1 : 1 ≤ pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i := by
                    simpa [hQ2_eq, wVec] using hpc_pos i
                  have hge1 : 1 ≤ ∑ j : Fin M₀, if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then
                      pauliPositionCount M₀ (fun j' => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j') j else 0 else 0 := by
                    refine le_trans hpc1 (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
                    simp [i, htr]
                  exact hm₀ hge1
                rw [halt_probExpect (f := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                  halt_probExpect (f := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                simp only [Option.isSome_none]
                have h1 : ∀ i : Fin M₀, (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                    (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true).card = 1 := fun i => by
                  have hset : (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                      (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true) = {0} := by
                    ext s; by_cases hs0 : s = 0
                    · subst hs0; simp [hno_act]
                    · have h1 : ¬ s.val < 1 := by intro h; exact hs0 (Fin.ext (by change s.val = 0; omega))
                      simp [hs0]
                  rw [hset]; simp
                have hsum1 : (∑ i : Fin M₀, Q_inv2 ^ (vc i + (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 1 ∧
                    (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true).card)) =
                    ∑ i : Fin M₀, Q_inv2 ^ vc i * Q_inv2 :=
                  Finset.sum_congr rfl fun i _ => by rw [h1 i, pow_add, pow_one]
                have hsum0 : (∑ i : Fin M₀, Q_inv2 ^ (vc i + (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                    (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true).card)) =
                    ∑ i : Fin M₀, Q_inv2 ^ vc i :=
                  Finset.sum_congr rfl fun i _ => by
                    have h0 : (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < 0 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true) = ∅ := by
                      ext s; simp
                    rw [h0, Finset.card_empty, add_zero]
                rw [hsum1, hsum0, ← Finset.sum_mul]
                have hnn : 0 ≤ (∑ i : Fin M₀, Q_inv2 ^ vc i) * Q_inv2 :=
                  mul_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (by dsimp only [Q_inv2]; positivity) _) (by dsimp only [Q_inv2]; positivity)
                linarith
            · -- `k_r > 0`: write `k_r = k' + 1`, condition on round 0 and apply IH `ih nextCounts k'`!
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
              by_cases hm₀ : 1 ≤ ∑ i : Fin M₀, if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                  pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
              · have hlp_eq := pauliVotingLoopProto_succ_pos labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀
                rw [probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 2 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                rw [protoBind_probExpect_out (g := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                      ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 2 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    protoBind_probExpect_out (g := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                      ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    ← probExpect_smul]
                refine probExpect_mono _ fun τr => ?_
                let r_cnt : Fin M₀ → ℕ := fun i =>
                  if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i else 0 else 0
                let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin (∑ i : Fin M₀, r_cnt i) :=
                  Fintype.pauliRowsOfCardEq (by simp [Fintype.card_sigma])
                let roundVote : Fin L → Option Bool := fun l =>
                  if hl : l.val < M₀ then
                    let i : Fin M₀ := ⟨l.val, hl⟩
                    if hr : 0 < r_cnt i then
                      (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                    else none
                  else none
                let nextCounts : Fin M₀ → ℕ := fun i =>
                  vc i + if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true else true) then 1 else 0
                have hshift : ∀ (m_lim : ℕ) (τrest : AdaptiveBatchProtocol.Transcript (pauliVotingLoopProto labels prm.hExp hR2
                    prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts)),
                    (∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim + 1 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          (@Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote (AdaptiveBatchProtocol.transcriptOut τrest) s ⟨i.val, hi⟩).isSome
                        else true else true) = true).card)) =
                    (∑ i : Fin M₀, Q_inv2 ^ (nextCounts i +
                      (Finset.univ.filter fun s : Fin tLeft => s.val < m_lim ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩).isSome
                        else true else true) = true).card)) := by
                  intro m_lim τrest
                  refine Finset.sum_congr rfl fun i _ => ?_
                  congr 1
                  let S_tail : Finset (Fin tLeft) := Finset.univ.filter fun s : Fin tLeft => s.val < m_lim ∧
                    (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩).isSome else true else true) = true
                  let S_all : Finset (Fin (tLeft + 1)) := Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim + 1 ∧
                    (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      (@Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote (AdaptiveBatchProtocol.transcriptOut τrest) s ⟨i.val, hi⟩).isSome else true else true) = true
                  have hcard_split : S_all.card = (if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      (roundVote ⟨i.val, hi⟩).isSome else true else true) = true then 1 else 0) + S_tail.card := by
                    by_cases hb0 : (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                        (roundVote ⟨i.val, hi⟩).isSome else true else true) = true
                    · have hset : S_all = insert 0 (S_tail.image Fin.succ) := by
                        ext s; refine Fin.cases ?_ (fun s' => ?_) s
                        · simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                            Finset.mem_image, Fin.val_zero, Nat.zero_lt_succ, Fin.cons_zero, hb0, true_or]
                        · simp only [S_all, S_tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                            Finset.mem_image, Fin.val_succ, Nat.succ_lt_succ_iff, Fin.cons_succ, Fin.succ_ne_zero,
                            false_or, Fin.succ_inj, exists_eq_right]
                      rw [hset, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
                        Finset.card_image_of_injective _ (Fin.succ_injective tLeft), ite_eq_left hb0]; omega
                    · have hset : S_all = S_tail.image Fin.succ := by
                        ext s; refine Fin.cases ?_ (fun s' => ?_) s
                        · simp only [S_all, Finset.mem_filter, Finset.mem_univ, Finset.mem_image,
                            Fin.val_zero, Nat.zero_lt_succ, Fin.cons_zero, hb0, Fin.succ_ne_zero,
                            and_false, exists_false, Bool.false_eq_true]
                        · simp only [S_all, S_tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                            Fin.val_succ, Nat.succ_lt_succ_iff, Fin.cons_succ, Fin.succ_inj, exists_eq_right]
                      rw [hset, Finset.card_image_of_injective _ (Fin.succ_injective tLeft), ite_eq_right hb0]; omega
                  change vc i + S_all.card = nextCounts i + S_tail.card
                  dsimp only [nextCounts]; rw [hcard_split]; omega
                have hmap_eq : ∀ m_lim,
                    probExpect (AdaptiveBatchProtocol.transcriptLaw (protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                      (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts))
                      (AdaptiveBatchProtocol.iidSupply ρ))
                      (fun τm => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim + 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (AdaptiveBatchProtocol.transcriptOut τm s ⟨i.val, hi⟩).isSome else true else true) = true).card)) =
                    probExpect (AdaptiveBatchProtocol.transcriptLaw
                      (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts)
                      (AdaptiveBatchProtocol.iidSupply ρ))
                      (fun τrest => ∑ i : Fin M₀, Q_inv2 ^ (nextCounts i +
                        (Finset.univ.filter fun s : Fin tLeft => s.val < m_lim ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                            (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩).isSome else true else true) = true).card)) := fun m_lim => by
                  rw [protoMap_probExpect_out (h := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim + 1 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                  exact Finset.sum_congr rfl fun τrest _ => congrArg _ (hshift m_lim τrest)
                rw [hmap_eq (k' + 1), hmap_eq k']
                exact ih nextCounts k' (by omega)
              · have hlp_eq := pauliVotingLoopProto_succ_neg labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀
                rw [probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 2 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                    probExpect_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                      (fun out => ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                        (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 1 ∧
                          (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                rw [halt_probExpect (f := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 2 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card)),
                  halt_probExpect (f := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∑ i : Fin M₀, Q_inv2 ^ (vc i +
                      (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < k' + 1 ∧
                        (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then (out s ⟨i.val, hi⟩).isSome else true else true) = true).card))]
                simp only [Option.isSome_none]
                have hno_act : ∀ l : Fin L, activeMask l = false := by
                  intro l; by_contra hna
                  have htr : activeMask l = true := Bool.eq_true_of_not_eq_false hna
                  let i : Fin M₀ := ⟨l.val, lt_of_lt_of_le l.isLt (le_max_right 2 L)⟩
                  have hpc1 : 1 ≤ pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j) i := by
                    simpa [hQ2_eq, wVec] using hpc_pos i
                  have hge1 : 1 ≤ ∑ j : Fin M₀, if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then
                      pauliPositionCount M₀ (fun j' => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j') j else 0 else 0 := by
                    refine le_trans hpc1 (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
                    simp [i, htr]
                  exact hm₀ hge1
                have hcard_m : ∀ (m_lim : ℕ), m_lim ≤ tLeft + 1 → ∀ i : Fin M₀,
                    (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim ∧
                      (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true).card = m_lim := by
                  intro m_lim hm i
                  have h1 : (Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim ∧
                      (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then false else true else true) = true) =
                      Finset.univ.filter fun s : Fin (tLeft + 1) => s.val < m_lim := by
                    ext s; simp [hno_act]
                  rw [h1]
                  let e : Fin m_lim ≃ {s : Fin (tLeft + 1) // s.val < m_lim} :=
                    { toFun := fun x => ⟨⟨x.val, lt_of_lt_of_le x.isLt hm⟩, x.isLt⟩
                      invFun := fun ⟨s, hs⟩ => ⟨s.val, hs⟩
                      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
                  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
                simp_rw [hcard_m (k' + 2) (by omega), hcard_m (k' + 1) (by omega)]
                have hterm : ∀ x : Fin M₀, Q_inv2 ^ (vc x + (k' + 2)) = Q_inv2 * Q_inv2 ^ (vc x + (k' + 1)) := fun x => by
                  rw [pow_add, pow_add, pow_succ']; ring
                simp_rw [hterm]
                rw [← Finset.mul_sum]
                have hnn : 0 ≤ Q_inv2 * ∑ i : Fin M₀, Q_inv2 ^ (vc i + (k' + 1)) :=
                  mul_nonneg (by dsimp only [Q_inv2]; positivity)
                    (Finset.sum_nonneg fun _ _ => pow_nonneg (by dsimp only [Q_inv2]; positivity) _)
                linarith
        -- Sequential wrong-vote subset bound by induction on `tLeft`!
        have hwrong_ind : ∀ (tLeft : ℕ) (vc : Fin M₀ → ℕ) (i : Fin M₀) (S : Finset (Fin tLeft)),
            probEvent (AdaptiveBatchProtocol.transcriptLaw
                (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc)
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                decide (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true) ≤
            ((2 : ℝ) ^ (-(100 * (prm.ν : ℤ)))) ^ S.card := by
          intro tLeft; induction tLeft with
          | zero =>
            intro vc i S
            have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
            subst hS; simp [probEvent_le_one]
          | succ tLeft ih =>
            intro vc i S
            by_cases hm₀ : 1 ≤ ∑ j : Fin M₀, if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then
                pauliPositionCount M₀ (fun j' => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j') j else 0 else 0
            · have hlp_eq := pauliVotingLoopProto_succ_pos labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀
              rw [probEvent_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                    (fun out => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true),
                  protoBind_probEvent_out (E := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true)]
              let S_tail : Finset (Fin tLeft) := Finset.univ.filter fun s : Fin tLeft => s.succ ∈ S
              by_cases h0 : (0 : Fin (tLeft + 1)) ∈ S
              · have hcardS : S.card = S_tail.card + 1 := by
                  have hdisj : S = insert 0 (S_tail.image Fin.succ) := by
                    ext s; refine Fin.cases ?_ (fun s' => ?_) s
                    · simp [h0]
                    · simp [S_tail]
                  rw [hdisj, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
                    Finset.card_image_of_injective _ (Fin.succ_injective tLeft)]
                rw [hcardS, pow_succ']
                let r_cnt : Fin M₀ → ℕ := fun j =>
                  if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then
                    pauliPositionCount M₀ (fun j' => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j') j else 0 else 0
                let ePos : (Σ j : Fin M₀, Fin (r_cnt j)) ≃ Fin (∑ j : Fin M₀, r_cnt j) :=
                  Fintype.pauliRowsOfCardEq (by simp [Fintype.card_sigma])
                have hinner : ∀ τr : AdaptiveBatchProtocol.Transcript (pauliRoundProto
                    (fun q : Fin (∑ j : Fin M₀, r_cnt j) =>
                      if hj : (ePos.symm q).1.val < L then labels ⟨(ePos.symm q).1.val, hj⟩ else pauliId n)
                    prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow hm₀ k_cs hk1
                    (fun q : Fin (∑ j : Fin M₀, r_cnt j) =>
                      if hj : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hj⟩ else 1)),
                    let roundVote : Fin L → Option Bool := fun l =>
                      if hl : l.val < M₀ then
                        let i' : Fin M₀ := ⟨l.val, hl⟩
                        if hr : 0 < r_cnt i' then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i', ⟨0, hr⟩⟩)
                        else none
                      else none
                    let nextCounts : Fin M₀ → ℕ := fun i' =>
                      vc i' + if (if hi : i'.val < L then if activeMask ⟨i'.val, hi⟩ = true then (roundVote ⟨i'.val, hi⟩).isSome else true else true) then 1 else 0
                    probEvent (AdaptiveBatchProtocol.transcriptLaw
                        (protoMap (fun rest => @Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote rest)
                          (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts))
                        (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun τrest => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (AdaptiveBatchProtocol.transcriptOut τrest s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true) ≤
                    (if (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide ((if hr : 0 < r_cnt i then
                        (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none) =
                        some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true then (1 : ℝ) else 0) *
                    ((2 : ℝ) ^ (-(100 * (prm.ν : ℤ)))) ^ S_tail.card := by
                  intro τr roundVote nextCounts
                  rw [protoMap_probEvent_out (E := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                    ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true)]
                  by_cases hwr0 : (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide ((if hr : 0 < r_cnt i then
                        (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩) else none) =
                        some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true
                  · rw [ite_eq_left hwr0, one_mul]
                    refine (probEvent_mono _ fun τrest hall s hs => ?_).trans (ih nextCounts i S_tail)
                    have hs' := hall s.succ (Finset.mem_filter.mp hs).2
                    simpa [Fin.cons_succ] using hs'
                  · rw [ite_eq_right hwr0, zero_mul]
                    have h0_ev : probEvent (AdaptiveBatchProtocol.transcriptLaw
                        (pauliVotingLoopProto labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft nextCounts)
                        (AdaptiveBatchProtocol.iidSupply ρ))
                        (fun τrest => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                          decide (@Fin.cons tLeft (fun _ => Fin L → Option Bool) roundVote (AdaptiveBatchProtocol.transcriptOut τrest) s ⟨i.val, hi⟩ =
                            some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true) = 0 := by
                      refine Finset.sum_eq_zero fun τrest hτ => ?_
                      exfalso; have hall := (Finset.mem_filter.mp hτ).2
                      exact hwr0 (by simpa [Fin.cons_zero, roundVote, dite_eq_left i.isLt] using hall 0 h0)
                    rw [h0_ev]
                refine (probExpect_mono _ hinner).trans ?_
                rw [probExpect_mul_const, ← probEvent_eq_expect]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                by_cases hi : i.val < L
                · by_cases hact : activeMask ⟨i.val, hi⟩ = true
                  · let w_vc : Fin M₀ → ℝ := fun j => ((2 : ℝ) ^ (-(2 * (2 ^ prm.hExp : ℤ)))) ^ vc j
                    have hw_nn : ∀ j : Fin M₀, 0 ≤ w_vc j := fun _ => by dsimp only [w_vc]; positivity
                    have hW_pos : 0 < ∑ j : Fin M₀, w_vc j :=
                      lt_of_lt_of_le (by dsimp only [w_vc]; positivity) (Finset.single_le_sum (fun j _ => hw_nn j) (Finset.mem_univ i))
                    have hpc_i := pauliPositionCount_spec (show 1 ≤ M₀ by omega) w_vc hw_nn hW_pos
                    have hpos_i : 0 < pauliPositionCount M₀ w_vc i := by
                      have h1 := hpc_i.1 i
                      have hw_pos : 0 < w_vc i := by dsimp only [w_vc]; positivity
                      by_contra h0; have hz : pauliPositionCount M₀ w_vc i = 0 := by omega
                      rw [hz] at h1; simp at h1; linarith
                    have hm₀_le : (∑ j : Fin M₀, if hj : j.val < L then if activeMask ⟨j.val, hj⟩ = true then pauliPositionCount M₀ w_vc j else 0 else 0) ≤ 2 * M₀ :=
                      (Finset.sum_le_sum fun j _ => by split_ifs <;> omega).trans hpc_i.2
                    let P_r : Fin (∑ j : Fin M₀, r_cnt j) → PauliString n := fun q =>
                      if hj : (ePos.symm q).1.val < L then labels ⟨(ePos.symm q).1.val, hj⟩ else pauliId n
                    let p_r : Fin (∑ j : Fin M₀, r_cnt j) → ℝ := fun q =>
                      if hj : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hj⟩ else 1
                    have hrt := (lem_retry_tree hn4 hM hm₀ hR2 P hrank_P P_r (fun q => by
                      dsimp only [P_r]; split_ifs with hj
                      · have := (Finset.mem_erase.mp (eL.symm ⟨_, hj⟩).2).2
                        rcases Finset.mem_image.mp this with ⟨j', _, hj'⟩; exact ⟨j', hj'.symm⟩
                      · exfalso; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hj] at this)
                      prm.a ha_pos ha_le8 ha_pow M₀ hM₀_lt hm₀_le ha_gt_2n h2H hH_le_4n k_cs hk1 hn_lt_8k p_r).2 ρ
                      (fun q => by
                        dsimp only [P_r, p_r]; split_ifs with hj
                        · have hact_j : activeMask ⟨(ePos.symm q).1.val, hj⟩ = true := by
                            by_contra hna; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hj, hna] at this
                          exact ⟨hpil_ok _, of_decide_eq_true hact_j⟩
                        · exfalso; have := (ePos.symm q).2.isLt; dsimp only [r_cnt] at this; simp [hj] at this)
                    have hpos_r : 0 < r_cnt i := by
                      dsimp only [r_cnt]; rw [dite_eq_left hi, ite_eq_left hact]; exact hpos_i
                    have hwr := hrt.2 (ePos ⟨i, ⟨0, hpos_r⟩⟩)
                    simp only [dite_eq_left hi, ite_eq_left hact, dite_eq_left hpos_r, decide_eq_true_eq]
                    simpa [P_r, hi, hν_eq, bLab, Equiv.symm_apply_apply] using hwr
                  · simp [hi, hact, probEvent]; positivity
                · simp [hi, probEvent]; positivity
              · have hcardS : S.card = S_tail.card := by
                  have hdisj : S = S_tail.image Fin.succ := by
                    ext s; refine Fin.cases ?_ (fun s' => ?_) s
                    · simp [h0, Fin.succ_ne_zero]
                    · simp [S_tail]
                  rw [hdisj, Finset.card_image_of_injective _ (Fin.succ_injective tLeft)]
                rw [hcardS]
                refine (probExpect_mono _ fun τr => ?_).trans_eq (probExpect_const _ _)
                dsimp only
                rw [protoMap_probEvent_out (E := fun out : Fin (tLeft + 1) → Fin L → Option Bool =>
                  ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                    decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true)]
                refine (probEvent_mono _ fun τrest hall s hs => ?_).trans (ih _ i S_tail)
                simpa [Fin.cons_succ] using hall s.succ (Finset.mem_filter.mp hs).2
            · have hlp_eq := pauliVotingLoopProto_succ_neg labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask tLeft vc hm₀
              rw [probEvent_eq_of_proto_eq hlp_eq (AdaptiveBatchProtocol.iidSupply ρ)
                    (fun out => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (out s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true)]
              by_cases hS : S.Nonempty
              · rcases hS with ⟨s₀, hs₀⟩
                have h0 : probEvent (AdaptiveBatchProtocol.transcriptLaw
                      (AdaptiveBatchProtocol.halt (B := 2) (fun (_ : Fin (tLeft + 1)) (_ : Fin L) => (none : Option Bool)))
                      (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun τ => ∀ s ∈ S, (if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then
                      decide (AdaptiveBatchProtocol.transcriptOut τ s ⟨i.val, hi⟩ = some (decide (bLab ⟨i.val, hi⟩ < 0))) else false else false) = true) = 0 := by
                  refine Finset.sum_eq_zero fun τ hτ => ?_
                  exfalso; have := (Finset.mem_filter.mp hτ).2 s₀ hs₀
                  simp [AdaptiveBatchProtocol.transcriptOut] at this
                rw [h0]; positivity
              · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, pow_zero]
                exact probEvent_le_one _ _
        -- Assemble `RoundSpec` and invoke `prop_pauli_run_of_round`!
        let rSpec : RoundSpec (AdaptiveBatchProtocol.Transcript loopP) M₀ prm.J prm.ν T :=
          { μ := AdaptiveBatchProtocol.transcriptLaw loopP (AdaptiveBatchProtocol.iidSupply ρ)
            voted := votedFn
            wrongVote := wrongFn
            hwrong_implies_voted := fun τ t' i hwr => by
              dsimp only [votedFn, wrongFn] at hwr ⊢
              split_ifs at hwr ⊢ with hi hact
              · rw [decide_eq_true_eq] at hwr; simp [hwr]
            hweight_step := fun t' => by
              simpa [votedFn, loopP] using hweight_ind T (fun _ : Fin M₀ => 0) t'.val t'.isLt
            hwrong_subset := fun i S hS => by
              simpa [wrongFn, loopP, hS] using hwrong_ind T (fun _ : Fin M₀ => 0) i S }
        have hrun := (prop_pauli_run_of_round (show 1 ≤ M₀ by omega) hJ_ge1 hν_ge4 hMJ hνT h4T rSpec).2.2.1
        refine (probEvent_mono _ fun τ ⟨i, hi⟩ => ?_).trans hrun
        by_cases hId : P i = pauliId n
        · exfalso
          have h1 : ρ.exp_val (pauliHerm (P i)) = 1 := by rw [hId]; exact pauliHerm_pauliId_exp_val ρ
          simp only [dite_eq_left hId, h1, sub_self, abs_zero] at hi; linarith
        · have hmem : P i ∈ labelSet := Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
          let l : Fin L := eL ⟨P i, hmem⟩
          have hlab : labels l = P i := by simp [labels, l, eL]
          have hscr5 := hscr.2.2.2.2 l (p_pilot l) (by simpa [singleTestOp] using hpil_ok l)
          by_cases hact : activeMask l = false
          · exfalso
            have hp_lt : p_pilot l < 2 * prm.a ^ 2 := by
              have : ¬ (2 * prm.a ^ 2 ≤ p_pilot l) := by simpa [activeMask, decide_eq_false_iff_not] using hact
              exact lt_of_not_ge this
            have hmu := (hscr5.1 hp_lt).2
            rw [dite_eq_right hId] at hi
            dsimp only at hi
            have heL_eq : eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩ = l := rfl
            rw [heL_eq, hact] at hi
            simp only [↓reduceIte, zero_sub, abs_neg, ← hlab] at hi
            linarith [min_le_left ε (1 / 2 : ℝ)]
          · have hact_t : activeMask l = true := Bool.eq_true_of_not_eq_false hact
            have hp_ge : 2 * prm.a ^ 2 ≤ p_pilot l := by
              simpa [activeMask, decide_eq_true_eq] using hact_t
            have h5 := hscr5.2 hp_ge
            let idx : Fin M₀ := ⟨l.val, lt_of_lt_of_le l.isLt (le_max_right 2 L)⟩
            refine ⟨idx, ?_⟩
            by_contra hgood; push Not at hgood
            rcases hgood with ⟨hv_ge, hwr_lt⟩
            let posVotes := (Finset.univ.filter fun t' : Fin T => AdaptiveBatchProtocol.transcriptOut τ t' l = some true).card
            let negVotes := (Finset.univ.filter fun t' : Fin T => AdaptiveBatchProtocol.transcriptOut τ t' l = some false).card
            have hv_eq : (Finset.univ.filter fun t' : Fin T => rSpec.voted τ t' idx = true).card = posVotes + negVotes := by
              have hdisj : Disjoint
                  (Finset.univ.filter fun t' : Fin T => AdaptiveBatchProtocol.transcriptOut τ t' l = some true)
                  (Finset.univ.filter fun t' : Fin T => AdaptiveBatchProtocol.transcriptOut τ t' l = some false) :=
                Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
              rw [← Finset.card_union_of_disjoint hdisj]
              congr 1; ext t'
              simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, rSpec, votedFn,
                idx, dite_eq_left l.isLt, hact_t, ↓reduceIte]
              cases AdaptiveBatchProtocol.transcriptOut τ t' l with
              | none => simp
              | some b => cases b <;> simp
            have hsgn_eq : (if negVotes ≤ posVotes then (1 : ℝ) else -1) =
                (if 0 ≤ ρ.exp_val ((1 / 2 : ℝ) • pauliHerm (labels l)) then (1 : ℝ) else -1) := by
              by_cases hb0 : 0 ≤ bLab l
              · have hnotlt : ¬ bLab l < 0 := not_lt.mpr hb0
                have hwr_eq : (Finset.univ.filter fun t' : Fin T => rSpec.wrongVote τ t' idx = true).card = negVotes := by
                  congr 1; ext t'
                  simp [rSpec, wrongFn, idx, dite_eq_left l.isLt, hact_t, hnotlt]
                have hneg_lt_pos : negVotes < posVotes := by omega
                rw [ite_eq_left hneg_lt_pos.le, ite_eq_left (by simpa [bLab, singleTestOp] using hb0)]
              · have hlt : bLab l < 0 := lt_of_not_ge hb0
                have hwr_eq : (Finset.univ.filter fun t' : Fin T => rSpec.wrongVote τ t' idx = true).card = posVotes := by
                  congr 1; ext t'
                  simp [rSpec, wrongFn, idx, dite_eq_left l.isLt, hact_t, hlt]
                have hpos_lt_neg : posVotes < negVotes := by omega
                rw [ite_eq_right (not_le.mpr hpos_lt_neg), ite_eq_right (by simpa [bLab, singleTestOp] using hb0)]
            rw [dite_eq_right hId] at hi
            dsimp only at hi
            have heL_eq : eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩ = l := rfl
            rw [heL_eq, hact_t] at hi
            simp only [Bool.true_eq_false, ↓reduceIte, ← hlab] at hi
            change ε < |(if negVotes ≤ posVotes then (1 : ℝ) else -1) *
              (prm.a * (Int.floor (2 * Real.sqrt (p_pilot l) / prm.a) : ℝ)) - ρ.exp_val (pauliHerm (labels l))| at hi
            rw [hsgn_eq] at hi
            linarith [h5.2.2.2, min_le_left ε (1 / 2 : ℝ)]
      -- Combine pilot failure (`< 2^(-8 J)`) + conditioned voting failure (`≤ 2^(-8 J)`)!
      have hsplit : ∀ (τp : AdaptiveBatchProtocol.Transcript (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n))),
          let p_pilot : Fin L → ℝ := fun l =>
            (pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J),
              bellPauliSign (labels l) (AdaptiveBatchProtocol.transcriptOut τp s') / 4
          let activeMask : Fin L → Bool := fun l => decide (2 * prm.a ^ 2 ≤ p_pilot l)
          probEvent (AdaptiveBatchProtocol.transcriptLaw (protoMap (fun (roundVotes : Fin T → Fin L → Option Bool) (i : Fin M) =>
                if hId : P i = pauliId n then (1 : ℝ)
                else
                  let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
                  if activeMask l = false then 0
                  else
                    let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
                    let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
                    let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
                    sgn * (prm.a * (Int.floor (2 * Real.sqrt (p_pilot l) / prm.a) : ℝ)))
              (pauliVotingLoopProto labels prm.hExp hR2
                prm.a ha_pos ha_le8 ha_pow k_cs hk1 p_pilot activeMask T (fun _ : Fin M₀ => 0)))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ₂ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ₂ i - ρ.exp_val (pauliHerm (P i))|) ≤
          (if ∃ l : Fin L, pauliEta0 * prm.a ^ 2 ≤
              |p_pilot l - (ρ.exp_val (singleTestOp (labels l))) ^ 2| then (1 : ℝ) else 0) +
          (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) := fun τp => by
        dsimp only
        by_cases hbad : ∃ l : Fin L, pauliEta0 * prm.a ^ 2 ≤
            |(pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J),
              bellPauliSign (labels l) (AdaptiveBatchProtocol.transcriptOut τp s') / 4 -
              (ρ.exp_val (singleTestOp (labels l))) ^ 2|
        · rw [ite_eq_left hbad]
          exact (probEvent_le_one _ _).trans (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) by positivity])
        · rw [ite_eq_right hbad, zero_add]
          push Not at hbad
          exact hpilot_ok_bound (AdaptiveBatchProtocol.transcriptOut τp) (fun l => (hbad l).le)
      refine (probExpect_mono _ hsplit).trans ?_
      rw [probExpect_add, probExpect_const, ← probEvent_eq_expect]
      have hout_pil : AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n))
            (AdaptiveBatchProtocol.iidSupply ρ) =
          probProdPi fun _ : Fin (pauliV prm.a prm.J) => (bellPOVM n).measure (ρ ⊗ᴹ ρ) := by
        rw [protoRepeat_outputLaw]
        exact congrArg probProdPi (funext fun _ => twoCopyStep_outputLaw (bellPOVM n) ρ)
      have hpil_prob : probEvent (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τp => ∃ l : Fin L, pauliEta0 * prm.a ^ 2 ≤
            |(pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J),
              bellPauliSign (labels l) (AdaptiveBatchProtocol.transcriptOut τp s') / 4 -
              (ρ.exp_val (singleTestOp (labels l))) ^ 2|) <
          (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) := by
        let badPil : (Fin (pauliV prm.a prm.J) → (Fin n → Qubit × Qubit)) → Prop := fun xs =>
          ∃ l : Fin L, pauliEta0 * prm.a ^ 2 ≤
            |(pauliV prm.a prm.J : ℝ)⁻¹ * ∑ s' : Fin (pauliV prm.a prm.J),
              bellPauliSign (labels l) (xs s') / 4 - (ρ.exp_val (singleTestOp (labels l))) ^ 2|
        have hrew : probEvent (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n))
              (AdaptiveBatchProtocol.iidSupply ρ)) (fun τp => badPil (AdaptiveBatchProtocol.transcriptOut τp)) =
            probEvent (AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV prm.a prm.J) (bellPilotStep n))
              (AdaptiveBatchProtocol.iidSupply ρ)) badPil := by
          rw [probEvent_eq_expect, probEvent_eq_expect, AdaptiveBatchProtocol.outputLaw,
            probExpect_map (f := fun xs => if badPil xs then (1 : ℝ) else 0)]
        change probEvent _ (fun τp => badPil (AdaptiveBatchProtocol.transcriptOut τp)) < _
        rw [hrew, hout_pil]
        simpa [badPil, singleTestOp] using hscr.2.2.2.1.2
      rw [hpow_z]
      linarith [hpil_prob, show (0 : ℝ) < (2 : ℝ) ^ (-(8 * (prm.J : ℝ))) by positivity]

end PauliRunProof

end WUP.PauliTomography
