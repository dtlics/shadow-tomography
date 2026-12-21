import WUP.PauliTomography.MainCore

/-!
# Pauli Shadow Tomography — Compiled Primitives (WUP.PauliTomography.CompiledCore)

Sections 5B.1–5B.3 (`app_pauli_gates.tex:1–45`): event-level TV combinators (`ProtoOutTVLe`),
rounded offset-cell & psi-coin distributions, Clifford+T CountSketch slot compilation
(`compiledSlotWord`, `compiledMultiSlotPOVM`, `compiledMultiSlotPOVM_tvDist_le`), midpoint
stopping-quadrature Bell comparison (`leftStopping_midpoint_tvDist_le`,
`compiledLeftSlotReplayProto`), and `CompiledPauliSavedCircuit` readout & Bell-compare specs.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 5B: Main Theorem 1 — Compiled (`app_pauli_gates.tex:1–78`) -/

section MainTheorem1Compiled

/-! ### 5B.1 Event-Level Total-Variation Combinators (`ProtoOutTVLe`) -/

/-- Event-level total variation bound `≤ ε` between two `AdaptiveBatchProtocol`s whose outputs
    are related via `π : Out₁ → Out₂` (requires NO `[Fintype Out]`, so works directly for
    protocols returning circuits, states, or real-valued estimates). -/
def ProtoOutTVLe {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (π : Out₁ → Out₂) (P₁ : AdaptiveBatchProtocol d Out₁ B) (P₂ : AdaptiveBatchProtocol d Out₂ B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (ε : ℝ) : Prop :=
  ∀ (f : Out₂ → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    |probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
        (fun τ => f (π (AdaptiveBatchProtocol.transcriptOut τ))) -
     probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup)
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ ε

lemma ProtoOutTVLe.refl {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (sup : AdaptiveBatchProtocol.BatchSupply d B) :
    ProtoOutTVLe id P P sup 0 := by
  intro f _ _; simp

lemma ProtoOutTVLe.mono {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {π : Out₁ → Out₂} {P₁ : AdaptiveBatchProtocol d Out₁ B} {P₂ : AdaptiveBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε₁ ε₂ : ℝ}
    (h : ProtoOutTVLe π P₁ P₂ sup ε₁) (hle : ε₁ ≤ ε₂) :
    ProtoOutTVLe π P₁ P₂ sup ε₂ :=
  fun f hf0 hf1 => (h f hf0 hf1).trans hle

lemma ProtoOutTVLe.of_proto_eq {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {π : Out₁ → Out₂} {P₁ P₁' : AdaptiveBatchProtocol d Out₁ B}
    {P₂ P₂' : AdaptiveBatchProtocol d Out₂ B} {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h1 : P₁ = P₁') (h2 : P₂ = P₂') (h : ProtoOutTVLe π P₁' P₂' sup ε) :
    ProtoOutTVLe π P₁ P₂ sup ε := by
  subst h1; subst h2; exact h

lemma ProtoOutTVLe.probEvent_le {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {π : Out₁ → Out₂} {P₁ : AdaptiveBatchProtocol d Out₁ B} {P₂ : AdaptiveBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : ProtoOutTVLe π P₁ P₂ sup ε) (E : Out₂ → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
      (fun τ => E (π (AdaptiveBatchProtocol.transcriptOut τ))) ≤
    probEvent (AdaptiveBatchProtocol.transcriptLaw P₂ sup)
      (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) + ε := by
  have h1 := h (fun x => if E x then (1 : ℝ) else 0)
    (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)
  rw [← probEvent_eq_expect, ← probEvent_eq_expect] at h1
  linarith [(abs_sub_le_iff.mp h1).1]

lemma probExpect_diff_le_tvDist {α : Type*} [Fintype α] (p q : ProbDistribution α)
    (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |probExpect p f - probExpect q f| ≤ tvDist p q := by
  have hsum0 : ∑ x : α, ((p x : ℝ) - (q x : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, p.normalized, q.normalized, sub_self]
  have hshift : probExpect p f - probExpect q f =
      ∑ x : α, ((p x : ℝ) - (q x : ℝ)) * (f x - 1 / 2) := by
    unfold probExpect
    rw [← Finset.sum_sub_distrib]
    have h1 : ∑ x : α, ((p x : ℝ) * f x - (q x : ℝ) * f x) -
        ∑ x : α, ((p x : ℝ) - (q x : ℝ)) * (1 / 2) =
        ∑ x : α, ((p x : ℝ) - (q x : ℝ)) * (f x - 1 / 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [← Finset.sum_mul, hsum0, zero_mul, sub_zero] at h1
    exact h1
  rw [hshift]
  unfold tvDist
  calc |∑ x : α, ((p x : ℝ) - (q x : ℝ)) * (f x - 1 / 2)|
      ≤ ∑ x : α, |((p x : ℝ) - (q x : ℝ)) * (f x - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : α, |(p x : ℝ) - (q x : ℝ)| * (1 / 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]; constructor <;> linarith [hf0 x, hf1 x]
    _ = (1 / 2 : ℝ) * ∑ x : α, |(p x : ℝ) - (q x : ℝ)| := by
        rw [← Finset.sum_mul, mul_comm]

lemma ProtoOutTVLe.of_tvDist {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (htv : tvDist (AdaptiveBatchProtocol.outputLaw P₁ sup) (AdaptiveBatchProtocol.outputLaw P₂ sup) ≤ ε) :
    ProtoOutTVLe id P₁ P₂ sup ε := by
  intro f hf0 hf1
  change |probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) -
    probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ ε
  rw [probExpect_transcript_eq_output, probExpect_transcript_eq_output]
  exact (probExpect_diff_le_tvDist _ _ f hf0 hf1).trans htv

lemma ProtoOutTVLe.protoMap {d Out₁ Out₂ Out₁' Out₂' : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {π : Out₁ → Out₂} {π' : Out₁' → Out₂'} {g₁ : Out₁ → Out₁'} {g₂ : Out₂ → Out₂'}
    {P₁ : AdaptiveBatchProtocol d Out₁ B} {P₂ : AdaptiveBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : ProtoOutTVLe π P₁ P₂ sup ε) (hcomm : ∀ x, π' (g₁ x) = g₂ (π x)) :
    ProtoOutTVLe π' (protoMap g₁ P₁) (protoMap g₂ P₂) sup ε := by
  intro f hf0 hf1
  rw [protoMap_probExpect_out (h := fun y => f (π' y)), protoMap_probExpect_out (h := f)]
  have heq : (fun τ : AdaptiveBatchProtocol.Transcript P₁ => f (π' (g₁ (AdaptiveBatchProtocol.transcriptOut τ)))) =
      fun τ => (f ∘ g₂) (π (AdaptiveBatchProtocol.transcriptOut τ)) :=
    funext fun τ => by simp [Function.comp, hcomm]
  rw [heq]
  exact h (f ∘ g₂) (fun x => hf0 (g₂ x)) (fun x => hf1 (g₂ x))

lemma ProtoOutTVLe.protoBind {d α₁ α₂ β₁ β₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {πα : α₁ → α₂} {πβ : β₁ → β₂}
    {P₁ : AdaptiveBatchProtocol d α₁ B} {P₂ : AdaptiveBatchProtocol d α₂ B}
    {K₁ : α₁ → AdaptiveBatchProtocol d β₁ B} {K₂ : α₂ → AdaptiveBatchProtocol d β₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε₁ ε₂ : ℝ}
    (hP : ProtoOutTVLe πα P₁ P₂ sup ε₁)
    (hK : ∀ τ₁ : AdaptiveBatchProtocol.Transcript P₁,
      ProtoOutTVLe πβ (K₁ (AdaptiveBatchProtocol.transcriptOut τ₁))
        (K₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁))) sup ε₂) :
    ProtoOutTVLe πβ (protoBind P₁ K₁) (protoBind P₂ K₂) sup (ε₁ + ε₂) := by
  intro f hf0 hf1
  rw [protoBind_probExpect_out (g := fun y => f (πβ y)), protoBind_probExpect_out (g := f)]
  let g₁ : α₁ → ℝ := fun x₁ =>
    probExpect (AdaptiveBatchProtocol.transcriptLaw (K₁ x₁) sup) (fun τ₂ => f (πβ (AdaptiveBatchProtocol.transcriptOut τ₂)))
  let g₂ : α₂ → ℝ := fun x₂ =>
    probExpect (AdaptiveBatchProtocol.transcriptLaw (K₂ x₂) sup) (fun τ₂ => f (AdaptiveBatchProtocol.transcriptOut τ₂))
  have hg₂_0 : ∀ x₂, 0 ≤ g₂ x₂ := fun x₂ =>
    probExpect_nonneg _ (fun τ₂ => hf0 (AdaptiveBatchProtocol.transcriptOut τ₂))
  have hg₂_1 : ∀ x₂, g₂ x₂ ≤ 1 := fun x₂ =>
    (probExpect_mono _ (fun τ₂ => hf1 (AdaptiveBatchProtocol.transcriptOut τ₂))).trans_eq (probExpect_const _ 1)
  have hpart1 : |probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
        (fun τ₁ => g₁ (AdaptiveBatchProtocol.transcriptOut τ₁)) -
      probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
        (fun τ₁ => g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁)))| ≤ ε₂ := by
    have hsub : probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
          (fun τ₁ => g₁ (AdaptiveBatchProtocol.transcriptOut τ₁)) -
        probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
          (fun τ₁ => g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁))) =
        probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
          (fun τ₁ => g₁ (AdaptiveBatchProtocol.transcriptOut τ₁) - g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁))) := by
      unfold probExpect; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ₁ _ => by ring
    rw [hsub]
    unfold probExpect
    calc |∑ τ₁, (AdaptiveBatchProtocol.transcriptLaw P₁ sup τ₁ : ℝ) *
            (g₁ (AdaptiveBatchProtocol.transcriptOut τ₁) - g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁)))|
        ≤ ∑ τ₁, |(AdaptiveBatchProtocol.transcriptLaw P₁ sup τ₁ : ℝ) *
            (g₁ (AdaptiveBatchProtocol.transcriptOut τ₁) - g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ τ₁, (AdaptiveBatchProtocol.transcriptLaw P₁ sup τ₁ : ℝ) * ε₂ := by
          refine Finset.sum_le_sum fun τ₁ _ => ?_
          rw [abs_mul, abs_of_nonneg (prob_nonneg _ τ₁)]
          exact mul_le_mul_of_nonneg_left (hK τ₁ f hf0 hf1) (prob_nonneg _ τ₁)
      _ = ε₂ := by rw [← Finset.sum_mul, (AdaptiveBatchProtocol.transcriptLaw P₁ sup).normalized, one_mul]
  have hpart2 : |probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
        (fun τ₁ => g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁))) -
      probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup)
        (fun τ₁ => g₂ (AdaptiveBatchProtocol.transcriptOut τ₁))| ≤ ε₁ :=
    hP g₂ hg₂_0 hg₂_1
  have htri := abs_add_le
    (probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup) (fun τ₁ => g₁ (AdaptiveBatchProtocol.transcriptOut τ₁)) -
     probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup) (fun τ₁ => g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁))))
    (probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup) (fun τ₁ => g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁))) -
     probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup) (fun τ₁ => g₂ (AdaptiveBatchProtocol.transcriptOut τ₁)))
  have hrew : (probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup) (fun τ₁ => g₁ (AdaptiveBatchProtocol.transcriptOut τ₁)) -
      probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup) (fun τ₁ => g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁)))) +
      (probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup) (fun τ₁ => g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁))) -
      probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup) (fun τ₁ => g₂ (AdaptiveBatchProtocol.transcriptOut τ₁))) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup) (fun τ₁ => g₁ (AdaptiveBatchProtocol.transcriptOut τ₁)) -
      probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup) (fun τ₁ => g₂ (AdaptiveBatchProtocol.transcriptOut τ₁)) := by
    ring
  rw [hrew] at htri
  change |probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup) (fun τ₁ => g₁ (AdaptiveBatchProtocol.transcriptOut τ₁)) -
    probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup) (fun τ₁ => g₂ (AdaptiveBatchProtocol.transcriptOut τ₁))| ≤ ε₁ + ε₂
  linarith

private lemma probMk'_apply {α : Type*} [Fintype α] (f : α → ℝ)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∑ x, f x = 1) (y : α) :
    (ProbDistribution.mk' f h0 h1 y : ℝ) = f y := rfl

lemma ProtoOutTVLe.protoBindVal {d α₁ α₂ β₁ β₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {πα : α₁ → α₂} {πβ : β₁ → β₂}
    {P₁ : AdaptiveBatchProtocol d α₁ B} {P₂ : AdaptiveBatchProtocol d α₂ B}
    {K₁ : α₁ → AdaptiveBatchProtocol d β₁ B} {K₂ : α₂ → AdaptiveBatchProtocol d β₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε₁ ε₂ : ℝ}
    (hP : ProtoOutTVLe πα P₁ P₂ sup ε₁)
    (hK : ∀ x : α₁, ProtoOutTVLe πβ (K₁ x) (K₂ (πα x)) sup ε₂) :
    ProtoOutTVLe πβ (WUP.PauliTomography.protoBind P₁ K₁) (WUP.PauliTomography.protoBind P₂ K₂) sup (ε₁ + ε₂) :=
  ProtoOutTVLe.protoBind hP (fun τ₁ => hK (AdaptiveBatchProtocol.transcriptOut τ₁))

lemma ProtoOutTVLe.protoRepeat {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {π : Out₁ → Out₂} {P₁ : AdaptiveBatchProtocol d Out₁ B} {P₂ : AdaptiveBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : ProtoOutTVLe π P₁ P₂ sup ε) :
    ∀ N : ℕ, ProtoOutTVLe (fun (xs : Fin N → Out₁) (r : Fin N) => π (xs r))
      (WUP.PauliTomography.protoRepeat N P₁) (WUP.PauliTomography.protoRepeat N P₂) sup ((N : ℝ) * ε)
  | 0 => by
      intro f _ _
      change |probExpect ((AdaptiveBatchProtocol.halt Fin.elim0).transcriptLaw sup)
          (fun τ => f (fun r : Fin 0 => π (AdaptiveBatchProtocol.transcriptOut τ r))) -
        probExpect ((AdaptiveBatchProtocol.halt Fin.elim0).transcriptLaw sup)
          (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ ((0 : ℕ) : ℝ) * ε
      rw [halt_probExpect Fin.elim0 sup (fun xs => f (fun r : Fin 0 => π (xs r))),
        halt_probExpect Fin.elim0 sup f]
      have h0 : (fun r : Fin 0 => π (Fin.elim0 r)) = Fin.elim0 := funext fun r => Fin.elim0 r
      simp only [h0, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_rfl]
  | N + 1 => by
      have ih := ProtoOutTVLe.protoRepeat h N
      refine (ProtoOutTVLe.protoBindVal ih (fun pref =>
        ProtoOutTVLe.protoMap (π' := fun (xs : Fin (N + 1) → Out₁) (r : Fin (N + 1)) => π (xs r)) h (fun last => by
          funext r; refine Fin.lastCases ?_ (fun j => ?_) r <;> simp [Fin.snoc]))).mono ?_
      push_cast; ring_nf; exact le_rfl

lemma ProtoOutTVLe.protoDepSeq {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (G : ℕ) {α₁ α₂ : Fin G → Type} (π : ∀ g, α₁ g → α₂ g)
      (P₁ : ∀ g, AdaptiveBatchProtocol d (α₁ g) B) (P₂ : ∀ g, AdaptiveBatchProtocol d (α₂ g) B)
      (sup : AdaptiveBatchProtocol.BatchSupply d B) (ε : Fin G → ℝ),
      (∀ g, ProtoOutTVLe (π g) (P₁ g) (P₂ g) sup (ε g)) →
      ProtoOutTVLe (fun (xs : ∀ g, α₁ g) g => π g (xs g))
        (WUP.PauliTomography.protoDepSeq G P₁) (WUP.PauliTomography.protoDepSeq G P₂) sup (∑ g : Fin G, ε g)
  | 0, _, _, π, _, _, sup, _, _ => by
      intro f _ _
      change |probExpect ((AdaptiveBatchProtocol.halt fun g => Fin.elim0 g).transcriptLaw sup)
          (fun τ => f (fun g : Fin 0 => π g (AdaptiveBatchProtocol.transcriptOut τ g))) -
        probExpect ((AdaptiveBatchProtocol.halt fun g => Fin.elim0 g).transcriptLaw sup)
          (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ _
      rw [halt_probExpect (fun g => Fin.elim0 g) sup (fun xs => f (fun g : Fin 0 => π g (xs g))),
        halt_probExpect (fun g => Fin.elim0 g) sup f]
      have h0 : (fun g : Fin 0 => π g (Fin.elim0 g)) = fun g => Fin.elim0 g := funext fun g => Fin.elim0 g
      simp only [h0, sub_self, abs_zero, Finset.univ_eq_empty, Finset.sum_empty, le_rfl]
  | G + 1, α₁, α₂, π, P₁, P₂, sup, ε, h => by
      have ih := ProtoOutTVLe.protoDepSeq G (fun g => π g.castSucc) (fun g => P₁ g.castSucc)
        (fun g => P₂ g.castSucc) sup (fun g => ε g.castSucc) (fun g => h g.castSucc)
      rw [Fin.sum_univ_castSucc]
      exact ProtoOutTVLe.protoBindVal ih (fun pref =>
        ProtoOutTVLe.protoMap (π' := fun (xs : ∀ g : Fin (G + 1), α₁ g) g => π g (xs g))
          (h (Fin.last G)) (fun last => by
            funext g; refine Fin.lastCases ?_ (fun j => ?_) g <;> simp [Fin.snoc]))

lemma ProtoOutTVLe.depPathBatchProto {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type)
    (K₁ K₂ : ∀ k : ℕ, DepPrefix α k → AdaptiveBatchProtocol d (α k) B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (ε : ℕ → ℝ)
    (hK : ∀ k pref, ProtoOutTVLe id (K₁ k pref) (K₂ k pref) sup (ε k)) :
    ∀ K : ℕ, ProtoOutTVLe id (WUP.PauliTomography.depPathBatchProto α K₁ K)
      (WUP.PauliTomography.depPathBatchProto α K₂ K) sup
      (∑ k ∈ Finset.range K, ε k)
  | 0 => (ProtoOutTVLe.refl (AdaptiveBatchProtocol.halt (PUnit.unit : DepPrefix α 0)) sup).mono (by simp)
  | K + 1 => by
      have ih := ProtoOutTVLe.depPathBatchProto α K₁ K₂ sup ε hK K
      rw [Finset.sum_range_succ]
      exact ProtoOutTVLe.protoBindVal ih (fun pref =>
        ProtoOutTVLe.protoMap (π' := id) (hK K pref) (fun _ => rfl))

/-! ### 5B.2 Compiled Primitives: Offset Cells, Clifford+T CountSketch Readout (`≤ 2 n` Live Qubits),
    and Clifford+T Stopping-Quadrature Bell Comparison (0 Extra Ancillas) -/

/-- `p_bits`-bit rounded uniform offset cell draw using `0` quantum copies. -/
def compiledOffsetCellsProto {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    (S : ℕ) → (M_s : Fin S → ℕ) → (∀ q, 0 < M_s q) → (p_bits : ℕ) →
      AdaptiveBatchProtocol d (∀ q : Fin S, Fin (M_s q)) B
  | 0, _, _, _ => .halt (fun q => Fin.elim0 q)
  | S + 1, M_s, hM, p_bits =>
      have : Nonempty (Fin (M_s (Fin.last S))) := ⟨⟨0, hM (Fin.last S)⟩⟩
      protoBind (compiledOffsetCellsProto S (fun q => M_s q.castSucc) (fun q => hM q.castSucc) p_bits) fun pref =>
        protoMap (fun last => Fin.snoc pref last)
          (protoConstRand (hM (Fin.last S)) (roundCumProbDist (unifProb (α := Fin (M_s (Fin.last S)))) p_bits))

lemma compiledOffsetCellsProto_copies {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q) (p_bits : ℕ)
      (τ : AdaptiveBatchProtocol.Transcript (compiledOffsetCellsProto (d := d) (B := B) S M_s hM p_bits)),
      AdaptiveBatchProtocol.transcriptCopies τ = 0
  | 0, _, _, _, _ => rfl
  | S + 1, M_s, hM, p_bits, τ => by
      dsimp only [compiledOffsetCellsProto] at τ ⊢
      rw [protoBind_transcriptCopies,
        compiledOffsetCellsProto_copies S _ _ p_bits _, protoMap_transcriptCopies, protoConstRand_copies]

lemma compiledOffsetCellsProto_tv {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q) (p_bits : ℕ)
      (sup : AdaptiveBatchProtocol.BatchSupply d B),
      ProtoOutTVLe id (compiledOffsetCellsProto (d := d) (B := B) S M_s hM p_bits)
        (offsetCellsProto (d := d) (B := B) S M_s hM) sup
        ((∑ q : Fin S, (M_s q : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by
  intro S
  induction S with
  | zero =>
      intro M_s hM p_bits sup
      dsimp only [compiledOffsetCellsProto, offsetCellsProto]
      exact (ProtoOutTVLe.refl (AdaptiveBatchProtocol.halt (fun q : Fin 0 => Fin.elim0 q)) sup).mono (by simp)
  | succ S ih =>
      intro M_s hM p_bits sup
      dsimp only [compiledOffsetCellsProto, offsetCellsProto]
      have : Nonempty (Fin (M_s (Fin.last S))) := ⟨⟨0, hM (Fin.last S)⟩⟩
      have hpref := ih (fun q => M_s q.castSucc) (fun q => hM q.castSucc) p_bits sup
      have hlast : ProtoOutTVLe id
          (protoConstRand (d := d) (B := B) (hM (Fin.last S))
            (roundCumProbDist (unifProb (α := Fin (M_s (Fin.last S)))) p_bits))
          (protoConstRand (d := d) (B := B) (hM (Fin.last S))
            (unifProb (α := Fin (M_s (Fin.last S))))) sup
          ((M_s (Fin.last S) : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by
        refine ProtoOutTVLe.of_tvDist ?_
        rw [protoConstRand_outputLaw, protoConstRand_outputLaw]
        exact roundCumProbDist_tvDist_le _ p_bits
      refine (ProtoOutTVLe.protoBindVal hpref (fun pref =>
        ProtoOutTVLe.protoMap (π' := id)
          (g₁ := fun last => Fin.snoc (α := fun q => Fin (M_s q)) pref last)
          (g₂ := fun last => Fin.snoc (α := fun q => Fin (M_s q)) pref last)
          hlast (fun _ => rfl))).mono ?_
      rw [Fin.sum_univ_castSucc, add_mul]

/-- Binary distribution of the `psi`-coin `(1 + (2/3) ψ_k(J')) / 2` on `Fin 2`. -/
def psiCoinDist (k J' : ℕ) : ProbDistribution (Fin 2) :=
  let q : ℝ := (psiCoinProbRat k J' : ℝ)
  have hpsi := (psi_recurrence_bounds k).2.2.2.2.2 J'
  have hq0 : 0 ≤ q := by dsimp only [q]; exact_mod_cast hpsi.1
  have hq1 : q ≤ 1 := by dsimp only [q]; exact_mod_cast hpsi.2.1
  ProbDistribution.mk' ![q, 1 - q]
    (fun a => by fin_cases a <;> simp [hq0, hq1])
    (by simp [Fin.sum_univ_two])

/-- `p_bits`-rounded single-position extra coin probability matching `extraCoinProb1` within `2 * 2^(-p_bits)`. -/
def compiledExtraCoinProb1 (k : ℕ) (bin : Fin (4 * k)) (J' p_bits : ℕ) (c : Qubit) : ℝ :=
  if bin.val < 3 * k then
    (roundCumProbDist (psiCoinDist k J') p_bits c : ℝ)
  else 1 / 2

lemma compiledExtraCoinProb1_nonneg (k : ℕ) (bin : Fin (4 * k)) (J' p_bits : ℕ) (c : Qubit) :
    0 ≤ compiledExtraCoinProb1 k bin J' p_bits c := by
  unfold compiledExtraCoinProb1; split_ifs
  · exact prob_nonneg _ c
  · norm_num

lemma compiledExtraCoinProb1_sum (k : ℕ) (bin : Fin (4 * k)) (J' p_bits : ℕ) :
    ∑ c : Qubit, compiledExtraCoinProb1 k bin J' p_bits c = 1 := by
  unfold compiledExtraCoinProb1; split_ifs
  · exact (roundCumProbDist (psiCoinDist k J') p_bits).normalized
  · norm_num [Fin.sum_univ_two]

/-- `p_bits`-rounded `M`-position extra coin distribution. -/
def compiledExtraCoinProb (k : ℕ) {M : ℕ} (b : Fin M → Fin (4 * k)) (o : QubitVec (4 * k))
    (p_bits : ℕ) (ξ : QubitVec M) : ℝ :=
  ∏ i : Fin M, compiledExtraCoinProb1 k (b i) (oddCountersOfOutcome k o) p_bits (ξ i)

lemma compiledExtraCoinProb_nonneg (k : ℕ) {M : ℕ} (b : Fin M → Fin (4 * k)) (o : QubitVec (4 * k))
    (p_bits : ℕ) (ξ : QubitVec M) : 0 ≤ compiledExtraCoinProb k b o p_bits ξ :=
  Finset.prod_nonneg fun i _ => compiledExtraCoinProb1_nonneg k (b i) _ p_bits (ξ i)

lemma compiledExtraCoinProb_sum (k : ℕ) {M : ℕ} (b : Fin M → Fin (4 * k)) (o : QubitVec (4 * k))
    (p_bits : ℕ) : ∑ ξ : QubitVec M, compiledExtraCoinProb k b o p_bits ξ = 1 := by
  unfold compiledExtraCoinProb
  have hfp : (∑ ξ : QubitVec M, ∏ i : Fin M, compiledExtraCoinProb1 k (b i) (oddCountersOfOutcome k o) p_bits (ξ i)) =
      ∏ i : Fin M, ∑ c : Qubit, compiledExtraCoinProb1 k (b i) (oddCountersOfOutcome k o) p_bits c := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (i : Fin M) (c : Qubit) =>
        compiledExtraCoinProb1 k (b i) (oddCountersOfOutcome k o) p_bits c)).symm
  rw [hfp]
  exact Finset.prod_eq_one fun i _ => compiledExtraCoinProb1_sum k (b i) _ p_bits

lemma compiledExtraCoinProb_l1_le (k : ℕ) {M : ℕ} (b : Fin M → Fin (4 * k)) (o : QubitVec (4 * k))
    (p_bits : ℕ) :
    (1 / 2 : ℝ) * ∑ ξ : QubitVec M, |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| ≤
      2 * (M : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
  let P₁ : Fin M → ProbDistribution Qubit := fun i =>
    ProbDistribution.mk' (compiledExtraCoinProb1 k (b i) (oddCountersOfOutcome k o) p_bits)
      (fun c => compiledExtraCoinProb1_nonneg k (b i) _ p_bits c)
      (compiledExtraCoinProb1_sum k (b i) _ p_bits)
  let P₂ : Fin M → ProbDistribution Qubit := fun i =>
    ProbDistribution.mk' (extraCoinProb1 k (b i) (oddCountersOfOutcome k o))
      (fun c => extraCoinProb1_nonneg k (b i) _ c)
      (extraCoinProb1_sum k (b i) _)
  have h1 : ∀ i : Fin M, tvDist (P₁ i) (P₂ i) ≤ 2 * (2 : ℝ) ^ (-(p_bits : ℝ)) := fun i => by
    by_cases hbin : (b i).val < 3 * k
    · have hP1 : P₁ i = roundCumProbDist (psiCoinDist k (oddCountersOfOutcome k o)) p_bits := by
        ext c; simp [P₁, compiledExtraCoinProb1, hbin, probMk'_apply]
      have hP2 : P₂ i = psiCoinDist k (oddCountersOfOutcome k o) := by
        ext c; fin_cases c <;> simp [P₂, extraCoinProb1, hbin, psiCoinDist, probMk'_apply]
      rw [hP1, hP2]
      simpa using roundCumProbDist_tvDist_le (psiCoinDist k (oddCountersOfOutcome k o)) p_bits
    · have heq : P₁ i = P₂ i := by ext c; simp [P₁, P₂, compiledExtraCoinProb1, extraCoinProb1, hbin, probMk'_apply]
      rw [heq]; unfold tvDist; simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero]; positivity
  have hprod_tv : ∀ {m' : ℕ} (A B : Fin m' → ProbDistribution Qubit),
      tvDist (probProdPi A) (probProdPi B) ≤ ∑ i : Fin m', tvDist (A i) (B i) := by
    intro m'; induction m' with
    | zero =>
        intro A B; unfold tvDist
        have h1 : ∀ x : QubitVec 0, (probProdPi A x : ℝ) - (probProdPi B x : ℝ) = 0 := fun x => by
          simp [probProdPi_apply]
        simp [h1]
    | succ m' ih =>
        intro A B
        let eSnoc : (QubitVec m' × Qubit) ≃ QubitVec (m' + 1) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun x => (Fin.init x, x (Fin.last m'))
            left_inv := fun ⟨p, l⟩ => Prod.ext (by simp) (by simp)
            right_inv := fun x => Fin.snoc_init_self x }
        have hA : probProdPi A = ProbDistribution.congr eSnoc
            (probBind (probProdPi fun i : Fin m' => A i.castSucc) fun _ => A (Fin.last m')) := by
          ext x; simp only [ProbDistribution.congr_apply, probProdPi_apply, probBind_apply, eSnoc,
            Equiv.coe_fn_symm_mk, Fin.prod_univ_castSucc, Fin.init_def]
        have hB : probProdPi B = ProbDistribution.congr eSnoc
            (probBind (probProdPi fun i : Fin m' => B i.castSucc) fun _ => B (Fin.last m')) := by
          ext x; simp only [ProbDistribution.congr_apply, probProdPi_apply, probBind_apply, eSnoc,
            Equiv.coe_fn_symm_mk, Fin.prod_univ_castSucc, Fin.init_def]
        rw [hA, hB, tvDist_congr, Fin.sum_univ_castSucc]
        have hstep := tvDist_probBind_last_to_first
          (probProdPi fun i : Fin m' => A i.castSucc) (probProdPi fun i : Fin m' => B i.castSucc)
          (fun _ => A (Fin.last m')) (fun _ => B (Fin.last m'))
        rw [probExpect_const] at hstep
        linarith [ih (fun i => A i.castSucc) (fun i => B i.castSucc)]
  have htv_eq : (1 / 2 : ℝ) * ∑ ξ : QubitVec M, |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| =
      tvDist (probProdPi P₁) (probProdPi P₂) := by
    unfold tvDist
    refine congrArg (fun s => (1 / 2 : ℝ) * s) (Finset.sum_congr rfl fun ξ _ => ?_)
    simp [probProdPi_apply, P₁, P₂, compiledExtraCoinProb, extraCoinProb, probMk'_apply]
  rw [htv_eq]
  calc tvDist (probProdPi P₁) (probProdPi P₂)
      ≤ ∑ i : Fin M, tvDist (P₁ i) (P₂ i) := hprod_tv P₁ P₂
    _ ≤ ∑ _i : Fin M, 2 * (2 : ℝ) ^ (-(p_bits : ℝ)) := Finset.sum_le_sum fun i _ => h1 i
    _ = 2 * (M : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by simp; ring

/-- Generalized single-slot Kraus operator for ANY unitary `U` on `QubitVec (4 * k) × QubitVec n`
    (equals `slotKraus` when `U = unitaryEvol (hashedSlotHam F R lam b g) 1`). -/
def generalSlotKraus {n k : ℕ}
    (U : Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec (4 * k) × QubitVec n) ℂ)
    (o : QubitVec (4 * k)) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  Matrix.of fun x y =>
    ∑ z_p : QubitVec (4 * k), star (binMeasKet k o z_p) *
      ∑ z_in : QubitVec (4 * k), U (z_p, x) (z_in, y) * (ketPlusAll (4 * k)).vec z_in

lemma generalSlotKraus_eq_slotKraus {n M k : ℕ}
    (F : HermitianMat (QubitVec n) ℂ) (R : Fin M → HermitianMat (QubitVec n) ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) (o : QubitVec (4 * k)) :
    generalSlotKraus (unitaryEvol (hashedSlotHam F R lam b g) 1) o =
      slotKraus F R lam b g o := by
  have hU : unitaryEvol (hashedSlotHam F R lam b g) 1 =
      WUP.WeakMeasurement.blockDiag (fun z_bin => unitaryEvol (hashedBranchH F R lam b g z_bin) 1) :=
    unitaryEvol_blockDiag (hashedBranchH F R lam b g) 1
  ext x y
  simp only [generalSlotKraus, slotKraus, Matrix.of_apply, hU, WUP.WeakMeasurement.blockDiag,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun z_p _ => ?_
  have hinner : ∑ z_in : QubitVec (4 * k),
      (if z_p = z_in then unitaryEvol (hashedBranchH F R lam b g z_p) 1 x y else 0) *
        (ketPlusAll (4 * k)).vec z_in =
      unitaryEvol (hashedBranchH F R lam b g z_p) 1 x y * (ketPlusAll (4 * k)).vec z_p := by
    rw [Finset.sum_eq_single z_p]
    · simp
    · intro z_in _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ z_p) h
  rw [hinner]; ring

lemma sum_generalSlotKraus_complete {n k : ℕ}
    (U : Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec (4 * k) × QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec (4 * k) × QubitVec n) ℂ) :
    ∑ o : QubitVec (4 * k), (generalSlotKraus U o)ᴴ * generalSlotKraus U o = 1 := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hbin : ∑ o : QubitVec (4 * k), binMeasProj k o = 1 := binMeasProj_sum k
  have hplus : ∑ z : QubitVec (4 * k), star ((ketPlusAll (4 * k)).vec z) * (ketPlusAll (4 * k)).vec z = 1 := by
    have htr : Complex.re ((MState.pure (ketPlusAll (4 * k))).m.trace) = 1 := (MState.pure (ketPlusAll (4 * k))).tr
    have htr_eq : (MState.pure (ketPlusAll (4 * k))).m.trace =
        ∑ z : QubitVec (4 * k), star ((ketPlusAll (4 * k)).vec z) * (ketPlusAll (4 * k)).vec z := by
      change ∑ z : QubitVec (4 * k),
          Matrix.vecMulVec (ketPlusAll (4 * k)).vec (star (ketPlusAll (4 * k)).vec) z z = _
      simp [Matrix.vecMulVec_apply, mul_comm]
    rw [htr_eq] at htr
    have him : (∑ z : QubitVec (4 * k), star ((ketPlusAll (4 * k)).vec z) * (ketPlusAll (4 * k)).vec z).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun z _ => by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        exact Complex.ofReal_im _
    exact Complex.ext htr him
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, generalSlotKraus, Matrix.of_apply,
    star_sum, star_mul', star_star]
  have hstep1 : ∑ o : QubitVec (4 * k), ∑ w : QubitVec n,
      (∑ z₁ : QubitVec (4 * k), binMeasKet k o z₁ *
        ∑ z_a : QubitVec (4 * k), star (U (z₁, w) (z_a, x)) * star ((ketPlusAll (4 * k)).vec z_a)) *
      (∑ z₂ : QubitVec (4 * k), star (binMeasKet k o z₂) *
        ∑ z_b : QubitVec (4 * k), U (z₂, w) (z_b, y) * (ketPlusAll (4 * k)).vec z_b) =
      ∑ z_a : QubitVec (4 * k), ∑ z_b : QubitVec (4 * k),
        star ((ketPlusAll (4 * k)).vec z_a) * (ketPlusAll (4 * k)).vec z_b *
        (∑ z₁ : QubitVec (4 * k), ∑ w : QubitVec n, star (U (z₁, w) (z_a, x)) * U (z₁, w) (z_b, y)) := by
    have hbin_pt : ∀ z₁ z₂ : QubitVec (4 * k),
        ∑ o : QubitVec (4 * k), binMeasKet k o z₁ * star (binMeasKet k o z₂) =
          if z₁ = z₂ then (1 : ℂ) else 0 := fun z₁ z₂ => by
      have h := congrFun₂ hbin z₁ z₂
      simpa [Matrix.sum_apply, binMeasProj, Matrix.of_apply, Matrix.one_apply] using h
    let A : QubitVec (4 * k) → QubitVec n → ℂ := fun z₁ w =>
      ∑ z_a : QubitVec (4 * k), star (U (z₁, w) (z_a, x)) * star ((ketPlusAll (4 * k)).vec z_a)
    let B : QubitVec (4 * k) → QubitVec n → ℂ := fun z₂ w =>
      ∑ z_b : QubitVec (4 * k), U (z₂, w) (z_b, y) * (ketPlusAll (4 * k)).vec z_b
    change ∑ o : QubitVec (4 * k), ∑ w : QubitVec n,
        (∑ z₁, binMeasKet k o z₁ * A z₁ w) * (∑ z₂, star (binMeasKet k o z₂) * B z₂ w) = _
    calc ∑ o : QubitVec (4 * k), ∑ w : QubitVec n,
          (∑ z₁, binMeasKet k o z₁ * A z₁ w) * (∑ z₂, star (binMeasKet k o z₂) * B z₂ w)
        = ∑ w : QubitVec n, ∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
            (∑ o : QubitVec (4 * k), binMeasKet k o z₁ * star (binMeasKet k o z₂)) * (A z₁ w * B z₂ w) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          exact Finset.sum_congr rfl fun o _ => by ring
      _ = ∑ w : QubitVec n, ∑ z₁ : QubitVec (4 * k), A z₁ w * B z₁ w := by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z₁ _ => ?_
          simp only [hbin_pt, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ z_a : QubitVec (4 * k), ∑ z_b : QubitVec (4 * k),
            star ((ketPlusAll (4 * k)).vec z_a) * (ketPlusAll (4 * k)).vec z_b *
            (∑ z₁ : QubitVec (4 * k), ∑ w : QubitVec n, star (U (z₁, w) (z_a, x)) * U (z₁, w) (z_b, y)) := by
          dsimp only [A, B]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hsw : ∀ (f : QubitVec (4 * k) → QubitVec n → QubitVec (4 * k) → QubitVec (4 * k) → ℂ),
              (∑ z₁, ∑ w, ∑ z_a, ∑ z_b, f z₁ w z_a z_b) =
              (∑ z_a, ∑ z_b, ∑ z₁, ∑ w, f z₁ w z_a z_b) := fun f => by
            trans ∑ z₁, ∑ z_a, ∑ w, ∑ z_b, f z₁ w z_a z_b
            · exact Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z_a _ => ?_
              trans ∑ z₁, ∑ z_b, ∑ w, f z₁ w z_a z_b
              · exact Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
          rw [hsw]
          refine Finset.sum_congr rfl fun z_a _ => Finset.sum_congr rfl fun z_b _ =>
            Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun w _ => by ring
  rw [hstep1]
  have hunit_pt : ∀ z_a z_b : QubitVec (4 * k),
      (∑ z₁ : QubitVec (4 * k), ∑ w : QubitVec n, star (U (z₁, w) (z_a, x)) * U (z₁, w) (z_b, y)) =
      if z_a = z_b ∧ x = y then (1 : ℂ) else 0 := fun z_a z_b => by
    have h := congrFun₂ hUU (z_a, x) (z_b, y)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.ext_iff] using h
  simp_rw [hunit_pt]
  by_cases hxy : x = y
  · subst hxy
    simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
    exact hplus
  · simp [hxy]

private def mkHerm {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (h : Aᴴ = A) : HermitianMat α ℂ :=
  ⟨A, h⟩

private lemma binMeasProj_conjTranspose (k : ℕ) (o : QubitVec (4 * k)) :
    (binMeasProj k o)ᴴ = binMeasProj k o := by
  ext z₁ z₂; simp [binMeasProj, Matrix.conjTranspose_apply, star_mul', mul_comm]

/-- Joint POVM measuring `binMeasPOVM k` on the `4 k` probes AND any subsequent POVM `M_rest` on `n` qubits! -/
def jointSlotPOVM {n k : ℕ} {Y : Type} [Fintype Y] (M_rest : POVM Y (QubitVec n)) :
    POVM (QubitVec (4 * k) × Y) (QubitVec (4 * k) × QubitVec n) where
  mats p := kronH (mkHerm (binMeasProj k p.1) (binMeasProj_conjTranspose k p.1)) (M_rest.mats p.2)
  nonneg p := by
    rw [HermitianMat.zero_le_iff, kronH_mat]
    have hpsd1 : (binMeasProj k p.1).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨binMeasProj_conjTranspose k p.1, fun v => ?_⟩
      have hval : star v ⬝ᵥ (binMeasProj k p.1 *ᵥ v) =
          star (∑ z : QubitVec (4 * k), star (binMeasKet k p.1 z) * v z) *
            (∑ z : QubitVec (4 * k), star (binMeasKet k p.1 z) * v z) := by
        simp only [dotProduct, Matrix.mulVec, binMeasProj, Matrix.of_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => by ring
      rw [hval, mul_comm, Complex.star_def, Complex.mul_conj]
      exact_mod_cast Complex.normSq_nonneg _
    exact hpsd1.kronecker (HermitianMat.zero_le_iff.mp (M_rest.nonneg p.2))
  normalized := by
    apply Subtype.ext
    change (∑ p : QubitVec (4 * k) × Y, kronH (mkHerm (binMeasProj k p.1) (binMeasProj_conjTranspose k p.1)) (M_rest.mats p.2)).mat =
      (1 : HermitianMat (QubitVec (4 * k) × QubitVec n) ℂ).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one, Fintype.sum_prod_type]
    change ∑ o : QubitVec (4 * k), ∑ y : Y, (binMeasProj k o ⊗ₖ (M_rest.mats y).mat) = 1
    have hMsum : ∑ y : Y, (M_rest.mats y).mat = 1 := by
      have := congrArg HermitianMat.mat M_rest.normalized
      rwa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at this
    calc ∑ o : QubitVec (4 * k), ∑ y : Y, (binMeasProj k o ⊗ₖ (M_rest.mats y).mat)
        = ∑ o : QubitVec (4 * k), (binMeasProj k o ⊗ₖ ∑ y : Y, (M_rest.mats y).mat) := by
          refine Finset.sum_congr rfl fun o _ => ?_
          ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.sum_apply, Finset.mul_sum]
      _ = (∑ o : QubitVec (4 * k), binMeasProj k o) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
          rw [hMsum]; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
      _ = 1 := by rw [binMeasProj_sum, Matrix.one_kronecker_one]

lemma jointSlotPOVM_measure_eq {n k : ℕ} {Y : Type} [Fintype Y]
    (M_rest : POVM Y (QubitVec n))
    (U : Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec (4 * k) × QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec (4 * k) × QubitVec n) ℂ)
    (ρ : MState (QubitVec n)) (o : QubitVec (4 * k)) (y : Y) :
    ((jointSlotPOVM M_rest).measure (mstateConj U hU (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)) (o, y) : ℝ) =
      Complex.re ((M_rest.mats y).mat * (generalSlotKraus U o * ρ.m * (generalSlotKraus U o)ᴴ)).trace := by
  change Complex.re ((binMeasProj k o ⊗ₖ (M_rest.mats y).mat) *
    (U * ((MState.pure (ketPlusAll (4 * k))).m ⊗ₖ ρ.m) * Uᴴ)).trace = _
  congr 1
  let mkLift (w : QubitVec (4 * k) → ℂ) : Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec n) ℂ :=
    Matrix.of fun ⟨z, x⟩ x' => if x = x' then w z else 0
  have hlift : ∀ (w : QubitVec (4 * k) → ℂ) (A : Matrix (QubitVec n) (QubitVec n) ℂ),
      mkLift w * A * (mkLift w)ᴴ = Matrix.of (fun z₁ z₂ => w z₁ * star (w z₂)) ⊗ₖ A := by
    intro w A
    ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mkLift, Matrix.of_apply,
      Matrix.kroneckerMap_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      apply_ite star, star_zero, mul_ite, mul_zero]
    ring
  let P := mkLift (binMeasKet k o)
  let L := mkLift (ketPlusAll (4 * k)).vec
  have hP : P * (M_rest.mats y).mat * Pᴴ = binMeasProj k o ⊗ₖ (M_rest.mats y).mat :=
    hlift (binMeasKet k o) (M_rest.mats y).mat
  have hpure : Matrix.of (fun z₁ z₂ => (ketPlusAll (4 * k)).vec z₁ * star ((ketPlusAll (4 * k)).vec z₂)) =
      (MState.pure (ketPlusAll (4 * k))).m := by
    ext z₁ z₂; rfl
  have hL : L * ρ.m * Lᴴ = (MState.pure (ketPlusAll (4 * k))).m ⊗ₖ ρ.m := by
    rw [← hpure]; exact hlift (ketPlusAll (4 * k)).vec ρ.m
  have hK : Pᴴ * U * L = generalSlotKraus U o := by
    ext x₁ x₂
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, P, L, mkLift,
      Matrix.of_apply, apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, generalSlotKraus, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => by ring
  have hK_adj : Lᴴ * Uᴴ * P = (generalSlotKraus U o)ᴴ := by
    rw [← hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [← hP, ← hL]
  calc (P * (M_rest.mats y).mat * Pᴴ * (U * (L * ρ.m * Lᴴ) * Uᴴ)).trace
      = (P * ((M_rest.mats y).mat * (Pᴴ * U * L) * ρ.m * (Lᴴ * Uᴴ))).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((M_rest.mats y).mat * (Pᴴ * U * L) * ρ.m * (Lᴴ * Uᴴ) * P).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((M_rest.mats y).mat * ((Pᴴ * U * L) * ρ.m * (Lᴴ * Uᴴ * P))).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((M_rest.mats y).mat * (generalSlotKraus U o * ρ.m * (generalSlotKraus U o)ᴴ)).trace := by
        rw [hK, hK_adj]

/-- Pull a unitary `U_flat` on `QubitVec (a + b)` back to `QubitVec a × QubitVec b`
    via `splitQubitEquiv a b`. -/
def unsplitUnitary {a b : ℕ} (U_flat : Matrix (QubitVec (a + b)) (QubitVec (a + b)) ℂ) :
    Matrix (QubitVec a × QubitVec b) (QubitVec a × QubitVec b) ℂ :=
  U_flat.submatrix (splitQubitEquiv a b).symm (splitQubitEquiv a b).symm

lemma unsplitUnitary_mem_unitary {a b : ℕ}
    {U_flat : Matrix (QubitVec (a + b)) (QubitVec (a + b)) ℂ}
    (hU : U_flat ∈ Matrix.unitaryGroup (QubitVec (a + b)) ℂ) :
    unsplitUnitary U_flat ∈ Matrix.unitaryGroup (QubitVec a × QubitVec b) ℂ := by
  have h1 : U_flat * U_flatᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.mem_unitaryGroup_iff]
  ext p q
  change (unsplitUnitary U_flat * (unsplitUnitary U_flat)ᴴ) p q = (1 : Matrix _ _ ℂ) p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unsplitUnitary, Matrix.submatrix_apply]
  have hsum : ∑ j : QubitVec a × QubitVec b,
      U_flat ((splitQubitEquiv a b).symm p) ((splitQubitEquiv a b).symm j) *
        star (U_flat ((splitQubitEquiv a b).symm q) ((splitQubitEquiv a b).symm j)) =
      ∑ k : QubitVec (a + b),
        U_flat ((splitQubitEquiv a b).symm p) k * star (U_flat ((splitQubitEquiv a b).symm q) k) :=
    Equiv.sum_comp (splitQubitEquiv a b).symm
      (fun k => U_flat ((splitQubitEquiv a b).symm p) k * star (U_flat ((splitQubitEquiv a b).symm q) k))
  rw [hsum]
  have hpt := congrFun₂ h1 ((splitQubitEquiv a b).symm p) ((splitQubitEquiv a b).symm q)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hpt

/-- **Clifford+T compiled CountSketch slot gate word on `4 * k + n ≤ 2 * n` live qubits (0 ancillas).** -/
noncomputable def compiledSlotWord (sk : SolovayKitaevSpec) {n m k s_F : ℕ} (hm : 1 ≤ m)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P_pos : Fin m → PauliString n) (lam : ℝ) {α_slot : ℝ} (hα : 0 < α_slot)
    (b : Fin m → Fin (4 * k)) (g : QubitVec m) : List (CliffordTGate (4 * k + n)) :=
  let W : Fin (s_F + m) → PauliString (4 * k + n) :=
    Fin.append (fun r => pauliAppend (fun _ => .I) (Q_F r)) (fun i => pauliAppend (singleZ (b i)) (P_pos i))
  let coeff : Fin (s_F + m) → ℝ := Fin.append c_F (fun i => lam * WUP.WeakMeasurement.qubitSign (g i) / 2)
  (compile_pauli_pulse_cliffordT sk (by omega : 1 ≤ s_F + m) W coeff hα).choose

lemma compiledSlotWord_spec (sk : SolovayKitaevSpec) {n m k s_F : ℕ} (hm : 1 ≤ m)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P_pos : Fin m → PauliString n) (lam : ℝ) {α_slot : ℝ} (hα : 0 < α_slot)
    (b : Fin m → Fin (4 * k)) (g : QubitVec m) :
    let F : HermitianMat (QubitVec n) ℂ := ∑ r : Fin s_F, c_F r • pauliHerm (Q_F r)
    let D : ℝ := (∑ r : Fin s_F, |c_F r|) + |lam| * (m : ℝ) / 2
    let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α_slot)))
    let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * ((s_F + m : ℕ) : ℝ) / α_slot)))
    let w := compiledSlotWord sk hm Q_F c_F P_pos lam hα b g
    w.length ≤ R * (s_F + m) * (8 * (4 * k + n) + sk.gateCount 1 p) ∧
    ∀ (Y : Type) [Fintype Y] (M_out : POVM Y (QubitVec (4 * k) × QubitVec n))
      (ρ : MState (QubitVec (4 * k) × QubitVec n)),
      tvDist
        (M_out.measure (mstateConj (unsplitUnitary (evalCliffordTWord w))
          (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary w)) ρ))
        (M_out.measure (mstateConj (unitaryEvol (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam b g) 1)
          (unitaryEvol_unitary _ 1) ρ)) ≤ α_slot := by
  intro F D R p w
  let W : Fin (s_F + m) → PauliString (4 * k + n) :=
    Fin.append (fun r => pauliAppend (fun _ => .I) (Q_F r)) (fun i => pauliAppend (singleZ (b i)) (P_pos i))
  let coeff : Fin (s_F + m) → ℝ := Fin.append c_F (fun i => lam * WUP.WeakMeasurement.qubitSign (g i) / 2)
  let H_cs : HermitianMat (QubitVec (4 * k + n)) ℂ := ∑ j : Fin (s_F + m), coeff j • pauliHerm (W j)
  have hhash := hashedPauliPulse_eq_pauliSum Q_F c_F P_pos lam b g
  have hspec := (compile_pauli_pulse_cliffordT sk (by omega : 1 ≤ s_F + m) W coeff hα).choose_spec
  rcases hspec with ⟨φ, hnorm, hlen, _, _, htv⟩
  have hD_eq : ∑ j : Fin (s_F + m), |coeff j| = D := hhash.2
  have hlen' : w.length ≤ R * (s_F + m) * (8 * (4 * k + n) + sk.gateCount 1 p) := by
    change (compile_pauli_pulse_cliffordT sk (by omega : 1 ≤ s_F + m) W coeff hα).choose.length ≤ _
    simpa only [hD_eq] using hlen
  refine ⟨hlen', fun Y _ M_out ρ => ?_⟩
  let e := splitQubitEquiv (4 * k) n
  let M_flat : POVM Y (QubitVec (4 * k + n)) := pullbackPOVM_equiv e M_out
  let ρ_flat : MState (QubitVec (4 * k + n)) := ρ.relabel e
  have hU_eq : unsplitUnitary (unitaryEvol H_cs 1) =
      unitaryEvol (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam b g) 1 := by
    have hH_sub : H_cs.mat = (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam b g).mat.submatrix e e :=
      hhash.1.symm
    refine unitaryEvol_unique_of_hasDerivAt (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam b g)
      (g := fun t => unsplitUnitary (unitaryEvol H_cs t))
      (by ext p q; simp [unsplitUnitary, unitaryEvol_zero, Matrix.one_apply]) ?_ 1
    intro s
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec (4 * k) × QubitVec n)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec (4 * k) × QubitVec n)
    let _ : NormedAlgebra ℝ (Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec (4 * k) × QubitVec n) ℂ) :=
      NormedAlgebra.restrictScalars ℝ ℂ _
    refine hasDerivAt_pi.mpr fun p => hasDerivAt_pi.mpr fun q => ?_
    have hd := hasDerivAt_unitaryEvol H_cs s
    have hpt := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hd) (e.symm p))) (e.symm q)
    refine hpt.congr_deriv ?_
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hH_sub, unsplitUnitary, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun r _ => by simp [e]
  have hmeas_relabel : ∀ (U_f : Matrix (QubitVec (4 * k + n)) (QubitVec (4 * k + n)) ℂ)
      (hUf : U_f ∈ Matrix.unitaryGroup (QubitVec (4 * k + n)) ℂ),
      M_out.measure (mstateConj (unsplitUnitary U_f) (unsplitUnitary_mem_unitary hUf) ρ) =
      M_flat.measure (mstateConj U_f hUf ρ_flat) := fun U_f hUf => by
    ext y
    change Complex.re ((M_out.mats y).mat * (unsplitUnitary U_f * ρ.m * (unsplitUnitary U_f)ᴴ)).trace =
      Complex.re (((M_out.mats y).mat.submatrix e e) * (U_f * ρ.m.submatrix e e * U_fᴴ)).trace
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      unsplitUnitary, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Equiv.apply_symm_apply]
    congr 1
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun t _ => by simp [e]
  have hst_eq : mstateConj (unitaryEvol (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam b g) 1)
      (unitaryEvol_unitary _ 1) ρ =
      mstateConj (unsplitUnitary (unitaryEvol H_cs 1))
        (unsplitUnitary_mem_unitary (unitaryEvol_unitary H_cs 1)) ρ := by
    apply MState.ext_m
    change unitaryEvol (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam b g) 1 * ρ.m *
        (unitaryEvol (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam b g) 1)ᴴ =
      unsplitUnitary (unitaryEvol H_cs 1) * ρ.m * (unsplitUnitary (unitaryEvol H_cs 1))ᴴ
    rw [hU_eq]
  rw [hmeas_relabel (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w), hst_eq,
    hmeas_relabel (unitaryEvol H_cs 1) (unitaryEvol_unitary H_cs 1)]
  exact htv Y M_flat ρ_flat

/-- Compiled `L`-slot trajectory Kraus operator (using `compiledSlotWord` at every slot). -/
noncomputable def compiledTrajKraus (sk : SolovayKitaevSpec) {n m k s_F : ℕ} (hm : 1 ≤ m)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P_pos : Fin m → PauliString n) (lam : ℝ) {α_slot : ℝ} (hα : 0 < α_slot) :
    (L : ℕ) → (Fin L → SlotOutcome m k) → Matrix (QubitVec n) (QubitVec n) ℂ
  | 0, _ => 1
  | L + 1, traj =>
      let s := traj (Fin.last L)
      generalSlotKraus (unsplitUnitary (evalCliffordTWord (compiledSlotWord sk hm Q_F c_F P_pos lam hα s.1 s.2.1))) s.2.2.1 *
        compiledTrajKraus sk hm Q_F c_F P_pos lam hα L (Fin.init traj)

/-- Compiled `L`-slot trajectory classical sampling weight (using `p_bits`-rounded `psi`-coins). -/
def compiledTrajWeight {m k L : ℕ} (p_bits : ℕ) (traj : Fin L → SlotOutcome m k) : ℝ :=
  ∏ t : Fin L,
    ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
      compiledExtraCoinProb k (traj t).1 (traj t).2.2.1 p_bits (traj t).2.2.2

lemma compiledTrajKraus_cons (sk : SolovayKitaevSpec) {n m k s_F : ℕ} (hm : 1 ≤ m)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P_pos : Fin m → PauliString n) (lam : ℝ) {α_slot : ℝ} (hα : 0 < α_slot) :
    ∀ (L : ℕ) (s₀ : SlotOutcome m k) (tail : Fin L → SlotOutcome m k),
      compiledTrajKraus sk hm Q_F c_F P_pos lam hα (L + 1) (Fin.cons s₀ tail) =
        compiledTrajKraus sk hm Q_F c_F P_pos lam hα L tail *
          generalSlotKraus (unsplitUnitary (evalCliffordTWord (compiledSlotWord sk hm Q_F c_F P_pos lam hα s₀.1 s₀.2.1))) s₀.2.2.1
  | 0, s₀, tail => by
      simp [compiledTrajKraus, Fin.last]
  | L + 1, s₀, tail => by
      unfold compiledTrajKraus; dsimp only
      have hlast : (Fin.cons s₀ tail : Fin (L + 2) → SlotOutcome m k) (Fin.last (L + 1)) = tail (Fin.last L) := by
        simp
      have hinit : Fin.init (Fin.cons (α := fun _ => SlotOutcome m k) s₀ tail) =
          Fin.cons (α := fun _ => SlotOutcome m k) s₀ (Fin.init tail) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.init]
      rw [hlast, hinit, compiledTrajKraus_cons sk hm Q_F c_F P_pos lam hα L s₀ (Fin.init tail), ← Matrix.mul_assoc]

lemma trajKraus_cons {n m k : ℕ}
    (F : HermitianMat (QubitVec n) ℂ) (R : Fin m → HermitianMat (QubitVec n) ℂ) (lam : ℝ) :
    ∀ (L : ℕ) (s₀ : SlotOutcome m k) (tail : Fin L → SlotOutcome m k),
      trajKraus F R lam (L + 1) (Fin.cons s₀ tail) =
        trajKraus F R lam L tail * slotKraus F R lam s₀.1 s₀.2.1 s₀.2.2.1
  | 0, s₀, tail => by simp [trajKraus, Fin.last]
  | L + 1, s₀, tail => by
      unfold trajKraus; dsimp only
      have hlast : (Fin.cons s₀ tail : Fin (L + 2) → SlotOutcome m k) (Fin.last (L + 1)) = tail (Fin.last L) := by
        simp
      have hinit : Fin.init (Fin.cons (α := fun _ => SlotOutcome m k) s₀ tail) =
          Fin.cons (α := fun _ => SlotOutcome m k) s₀ (Fin.init tail) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.init]
      rw [hlast, hinit, trajKraus_cons F R lam L s₀ (Fin.init tail), ← Matrix.mul_assoc]

/-- Compiled `L`-slot CountSketch `POVM` on `QubitVec n` (using `compiledSlotWord` on `4 k + n ≤ 2 n`
    live qubits, 0 extra ancillas, and `p_bits`-rounded `psi`-coins). -/
noncomputable def compiledMultiSlotPOVM (sk : SolovayKitaevSpec) {n m k s_F : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P_pos : Fin m → PauliString n) (lam : ℝ) {α_slot : ℝ} (hα : 0 < α_slot)
    (p_bits L : ℕ) : POVM (Fin L → SlotOutcome m k) (QubitVec n) where
  mats traj :=
    mkHerm ((compiledTrajWeight p_bits traj : ℂ) •
        ((compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj)ᴴ *
         compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj)) (by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
  nonneg traj := by
    refine HermitianMat.zero_le_iff.mpr ?_
    have hw : 0 ≤ compiledTrajWeight p_bits traj := by
      unfold compiledTrajWeight
      exact Finset.prod_nonneg fun t _ => by
        have := compiledExtraCoinProb_nonneg k (traj t).1 (traj t).2.2.1 p_bits (traj t).2.2.2
        positivity
    change ((compiledTrajWeight p_bits traj : ℂ) •
        ((compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj)ᴴ *
         compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj)).PosSemidef
    have hsmul : (compiledTrajWeight p_bits traj : ℂ) •
        ((compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj)ᴴ *
         compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj) =
        (compiledTrajWeight p_bits traj) •
        ((compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj)ᴴ *
         compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact (Matrix.posSemidef_conjTranspose_mul_self (compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj)).smul hw
  normalized := by
    apply Subtype.ext
    change (∑ traj : Fin L → SlotOutcome m k,
      mkHerm ((compiledTrajWeight p_bits traj : ℂ) •
        ((compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj)ᴴ *
         compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj)) _).mat =
      (1 : HermitianMat (QubitVec n) ℂ).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    change (∑ traj : Fin L → SlotOutcome m k, (compiledTrajWeight p_bits traj : ℂ) •
      ((compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj)ᴴ *
       compiledTrajKraus sk hm Q_F c_F P_pos lam hα L traj)) = 1
    induction L with
    | zero =>
        have huniq : Unique (Fin 0 → SlotOutcome m k) := inferInstance
        rw [Fintype.sum_unique]
        simp [compiledTrajWeight, compiledTrajKraus]
    | succ L ih =>
        let eCons : (SlotOutcome m k × (Fin L → SlotOutcome m k)) ≃ (Fin (L + 1) → SlotOutcome m k) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun f => (f 0, Fin.tail f)
            left_inv := fun ⟨a, b⟩ => by simp
            right_inv := fun f => Fin.cons_self_tail f }
        rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
        have hinner : ∀ s₀ : SlotOutcome m k,
            ∑ tail : Fin L → SlotOutcome m k,
              (compiledTrajWeight p_bits (Fin.cons s₀ tail) : ℂ) •
                ((compiledTrajKraus sk hm Q_F c_F P_pos lam hα (L + 1) (Fin.cons s₀ tail))ᴴ *
                 compiledTrajKraus sk hm Q_F c_F P_pos lam hα (L + 1) (Fin.cons s₀ tail)) =
              ((((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
                compiledExtraCoinProb k s₀.1 s₀.2.2.1 p_bits s₀.2.2.2 : ℝ) : ℂ) •
                ((generalSlotKraus (unsplitUnitary (evalCliffordTWord (compiledSlotWord sk hm Q_F c_F P_pos lam hα s₀.1 s₀.2.1))) s₀.2.2.1)ᴴ *
                 generalSlotKraus (unsplitUnitary (evalCliffordTWord (compiledSlotWord sk hm Q_F c_F P_pos lam hα s₀.1 s₀.2.1))) s₀.2.2.1) := by
          intro s₀
          let K₀ := generalSlotKraus (unsplitUnitary (evalCliffordTWord (compiledSlotWord sk hm Q_F c_F P_pos lam hα s₀.1 s₀.2.1))) s₀.2.2.1
          let w₀ : ℝ := ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * compiledExtraCoinProb k s₀.1 s₀.2.2.1 p_bits s₀.2.2.2
          have hterm : ∀ tail : Fin L → SlotOutcome m k,
              (compiledTrajWeight p_bits (Fin.cons s₀ tail) : ℂ) •
                ((compiledTrajKraus sk hm Q_F c_F P_pos lam hα (L + 1) (Fin.cons s₀ tail))ᴴ *
                 compiledTrajKraus sk hm Q_F c_F P_pos lam hα (L + 1) (Fin.cons s₀ tail)) =
              (w₀ : ℂ) • (K₀ᴴ *
                ((compiledTrajWeight p_bits tail : ℂ) •
                  ((compiledTrajKraus sk hm Q_F c_F P_pos lam hα L tail)ᴴ *
                   compiledTrajKraus sk hm Q_F c_F P_pos lam hα L tail)) * K₀) := fun tail => by
            have hw_eq : compiledTrajWeight p_bits (Fin.cons s₀ tail) = w₀ * compiledTrajWeight p_bits tail := by
              unfold compiledTrajWeight; rw [Fin.prod_univ_succ]; rfl
            rw [hw_eq, compiledTrajKraus_cons, Matrix.conjTranspose_mul, Complex.ofReal_mul]
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
            rfl
          simp_rw [hterm, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ih, Matrix.mul_one]
          rfl
        have hsum_s0 : (∑ s₀ : SlotOutcome m k, ∑ tail : Fin L → SlotOutcome m k,
            (compiledTrajWeight p_bits (eCons (s₀, tail)) : ℂ) •
              ((compiledTrajKraus sk hm Q_F c_F P_pos lam hα (L + 1) (eCons (s₀, tail)))ᴴ *
               compiledTrajKraus sk hm Q_F c_F P_pos lam hα (L + 1) (eCons (s₀, tail)))) =
            ∑ s₀ : SlotOutcome m k,
              ((((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
                compiledExtraCoinProb k s₀.1 s₀.2.2.1 p_bits s₀.2.2.2 : ℝ) : ℂ) •
                ((generalSlotKraus (unsplitUnitary (evalCliffordTWord (compiledSlotWord sk hm Q_F c_F P_pos lam hα s₀.1 s₀.2.1))) s₀.2.2.1)ᴴ *
                 generalSlotKraus (unsplitUnitary (evalCliffordTWord (compiledSlotWord sk hm Q_F c_F P_pos lam hα s₀.1 s₀.2.1))) s₀.2.2.1) :=
          Finset.sum_congr rfl fun s₀ _ => hinner s₀
        rw [hsum_s0]
        simp only [Fintype.sum_prod_type]
        have hsum_ξ : ∀ b g o,
            ∑ ξ : QubitVec m,
              ((((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
                compiledExtraCoinProb k b o p_bits ξ : ℝ) : ℂ) •
                ((generalSlotKraus (unsplitUnitary (evalCliffordTWord (compiledSlotWord sk hm Q_F c_F P_pos lam hα b g))) o)ᴴ *
                 generalSlotKraus (unsplitUnitary (evalCliffordTWord (compiledSlotWord sk hm Q_F c_F P_pos lam hα b g))) o) =
              ((((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) •
                ((generalSlotKraus (unsplitUnitary (evalCliffordTWord (compiledSlotWord sk hm Q_F c_F P_pos lam hα b g))) o)ᴴ *
                 generalSlotKraus (unsplitUnitary (evalCliffordTWord (compiledSlotWord sk hm Q_F c_F P_pos lam hα b g))) o) := by
          intro b g o
          rw [← Finset.sum_smul]
          congr 1
          rw [← Complex.ofReal_sum, ← Finset.mul_sum, compiledExtraCoinProb_sum, mul_one]
        simp_rw [hsum_ξ, ← Finset.smul_sum,
          sum_generalSlotKraus_complete _ (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ]
        rw [smul_smul, smul_smul]
        have hscalar : ((((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) *
            (((4 * k) ^ m : ℕ) : ℂ) * (((2 ^ m : ℕ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          have h4k_r : (4 * (k : ℝ)) ^ m ≠ 0 := by positivity
          have h2_r : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hrew : ((4 * (k : ℝ)) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * (((4 * k) ^ m : ℕ) : ℝ) * (((2 ^ m : ℕ) : ℝ)) = 1 := by
            push_cast
            calc ((4 * (k : ℝ)) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * (4 * (k : ℝ)) ^ m * (2 : ℝ) ^ m
                = (((4 * (k : ℝ)) ^ m)⁻¹ * (4 * (k : ℝ)) ^ m) * (((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m) := by ring
              _ = 1 * 1 := by rw [inv_mul_cancel₀ h4k_r, inv_mul_cancel₀ h2_r]
              _ = 1 := mul_one 1
          rw [hrew, Complex.ofReal_one]
        rw [hscalar, one_smul]

/-- **Inductive TV distance bound for `compiledMultiSlotPOVM` (`L` slots):**
    `tvDist (compiledMultiSlotPOVM.measure ρ) (multiSlotPOVM.measure ρ) ≤ L * (α_slot + 2 m 2^{-p_bits})`! -/
theorem compiledMultiSlotPOVM_tvDist_le (sk : SolovayKitaevSpec) {n m k s_F : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P_pos : Fin m → PauliString n) (lam : ℝ) {α_slot : ℝ} (hα : 0 < α_slot)
    (p_bits : ℕ) :
    let F : HermitianMat (QubitVec n) ℂ := ∑ r : Fin s_F, c_F r • pauliHerm (Q_F r)
    ∀ (L : ℕ) (ρ : MState (QubitVec n)),
      tvDist ((compiledMultiSlotPOVM sk hm hk Q_F c_F P_pos lam hα p_bits L).measure ρ)
             ((multiSlotPOVM F (fun i => singleTestOp (P_pos i)) lam hk L).measure ρ) ≤
        (L : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by
  intro F L
  induction L with
  | zero =>
      intro ρ
      unfold tvDist
      have h1 : ∀ traj : Fin 0 → SlotOutcome m k,
          (((compiledMultiSlotPOVM sk hm hk Q_F c_F P_pos lam hα p_bits 0).measure ρ) traj : ℝ) -
          (((multiSlotPOVM F (fun i => singleTestOp (P_pos i)) lam hk 0).measure ρ) traj : ℝ) = 0 := fun traj => by
        have huniq : Unique (Fin 0 → SlotOutcome m k) := inferInstance
        have hA : (((compiledMultiSlotPOVM sk hm hk Q_F c_F P_pos lam hα p_bits 0).measure ρ) traj : ℝ) = 1 := by
          have hn := ((compiledMultiSlotPOVM sk hm hk Q_F c_F P_pos lam hα p_bits 0).measure ρ).normalized
          rw [Fintype.sum_unique] at hn; rwa [Subsingleton.elim traj default]
        have hB : (((multiSlotPOVM F (fun i => singleTestOp (P_pos i)) lam hk 0).measure ρ) traj : ℝ) = 1 := by
          have hn := ((multiSlotPOVM F (fun i => singleTestOp (P_pos i)) lam hk 0).measure ρ).normalized
          rw [Fintype.sum_unique] at hn; rwa [Subsingleton.elim traj default]
        linarith
      simp [h1]
  | succ L ih =>
      intro ρ
      let M_comp := compiledMultiSlotPOVM sk hm hk Q_F c_F P_pos lam hα p_bits L
      let M_ideal := multiSlotPOVM F (fun i => singleTestOp (P_pos i)) lam hk L
      let R_pos : Fin m → HermitianMat (QubitVec n) ℂ := fun i => singleTestOp (P_pos i)
      let eCons : (SlotOutcome m k × (Fin L → SlotOutcome m k)) ≃ (Fin (L + 1) → SlotOutcome m k) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, Fin.tail f)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun f => Fin.cons_self_tail f }
      let U_c : (Fin m → Fin (4 * k)) → QubitVec m → Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec (4 * k) × QubitVec n) ℂ :=
        fun b g => unsplitUnitary (evalCliffordTWord (compiledSlotWord sk hm Q_F c_F P_pos lam hα b g))
      let U_i : (Fin m → Fin (4 * k)) → QubitVec m → Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec (4 * k) × QubitVec n) ℂ :=
        fun b g => unitaryEvol (hashedSlotHam F R_pos lam b g) 1
      have htr_aux : ∀ (w₀ wt : ℂ) (K₀ Kt R : Matrix (QubitVec n) (QubitVec n) ℂ),
          ((w₀ * wt) • (K₀ᴴ * Ktᴴ * (Kt * K₀)) * R).trace =
            w₀ * ((wt • (Ktᴴ * Kt)) * (K₀ * R * K₀ᴴ)).trace := fun w₀ wt K₀ Kt R => by
        rw [← smul_smul]
        simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [show (K₀ᴴ * Ktᴴ * (Kt * K₀) * R).trace = (Ktᴴ * Kt * (K₀ * R * K₀ᴴ)).trace from by
          calc (K₀ᴴ * Ktᴴ * (Kt * K₀) * R).trace
              = (K₀ᴴ * (Ktᴴ * Kt * K₀ * R)).trace := by simp only [Matrix.mul_assoc]
            _ = (Ktᴴ * Kt * K₀ * R * K₀ᴴ).trace := Matrix.trace_mul_comm _ _
            _ = (Ktᴴ * Kt * (K₀ * R * K₀ᴴ)).trace := by simp only [Matrix.mul_assoc]]
      have hprob_c : ∀ (s₀ : SlotOutcome m k) (tail : Fin L → SlotOutcome m k),
          (((compiledMultiSlotPOVM sk hm hk Q_F c_F P_pos lam hα p_bits (L + 1)).measure ρ) (Fin.cons s₀ tail) : ℝ) =
            ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * compiledExtraCoinProb k s₀.1 s₀.2.2.1 p_bits s₀.2.2.2 *
              (((jointSlotPOVM M_comp).measure (mstateConj (U_c s₀.1 s₀.2.1)
                (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))
                (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (s₀.2.2.1, tail) : ℝ) := fun s₀ tail => by
        rw [jointSlotPOVM_measure_eq]
        change Complex.re (((compiledTrajWeight p_bits (Fin.cons s₀ tail) : ℂ) •
          ((compiledTrajKraus sk hm Q_F c_F P_pos lam hα (L + 1) (Fin.cons s₀ tail))ᴴ *
           compiledTrajKraus sk hm Q_F c_F P_pos lam hα (L + 1) (Fin.cons s₀ tail))) * ρ.m).trace = _
        have hw : compiledTrajWeight p_bits (Fin.cons s₀ tail) =
            ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * compiledExtraCoinProb k s₀.1 s₀.2.2.1 p_bits s₀.2.2.2 *
              compiledTrajWeight p_bits tail := by
          unfold compiledTrajWeight; rw [Fin.prod_univ_succ]; rfl
        have hM_c : (M_comp.mats tail).mat =
            (compiledTrajWeight p_bits tail : ℂ) •
              ((compiledTrajKraus sk hm Q_F c_F P_pos lam hα L tail)ᴴ *
                compiledTrajKraus sk hm Q_F c_F P_pos lam hα L tail) := rfl
        rw [hw, compiledTrajKraus_cons, Complex.ofReal_mul, Matrix.conjTranspose_mul, hM_c]
        dsimp only [U_c]
        rw [htr_aux, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hprob_i : ∀ (s₀ : SlotOutcome m k) (tail : Fin L → SlotOutcome m k),
          (((multiSlotPOVM F R_pos lam hk (L + 1)).measure ρ) (Fin.cons s₀ tail) : ℝ) =
            ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * extraCoinProb k s₀.1 s₀.2.2.1 s₀.2.2.2 *
              (((jointSlotPOVM M_ideal).measure (mstateConj (U_i s₀.1 s₀.2.1)
                (unitaryEvol_unitary _ 1)
                (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (s₀.2.2.1, tail) : ℝ) := fun s₀ tail => by
        rw [jointSlotPOVM_measure_eq, generalSlotKraus_eq_slotKraus]
        change Complex.re (((trajWeight (Fin.cons s₀ tail) : ℂ) •
          ((trajKraus F R_pos lam (L + 1) (Fin.cons s₀ tail))ᴴ *
           trajKraus F R_pos lam (L + 1) (Fin.cons s₀ tail))) * ρ.m).trace = _
        have hw : trajWeight (Fin.cons s₀ tail) =
            ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * extraCoinProb k s₀.1 s₀.2.2.1 s₀.2.2.2 *
              trajWeight tail := by
          unfold trajWeight; rw [Fin.prod_univ_succ]; rfl
        have hM_i : (M_ideal.mats tail).mat =
            (trajWeight tail : ℂ) •
              ((trajKraus F R_pos lam L tail)ᴴ * trajKraus F R_pos lam L tail) := rfl
        rw [hw, trajKraus_cons, Complex.ofReal_mul, Matrix.conjTranspose_mul, hM_i,
          htr_aux, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      unfold tvDist
      rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
      change (1 / 2 : ℝ) * ∑ s₀, ∑ tail,
          |(((compiledMultiSlotPOVM sk hm hk Q_F c_F P_pos lam hα p_bits (L + 1)).measure ρ) (Fin.cons s₀ tail) : ℝ) -
           (((multiSlotPOVM F R_pos lam hk (L + 1)).measure ρ) (Fin.cons s₀ tail) : ℝ)| ≤ _
      simp only [hprob_c, hprob_i, Fintype.sum_prod_type]
      let diffBG : (Fin m → Fin (4 * k)) → QubitVec m → ℝ := fun b g =>
        ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
          |compiledExtraCoinProb k b o p_bits ξ *
              (((jointSlotPOVM M_comp).measure (mstateConj (U_c b g)
                (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))
                (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ) -
           extraCoinProb k b o ξ *
              (((jointSlotPOVM M_ideal).measure (mstateConj (U_i b g)
                (unitaryEvol_unitary _ 1)
                (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ)|
      have hbg : ∀ b g, (1 / 2 : ℝ) * diffBG b g ≤
          ((L + 1 : ℕ) : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by
        intro b g
        dsimp only [diffBG]
        let P_cc := (jointSlotPOVM M_comp).measure (mstateConj (U_c b g)
          (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))
          (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))
        let P_ic := (jointSlotPOVM M_comp).measure (mstateConj (U_i b g)
          (unitaryEvol_unitary _ 1)
          (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))
        let P_ii := (jointSlotPOVM M_ideal).measure (mstateConj (U_i b g)
          (unitaryEvol_unitary _ 1)
          (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))
        have htri : ∀ o ξ tail,
            |compiledExtraCoinProb k b o p_bits ξ * (P_cc (o, tail) : ℝ) -
             extraCoinProb k b o ξ * (P_ii (o, tail) : ℝ)| ≤
            |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| * (P_cc (o, tail) : ℝ) +
            extraCoinProb k b o ξ * |(P_cc (o, tail) : ℝ) - (P_ic (o, tail) : ℝ)| +
            extraCoinProb k b o ξ * |(P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)| := fun o ξ tail => by
          have h1 : compiledExtraCoinProb k b o p_bits ξ * (P_cc (o, tail) : ℝ) -
              extraCoinProb k b o ξ * (P_ii (o, tail) : ℝ) =
              (compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ) * (P_cc (o, tail) : ℝ) +
              extraCoinProb k b o ξ * ((P_cc (o, tail) : ℝ) - (P_ic (o, tail) : ℝ)) +
              extraCoinProb k b o ξ * ((P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)) := by ring
          rw [h1]
          have ha1 := abs_add_le
            ((compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ) * (P_cc (o, tail) : ℝ) +
             extraCoinProb k b o ξ * ((P_cc (o, tail) : ℝ) - (P_ic (o, tail) : ℝ)))
            (extraCoinProb k b o ξ * ((P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)))
          have ha2 := abs_add_le
            ((compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ) * (P_cc (o, tail) : ℝ))
            (extraCoinProb k b o ξ * ((P_cc (o, tail) : ℝ) - (P_ic (o, tail) : ℝ)))
          rw [abs_mul, abs_of_nonneg (extraCoinProb_nonneg k b o ξ)] at ha1
          rw [abs_mul, abs_of_nonneg (prob_nonneg P_cc (o, tail)),
            abs_mul, abs_of_nonneg (extraCoinProb_nonneg k b o ξ)] at ha2
          linarith
        have hT1 : (1 / 2 : ℝ) * ∑ o, ∑ ξ, ∑ tail,
            |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| * (P_cc (o, tail) : ℝ) ≤
            2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
          have hpull : ∀ o, (1 / 2 : ℝ) * ∑ ξ, ∑ tail,
              |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| * (P_cc (o, tail) : ℝ) =
              ((1 / 2 : ℝ) * ∑ ξ, |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ|) *
                (∑ tail, (P_cc (o, tail) : ℝ)) := fun o => by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
          rw [Finset.mul_sum]
          simp_rw [hpull]
          calc ∑ o, ((1 / 2 : ℝ) * ∑ ξ, |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ|) *
                (∑ tail, (P_cc (o, tail) : ℝ))
              ≤ ∑ o, (2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) * (∑ tail, (P_cc (o, tail) : ℝ)) :=
                Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_right (compiledExtraCoinProb_l1_le k b o p_bits)
                  (Finset.sum_nonneg fun tail _ => prob_nonneg P_cc (o, tail))
            _ = 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) * ∑ o, ∑ tail, (P_cc (o, tail) : ℝ) :=
                (Finset.mul_sum _ _ _).symm
            _ = 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
                have hnorm := P_cc.normalized; rw [Fintype.sum_prod_type] at hnorm; rw [hnorm, mul_one]
        have hT2 : (1 / 2 : ℝ) * ∑ o, ∑ ξ, ∑ tail,
            extraCoinProb k b o ξ * |(P_cc (o, tail) : ℝ) - (P_ic (o, tail) : ℝ)| ≤ α_slot := by
          have hsum_ξ : ∀ o, ∑ ξ, ∑ tail, extraCoinProb k b o ξ * |(P_cc (o, tail) : ℝ) - (P_ic (o, tail) : ℝ)| =
              ∑ tail, |(P_cc (o, tail) : ℝ) - (P_ic (o, tail) : ℝ)| := fun o => by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, extraCoinProb_sum, one_mul]
          simp_rw [hsum_ξ]
          have htv_eq : (1 / 2 : ℝ) * ∑ o, ∑ tail, |(P_cc (o, tail) : ℝ) - (P_ic (o, tail) : ℝ)| =
              tvDist P_cc P_ic := by
            unfold tvDist; rw [Fintype.sum_prod_type]
          rw [htv_eq]
          exact (compiledSlotWord_spec sk hm Q_F c_F P_pos lam hα b g).2 _ (jointSlotPOVM M_comp) _
        have hT3 : (1 / 2 : ℝ) * ∑ o, ∑ ξ, ∑ tail,
            extraCoinProb k b o ξ * |(P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)| ≤
            (L : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by
          have hsum_ξ : ∀ o, ∑ ξ, ∑ tail, extraCoinProb k b o ξ * |(P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)| =
              ∑ tail, |(P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)| := fun o => by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, extraCoinProb_sum, one_mul]
          simp_rw [hsum_ξ]
          rw [Finset.mul_sum]
          have hper_o : ∀ o : QubitVec (4 * k),
              (1 / 2 : ℝ) * ∑ tail, |(P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)| ≤
                (∑ tail, (P_ii (o, tail) : ℝ)) *
                  ((L : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) := by
            intro o
            let K := slotKraus F R_pos lam b g o
            let A : Matrix (QubitVec n) (QubitVec n) ℂ := K * ρ.m * Kᴴ
            have hA_psd : A.PosSemidef := by
              have hρ := HermitianMat.zero_le_iff.mp ρ.nonneg
              simpa [A, Matrix.mul_assoc] using hρ.mul_mul_conjTranspose_same K
            have hA_H : A.IsHermitian := hA_psd.isHermitian
            let p_o : ℝ := A.trace.re
            have hpo_eq : p_o = ∑ tail, (P_ii (o, tail) : ℝ) := by
              have hterm : ∀ tail, (P_ii (o, tail) : ℝ) = Complex.re ((M_ideal.mats tail).mat * A).trace := fun tail => by
                dsimp only [P_ii, U_i, A, K]
                rw [jointSlotPOVM_measure_eq, generalSlotKraus_eq_slotKraus]
              simp_rw [hterm, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
              have hMsum : ∑ tail, (M_ideal.mats tail).mat = 1 := by
                have := congrArg HermitianMat.mat M_ideal.normalized
                rwa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at this
              rw [hMsum, Matrix.one_mul]
            rw [← hpo_eq]
            by_cases hpo_pos : 0 < p_o
            · let σ_o : MState (QubitVec n) :=
                { M := mkHerm (((p_o⁻¹ : ℝ) : ℂ) • A) (by
                    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA_H.eq])
                  nonneg := by
                    refine HermitianMat.zero_le_iff.mpr ?_
                    change (((p_o⁻¹ : ℝ) : ℂ) • A).PosSemidef
                    have hsmul : ((p_o⁻¹ : ℝ) : ℂ) • A = p_o⁻¹ • A := by
                      ext i j; simp [Complex.real_smul]
                    rw [hsmul]
                    exact hA_psd.smul (inv_nonneg.mpr hpo_pos.le)
                  tr := by
                    change Complex.re (((p_o⁻¹ : ℝ) : ℂ) • A).trace = 1
                    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
                      Complex.ofReal_im, zero_mul, sub_zero]
                    exact inv_mul_cancel₀ hpo_pos.ne' }
              have hscale : ∀ tail, |(P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)| =
                  p_o * |(M_comp.measure σ_o tail : ℝ) - (M_ideal.measure σ_o tail : ℝ)| := fun tail => by
                have h1 : (P_ic (o, tail) : ℝ) = p_o * (M_comp.measure σ_o tail : ℝ) := by
                  dsimp only [P_ic, U_i]
                  rw [jointSlotPOVM_measure_eq, generalSlotKraus_eq_slotKraus]
                  change Complex.re ((M_comp.mats tail).mat * A).trace =
                    p_o * Complex.re ((M_comp.mats tail).mat * (((p_o⁻¹ : ℝ) : ℂ) • A)).trace
                  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero, ← mul_assoc p_o p_o⁻¹, mul_inv_cancel₀ hpo_pos.ne', one_mul]
                have h2 : (P_ii (o, tail) : ℝ) = p_o * (M_ideal.measure σ_o tail : ℝ) := by
                  dsimp only [P_ii, U_i]
                  rw [jointSlotPOVM_measure_eq, generalSlotKraus_eq_slotKraus]
                  change Complex.re ((M_ideal.mats tail).mat * A).trace =
                    p_o * Complex.re ((M_ideal.mats tail).mat * (((p_o⁻¹ : ℝ) : ℂ) • A)).trace
                  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero, ← mul_assoc p_o p_o⁻¹, mul_inv_cancel₀ hpo_pos.ne', one_mul]
                rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos hpo_pos]
              simp_rw [hscale, ← Finset.mul_sum]
              rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
              exact mul_le_mul_of_nonneg_left (ih σ_o) hpo_pos.le
            · have hpo_0 : p_o = 0 := le_antisymm (not_lt.mp hpo_pos) (by
                rw [hpo_eq]; exact Finset.sum_nonneg fun tail _ => prob_nonneg P_ii (o, tail))
              have hA0 : A = 0 := by
                have htr_im : A.trace.im = 0 := by
                  simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
                  exact Finset.sum_eq_zero fun x _ => by
                    have hx : star (A x x) = A x x := by
                      have h := congrFun₂ hA_H.eq x x
                      simpa [Matrix.conjTranspose_apply] using h
                    have him := congrArg Complex.im hx
                    simp only [Complex.star_def, Complex.conj_im] at him
                    linarith
                have htr0 : A.trace = 0 := Complex.ext hpo_0 htr_im
                exact (Matrix.PosSemidef.trace_eq_zero_iff hA_psd).mp htr0
              have hzero : ∀ tail, (P_ic (o, tail) : ℝ) = 0 ∧ (P_ii (o, tail) : ℝ) = 0 := fun tail => by
                dsimp only [P_ic, P_ii, U_i]
                rw [jointSlotPOVM_measure_eq, jointSlotPOVM_measure_eq, generalSlotKraus_eq_slotKraus]
                change Complex.re ((M_comp.mats tail).mat * A).trace = 0 ∧
                  Complex.re ((M_ideal.mats tail).mat * A).trace = 0
                simp [hA0]
              simp [hzero, hpo_0]
          calc ∑ o, (1 / 2 : ℝ) * ∑ tail, |(P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)|
              ≤ ∑ o, (∑ tail, (P_ii (o, tail) : ℝ)) * ((L : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) :=
                Finset.sum_le_sum fun o _ => hper_o o
            _ = (∑ o, ∑ tail, (P_ii (o, tail) : ℝ)) * ((L : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) :=
                (Finset.sum_mul _ _ _).symm
            _ = (L : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by
                have hnorm := P_ii.normalized; rw [Fintype.sum_prod_type] at hnorm; rw [hnorm, one_mul]
        have hsum_le : (1 / 2 : ℝ) * ∑ o, ∑ ξ, ∑ tail,
            |compiledExtraCoinProb k b o p_bits ξ * (P_cc (o, tail) : ℝ) -
             extraCoinProb k b o ξ * (P_ii (o, tail) : ℝ)| ≤
            (1 / 2 : ℝ) * ∑ o, ∑ ξ, ∑ tail,
              (|compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| * (P_cc (o, tail) : ℝ) +
               extraCoinProb k b o ξ * |(P_cc (o, tail) : ℝ) - (P_ic (o, tail) : ℝ)| +
               extraCoinProb k b o ξ * |(P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun ξ _ =>
            Finset.sum_le_sum fun tail _ => htri o ξ tail) (by norm_num)
        simp only [Finset.sum_add_distrib, mul_add] at hsum_le
        push_cast; linarith
      have hfactor : ∀ b g,
          ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
            |((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * compiledExtraCoinProb k b o p_bits ξ *
                (((jointSlotPOVM M_comp).measure (mstateConj (U_c b g)
                  (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))
                  (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ) -
             ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * extraCoinProb k b o ξ *
                (((jointSlotPOVM M_ideal).measure (mstateConj (U_i b g)
                  (unitaryEvol_unitary _ 1)
                  (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ)| =
          ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * diffBG b g := fun b g => by
        dsimp only [diffBG]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun tail _ => ?_
        have hnn : 0 ≤ ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ := by positivity
        have hsub : ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * compiledExtraCoinProb k b o p_bits ξ *
              (((jointSlotPOVM M_comp).measure (mstateConj (U_c b g)
                (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))
                (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ) -
            ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * extraCoinProb k b o ξ *
              (((jointSlotPOVM M_ideal).measure (mstateConj (U_i b g)
                (unitaryEvol_unitary _ 1)
                (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ) =
            (((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹) *
              (compiledExtraCoinProb k b o p_bits ξ *
                (((jointSlotPOVM M_comp).measure (mstateConj (U_c b g)
                  (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))
                  (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ) -
               extraCoinProb k b o ξ *
                (((jointSlotPOVM M_ideal).measure (mstateConj (U_i b g)
                  (unitaryEvol_unitary _ 1)
                  (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ)) := by ring
        rw [hsub, abs_mul, abs_of_nonneg hnn]
      simp_rw [hfactor]
      rw [Finset.mul_sum]
      calc ∑ b : Fin m → Fin (4 * k),
            (1 / 2 : ℝ) * ∑ g : QubitVec m, ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * diffBG b g
          = ∑ b : Fin m → Fin (4 * k), ∑ g : QubitVec m,
              ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * ((1 / 2 : ℝ) * diffBG b g) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
        _ ≤ ∑ _b : Fin m → Fin (4 * k), ∑ _g : QubitVec m,
              ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
                (((L + 1 : ℕ) : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) :=
            Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun g _ =>
              mul_le_mul_of_nonneg_left (hbg b g) (by positivity)
        _ = ((L + 1 : ℕ) : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
            have h4k_r : (4 * (k : ℝ)) ^ m ≠ 0 := by positivity
            have h2_r : (2 : ℝ) ^ m ≠ 0 := by positivity
            push_cast; field_simp [h4k_r, h2_r]

/-! ### 5B.3 Compiled Stopping-Quadrature Bell Comparison & `CompiledPauliSavedCircuit` -/

/-- Operator norm bound `‖A ⊗ₖ 1‖ ≤ ‖A‖` for tensoring with an identity register. -/
lemma kronecker_one_l2_opNorm_le {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (A : Matrix d₁ d₁ ℂ) :
    ‖A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)‖ ≤ ‖A‖ := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d₁ × d₂)
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d₁)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)) v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    have hv_norm : ‖v‖ ^ 2 = ∑ b : d₂, ‖(WithLp.toLp 2 fun a : d₁ => v.ofLp (a, b))‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    have hAv_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)) v‖ ^ 2 =
        ∑ b : d₂, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 fun a : d₁ => v.ofLp (a, b))‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      congr 2
      change ((A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)) *ᵥ v.ofLp) (a, b) = (A *ᵥ fun a' => v.ofLp (a', b)) a
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [hAv_norm, mul_pow, hv_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hb := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 fun a : d₁ => v.ofLp (a, b))
    have hnormA : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ = ‖A‖ := (Matrix.l2_opNorm_def A).symm
    rw [hnormA] at hb
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hsqrt

/-- Replacing a unitary `U` by `V` on register 1 of `ρ ⊗ᴹ σ` shifts ANY 2-register POVM by
    at most `‖e^{i φ} U - V‖`. -/
lemma leftUnitary_tvDist_le_opNorm {d Y : Type} [Fintype d] [DecidableEq d] [Fintype Y]
    (Λ : POVM Y (d × d)) {U V : Matrix d d ℂ}
    (hU : U ∈ Matrix.unitaryGroup d ℂ) (hV : V ∈ Matrix.unitaryGroup d ℂ) (φ : ℝ)
    (ρ σ : MState d) :
    tvDist
      (Λ.measure (mstateConj (U ⊗ₖ (1 : Matrix d d ℂ)) (kronecker_mem_unitary hU (Submonoid.one_mem _)) (ρ ⊗ᴹ σ)))
      (Λ.measure (mstateConj (V ⊗ₖ (1 : Matrix d d ℂ)) (kronecker_mem_unitary hV (Submonoid.one_mem _)) (ρ ⊗ᴹ σ))) ≤
      ‖Complex.exp (Complex.I * (φ : ℂ)) • U - V‖ := by
  have h1 := povm_tvDist_le_opNorm_up_to_phase Λ
    (kronecker_mem_unitary hU (Submonoid.one_mem _))
    (kronecker_mem_unitary hV (Submonoid.one_mem _)) φ (ρ ⊗ᴹ σ)
  have hsub : Complex.exp (Complex.I * (φ : ℂ)) • (U ⊗ₖ (1 : Matrix d d ℂ)) - (V ⊗ₖ (1 : Matrix d d ℂ)) =
      (Complex.exp (Complex.I * (φ : ℂ)) • U - V) ⊗ₖ (1 : Matrix d d ℂ) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.kroneckerMap_apply]; ring
  rw [hsub] at h1
  exact h1.trans (kronecker_one_l2_opNorm_le _)

private lemma comp_continuous_mstateConj_entry {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ρ : MState d) (a b : d) :
    Continuous (fun t : ℝ => (mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ρ).m a b) := by
  have hcU : ∀ x y : d, Continuous (fun t : ℝ => unitaryEvol H t x y) := fun x y =>
    (continuous_apply y).comp ((continuous_apply x).comp (continuous_unitaryEvol H))
  have hdef : (fun t : ℝ => (mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ρ).m a b) =
      fun t => ∑ y : d, (∑ z : d, unitaryEvol H t a z * ρ.m z y) * star (unitaryEvol H t b y) := by
    funext t
    change (unitaryEvol H t * ρ.m * (unitaryEvol H t)ᴴ) a b = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hdef]
  exact continuous_finsetSum _ fun y _ =>
    (continuous_finsetSum _ fun z _ => (hcU a z).mul continuous_const).mul
      (continuous_star.comp (hcU b y))

/-- Midpoint stopping quadrature TV error for `leftUnitaryIntegralPOVM` under any Pauli-sum Hamiltonian
    `H = ∑ i, c i • pauliHerm (P_pos i)` (`app_pauli_gates.tex:11–12`). -/
lemma leftStopping_midpoint_tvDist_le {n m : ℕ} {Y : Type} [Fintype Y]
    (P_pos : Fin m → PauliString n) (c : Fin m → ℝ) (p_bits : ℕ)
    (Λ : POVM Y (QubitVec n × QubitVec n)) (ρ σ : MState (QubitVec n)) :
    let H : HermitianMat (QubitVec n) ℂ := ∑ i : Fin m, c i • pauliHerm (P_pos i)
    let Nq : ℕ := 2 ^ p_bits
    let τ_mid : Fin Nq → ℝ := fun q => ((q.val : ℝ) + 1 / 2) / (Nq : ℝ)
    let μ_mid : ProbDistribution Y :=
      ProbDistribution.mk'
        (fun y => (Nq : ℝ)⁻¹ * ∑ q : Fin Nq,
          (Λ.measure ((mstateConj (unitaryEvol H (τ_mid q)) (unitaryEvol_unitary H _) ρ) ⊗ᴹ σ) y : ℝ))
        (fun y => mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => prob_nonneg _ y))
        (by
          rw [← Finset.mul_sum, Finset.sum_comm]
          have h1 : ∀ q : Fin Nq, ∑ y : Y,
              (Λ.measure ((mstateConj (unitaryEvol H (τ_mid q)) (unitaryEvol_unitary H _) ρ) ⊗ᴹ σ) y : ℝ) = 1 :=
            fun q => (Λ.measure _).normalized
          simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (by positivity))
    tvDist μ_mid ((leftUnitaryIntegralPOVM H Λ).measure (ρ ⊗ᴹ σ)) ≤
      (∑ i : Fin m, |c i|) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
  intro H Nq τ_mid μ_mid
  have hNq_pos : (0 : ℝ) < (Nq : ℝ) := by dsimp only [Nq]; positivity
  let f : Y → ℝ → ℝ := fun y τ =>
    (Λ.measure ((mstateConj (unitaryEvol H τ) (unitaryEvol_unitary H τ) ρ) ⊗ᴹ σ) y : ℝ)
  have hf_cont : ∀ y : Y, Continuous (f y) := fun y => by
    change Continuous (fun τ : ℝ => Complex.re ((Λ.mats y).mat * ((mstateConj (unitaryEvol H τ) (unitaryEvol_unitary H τ) ρ) ⊗ᴹ σ).m).trace)
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
    refine continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun a₂ _ =>
      continuous_finsetSum _ fun b₁ _ => continuous_finsetSum _ fun b₂ _ => ?_
    refine continuous_const.mul ?_
    change Continuous (fun τ : ℝ => (mstateConj (unitaryEvol H τ) (unitaryEvol_unitary H τ) ρ).m b₁ a₁ * σ.m b₂ a₂)
    exact (comp_continuous_mstateConj_entry H ρ b₁ a₁).mul continuous_const
  -- Step 1: pointwise TV bound between `τ_mid q` and any `τ ∈ [q / Nq, (q + 1) / Nq]`!
  let P_flat : Fin m → PauliString (n + n) := fun i => pauliAppend (P_pos i) (fun _ => .I)
  let H_flat : HermitianMat (QubitVec (n + n)) ℂ := ∑ i : Fin m, c i • pauliHerm (P_flat i)
  have hH_flat_eq : ∀ τ : ℝ, unsplitUnitary (unitaryEvol H_flat τ) =
      unitaryEvol H τ ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := fun τ => by
    have hH_sub : H_flat.mat = (H.mat ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)).submatrix
        (splitQubitEquiv n n) (splitQubitEquiv n n) := by
      dsimp only [H_flat, H, P_flat]
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum]
      ext x y
      simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        HermitianMat.mat_smul, pauliHerm_mat, Matrix.smul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp := congrFun₂ (pauliMat_pauliAppend (P_pos i) (fun _ : Fin n => Pauli1.I)) x y
      have hI : pauliMat (fun _ : Fin n => Pauli1.I) = 1 := pauliMat_one_str
      rw [hI] at hp
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] at hp
      rw [hp]; simp only [Complex.real_smul]; ring
    have h1 : unsplitUnitary (unitaryEvol H_flat τ) = unitaryEvol (kronH H 1) τ := by
      refine unitaryEvol_unique_of_hasDerivAt (kronH H 1)
        (g := fun t => unsplitUnitary (unitaryEvol H_flat t))
        (by ext p q; simp [unsplitUnitary, unitaryEvol_zero, Matrix.one_apply]) ?_ τ
      intro s
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec n × QubitVec n)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec n × QubitVec n)
      let _ : NormedAlgebra ℝ (Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) :=
        NormedAlgebra.restrictScalars ℝ ℂ _
      refine hasDerivAt_pi.mpr fun p => hasDerivAt_pi.mpr fun q => ?_
      have hd := hasDerivAt_unitaryEvol H_flat s
      have hpt := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hd) ((splitQubitEquiv n n).symm p))) ((splitQubitEquiv n n).symm q)
      refine hpt.congr_deriv ?_
      change (((-Complex.I) • H_flat.mat) * unitaryEvol H_flat s) ((splitQubitEquiv n n).symm p) ((splitQubitEquiv n n).symm q) =
        (((-Complex.I) • (H.mat ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))) * unsplitUnitary (unitaryEvol H_flat s)) p q
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hH_sub, unsplitUnitary, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp (splitQubitEquiv n n).symm]
      refine Finset.sum_congr rfl fun r _ => by simp
    have h2 : unitaryEvol H τ ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ) = unitaryEvol (kronH H 1) τ := by
      refine unitaryEvol_unique_of_hasDerivAt (kronH H 1)
        (g := fun t => unitaryEvol H t ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
        (by rw [unitaryEvol_zero, Matrix.one_kronecker_one]) ?_ τ
      intro s
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec n × QubitVec n)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec n × QubitVec n)
      let _ : NormedAlgebra ℝ (Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) :=
        NormedAlgebra.restrictScalars ℝ ℂ _
      refine hasDerivAt_pi.mpr fun p => hasDerivAt_pi.mpr fun q => ?_
      have hd := hasDerivAt_unitaryEvol H s
      have hpt := ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hd) p.1)) q.1).mul_const ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) p.2 q.2)
      refine hpt.congr_deriv ?_
      change (((-Complex.I) • H.mat) * unitaryEvol H s) p.1 q.1 * (1 : Matrix (QubitVec n) (QubitVec n) ℂ) p.2 q.2 =
        (((-Complex.I) • (kronH H (1 : HermitianMat (QubitVec n) ℂ)).mat) * (unitaryEvol H s ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))) p q
      simp only [kronH_mat, HermitianMat.mat_one, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs <;> simp
    exact h1.trans h2.symm
  have hU_kron : ∀ τ : ℝ,
      (mstateConj (unitaryEvol H τ) (unitaryEvol_unitary H τ) ρ) ⊗ᴹ σ =
      mstateConj (unitaryEvol H τ ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
        (kronecker_mem_unitary (unitaryEvol_unitary H τ) (Submonoid.one_mem _)) (ρ ⊗ᴹ σ) := fun τ => by
    apply MState.ext_m
    change (unitaryEvol H τ * ρ.m * (unitaryEvol H τ)ᴴ) ⊗ₖ σ.m =
      (unitaryEvol H τ ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) * (ρ.m ⊗ₖ σ.m) *
        (unitaryEvol H τ ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  let Λ_flat : POVM Y (QubitVec (n + n)) := pullbackPOVM_equiv (splitQubitEquiv n n) Λ
  let ω_flat : MState (QubitVec (n + n)) := (ρ ⊗ᴹ σ).relabel (splitQubitEquiv n n)
  have hf_flat : ∀ y τ, f y τ = (Λ_flat.measure (mstateConj (unitaryEvol H_flat τ) (unitaryEvol_unitary H_flat τ) ω_flat) y : ℝ) := by
    intro y τ
    dsimp only [f]
    have hst_flat : (mstateConj (unitaryEvol H τ) (unitaryEvol_unitary H τ) ρ) ⊗ᴹ σ =
        mstateConj (unsplitUnitary (unitaryEvol H_flat τ))
          (unsplitUnitary_mem_unitary (unitaryEvol_unitary H_flat τ)) (ρ ⊗ᴹ σ) := by
      rw [hU_kron τ]
      apply MState.ext_m
      change (unitaryEvol H τ ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) * (ρ ⊗ᴹ σ).m *
          (unitaryEvol H τ ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ =
        unsplitUnitary (unitaryEvol H_flat τ) * (ρ ⊗ᴹ σ).m * (unsplitUnitary (unitaryEvol H_flat τ))ᴴ
      rw [hH_flat_eq τ]
    rw [hst_flat]
    change Complex.re ((Λ.mats y).mat * (unsplitUnitary (unitaryEvol H_flat τ) * (ρ ⊗ᴹ σ).m *
        (unsplitUnitary (unitaryEvol H_flat τ))ᴴ)).trace =
      Complex.re (((Λ.mats y).mat.submatrix (splitQubitEquiv n n) (splitQubitEquiv n n)) *
        (unitaryEvol H_flat τ * (ρ ⊗ᴹ σ).m.submatrix (splitQubitEquiv n n) (splitQubitEquiv n n) *
          (unitaryEvol H_flat τ)ᴴ)).trace
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      unsplitUnitary, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp (splitQubitEquiv n n).symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp (splitQubitEquiv n n).symm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Equiv.apply_symm_apply]; congr 1
    rw [← Equiv.sum_comp (splitQubitEquiv n n).symm]
    refine Finset.sum_congr rfl fun r _ => ?_; congr 1
    rw [← Equiv.sum_comp (splitQubitEquiv n n).symm]
    refine Finset.sum_congr rfl fun t _ => by simp
  have hpt_tv : ∀ (q : Fin Nq) (τ : ℝ), (q.val : ℝ) / (Nq : ℝ) ≤ τ → τ ≤ ((q.val + 1 : ℕ) : ℝ) / (Nq : ℝ) →
      (1 / 2 : ℝ) * ∑ y : Y, |f y (τ_mid q) - f y τ| ≤ (∑ i : Fin m, |c i|) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
    intro q τ hlo hhi
    have hround : |τ_mid q - τ| ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by
      have h2p : (2 : ℝ) ^ (-(p_bits : ℝ)) = (Nq : ℝ)⁻¹ := by
        dsimp only [Nq]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]; push_cast; rfl
      rw [h2p, abs_le]
      have h1 : ((q.val + 1 : ℕ) : ℝ) / (Nq : ℝ) = ((q.val : ℝ) + 1) / (Nq : ℝ) := by push_cast; rfl
      rw [h1] at hhi
      have hinv : (Nq : ℝ)⁻¹ = 1 / (Nq : ℝ) := (one_div _).symm
      rw [hinv]; dsimp only [τ_mid]
      constructor
      · have hpos : (0 : ℝ) < (Nq : ℝ) := hNq_pos
        nlinarith [div_mul_cancel₀ ((q.val : ℝ) + 1 / 2) hpos.ne',
          div_mul_cancel₀ ((q.val : ℝ) + 1) hpos.ne', div_mul_cancel₀ (1 : ℝ) hpos.ne']
      · have hpos : (0 : ℝ) < (Nq : ℝ) := hNq_pos
        nlinarith [div_mul_cancel₀ ((q.val : ℝ) + 1 / 2) hpos.ne',
          div_mul_cancel₀ (q.val : ℝ) hpos.ne', div_mul_cancel₀ (1 : ℝ) hpos.ne']
    have htv := pauli_stopping_rounding_tv P_flat c hround Λ_flat ω_flat
    have heq : (1 / 2 : ℝ) * ∑ y : Y, |f y (τ_mid q) - f y τ| =
        tvDist (Λ_flat.measure (mstateConj (unitaryEvol H_flat (τ_mid q)) (unitaryEvol_unitary H_flat _) ω_flat))
               (Λ_flat.measure (mstateConj (unitaryEvol H_flat τ) (unitaryEvol_unitary H_flat _) ω_flat)) := by
      unfold tvDist; simp_rw [hf_flat]
    rw [heq]; exact htv
  -- Step 2: express `μ_mid y - μ_cont y = ∑ q, ∫ τ in (q/Nq)..((q+1)/Nq), (f y (τ_mid q) - f y τ)`!
  let grid : ℕ → ℝ := fun k => (k : ℝ) / (Nq : ℝ)
  have hgrid0 : grid 0 = 0 := by simp [grid]
  have hgridN : grid Nq = 1 := by simp [grid, hNq_pos.ne']
  have hdiff_y : ∀ y : Y, (μ_mid y : ℝ) - ((leftUnitaryIntegralPOVM H Λ).measure (ρ ⊗ᴹ σ) y : ℝ) =
      ∑ q : Fin Nq, ∫ τ in grid q.val..grid (q.val + 1), (f y (τ_mid q) - f y τ) := by
    intro y
    rw [leftUnitaryIntegralPOVM_measure]
    have hcont_split : ∫ τ in (0 : ℝ)..1, f y τ =
        ∑ q : Fin Nq, ∫ τ in grid q.val..grid (q.val + 1), f y τ := by
      rw [← hgrid0, ← hgridN, Fin.sum_univ_eq_sum_range (fun k => ∫ τ in grid k..grid (k + 1), f y τ) Nq]
      exact (intervalIntegral.sum_integral_adjacent_intervals (fun k _ => (hf_cont y).intervalIntegrable _ _)).symm
    have hmid_split : (μ_mid y : ℝ) =
        ∑ q : Fin Nq, ∫ _τ in grid q.val..grid (q.val + 1), f y (τ_mid q) := by
      change (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, f y (τ_mid q) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [grid]
      have hlen : ((q.val + 1 : ℕ) : ℝ) / (Nq : ℝ) - (q.val : ℝ) / (Nq : ℝ) = (Nq : ℝ)⁻¹ := by
        push_cast; field_simp [hNq_pos.ne']; ring
      rw [hlen]
    rw [hmid_split, hcont_split, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact (intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) ((hf_cont y).intervalIntegrable _ _)).symm
  unfold tvDist
  simp_rw [hdiff_y]
  have hgrid_le : ∀ q : Fin Nq, grid q.val ≤ grid (q.val + 1) := fun q => by
    dsimp only [grid]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ q.val) hNq_pos.le
  calc (1 / 2 : ℝ) * ∑ y : Y, |∑ q : Fin Nq, ∫ τ in grid q.val..grid (q.val + 1), (f y (τ_mid q) - f y τ)|
      ≤ (1 / 2 : ℝ) * ∑ y : Y, ∑ q : Fin Nq, ∫ τ in grid q.val..grid (q.val + 1), |f y (τ_mid q) - f y τ| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        exact intervalIntegral.abs_integral_le_integral_abs (hgrid_le q)
    _ = ∑ q : Fin Nq, ∫ τ in grid q.val..grid (q.val + 1), ((1 / 2 : ℝ) * ∑ y : Y, |f y (τ_mid q) - f y τ|) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (f := fun y τ => |f y (τ_mid q) - f y τ|)
            (fun y _ => (continuous_abs.comp (continuous_const.sub (hf_cont y))).intervalIntegrable _ _)]
    _ ≤ ∑ q : Fin Nq, ∫ _τ in grid q.val..grid (q.val + 1), ((∑ i : Fin m, |c i|) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by
        refine Finset.sum_le_sum fun q _ => ?_
        refine intervalIntegral.integral_mono_on (hgrid_le q)
          ((continuous_const.mul (continuous_finsetSum _ fun y _ => (continuous_const.sub (hf_cont y)).abs)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun τ hτ => hpt_tv q τ hτ.1 hτ.2
    _ = (∑ i : Fin m, |c i|) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
        have hlen : ∀ q : Fin Nq, ∫ _τ in grid q.val..grid (q.val + 1), ((∑ i : Fin m, |c i|) * (2 : ℝ) ^ (-(p_bits : ℝ))) =
            (Nq : ℝ)⁻¹ * ((∑ i : Fin m, |c i|) * (2 : ℝ) ^ (-(p_bits : ℝ))) := fun q => by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          dsimp only [grid]
          have h1 : ((q.val + 1 : ℕ) : ℝ) / (Nq : ℝ) - (q.val : ℝ) / (Nq : ℝ) = (Nq : ℝ)⁻¹ := by
            push_cast; field_simp [hNq_pos.ne']; ring
          rw [h1]
        simp_rw [hlen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hNq_pos.ne', one_mul]

/-- Clifford+T gate word on `n` qubits (0 ancillas) compiling `scale • branchH F R lam z`. -/
noncomputable def compiledBranchWord (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (c_F : Fin m → ℝ) (lam : ℝ)
    (z : QubitVec m) (scale : ℝ) {α_pulse : ℝ} (hα : 0 < α_pulse) :
    List (CliffordTGate n) :=
  (compile_pauli_pulse_cliffordT sk hm P_pos (fun i => scale * (c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2)) hα).choose

lemma branchH_eq_pauliSum {n m : ℕ} (P_pos : Fin m → PauliString n) (c_F : Fin m → ℝ)
    (lam : ℝ) (z : QubitVec m) :
    branchH (∑ i : Fin m, c_F i • pauliHerm (P_pos i)) (fun i => singleTestOp (P_pos i)) lam z =
      ∑ i : Fin m, (c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2) • pauliHerm (P_pos i) := by
  unfold branchH singleTestOp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← add_smul]
  congr 1; ring

lemma compiledBranchWord_spec (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (c_F : Fin m → ℝ) (lam : ℝ)
    (z : QubitVec m) (scale : ℝ) {α_pulse : ℝ} (hα : 0 < α_pulse) :
    let F : HermitianMat (QubitVec n) ℂ := ∑ i : Fin m, c_F i • pauliHerm (P_pos i)
    let H_br := branchH F (fun i => singleTestOp (P_pos i)) lam z
    let D : ℝ := ∑ i : Fin m, |scale * (c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2)|
    let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α_pulse)))
    let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * (m : ℝ) / α_pulse)))
    let w := compiledBranchWord sk hm P_pos c_F lam z scale hα
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - unitaryEvol H_br scale‖ ≤ α_pulse ∧
      w.length ≤ R * m * (8 * n + sk.gateCount 1 p) := by
  intro F H_br D R p w
  obtain ⟨φ, herr, hlen, _, _, _⟩ :=
    (compile_pauli_pulse_cliffordT sk hm P_pos (fun i => scale * (c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2)) hα).choose_spec
  have hU_eq : unitaryEvol (∑ i : Fin m, (scale * (c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2)) • pauliHerm (P_pos i)) 1 =
      unitaryEvol H_br scale := by
    have hH : (∑ i : Fin m, (scale * (c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2)) • pauliHerm (P_pos i)) = scale • H_br := by
      dsimp only [H_br]; rw [branchH_eq_pauliSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
    rw [hH]; unfold unitaryEvol; congr 1
    ext a b; simp [HermitianMat.mat_smul, Complex.real_smul]; ring
  refine ⟨φ, ?_, by simpa [w, compiledBranchWord, D, R, p] using hlen⟩
  rw [← hU_eq]
  exact herr

/-- Compiled `t`-slot replay + midpoint stopping quadrature + exact Clifford `bellPOVM n`
    on `2 * n` live qubits (0 extra ancillas, exactly 2 copies along every transcript!). -/
noncomputable def compiledLeftSlotReplayProto (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (c_F : Fin m → ℝ) (lam : ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    (t : ℕ) → List (CliffordTGate n) → AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2
  | 0, w_acc =>
      let eZ : Fin (Fintype.card (QubitVec m)) ≃ QubitVec m := (Fintype.equivFin (QubitVec m)).symm
      have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
      have hNq : 0 < 2 ^ p_bits := pow_pos (by norm_num) p_bits
      have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
      have : Nonempty (Fin (2 ^ p_bits)) := ⟨⟨0, hNq⟩⟩
      protoBind (protoConstRand hcardZ (unifProb (α := Fin (Fintype.card (QubitVec m))))) fun iz =>
        let z := eZ iz
        protoBind (protoConstRand hNq (unifProb (α := Fin (2 ^ p_bits)))) fun q =>
          let τ_q : ℝ := ((q.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ)
          let w_tot := compiledBranchWord sk hm P_pos c_F lam z τ_q hα ++ w_acc
          twoCopyStep (unitaryPullbackPOVM (evalCliffordTWord w_tot ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
            (kronecker_mem_unitary (evalCliffordTWord_mem_unitary w_tot) (Submonoid.one_mem _)) (bellPOVM n))
  | t + 1, w_acc =>
      let eZ : Fin (Fintype.card (QubitVec m)) ≃ QubitVec m := (Fintype.equivFin (QubitVec m)).symm
      have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
      have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
      protoBind (protoConstRand hcardZ (unifProb (α := Fin (Fintype.card (QubitVec m))))) fun iz =>
        let z := eZ iz
        let w_step := compiledBranchWord sk hm P_pos c_F lam z 1 hα
        compiledLeftSlotReplayProto sk hm P_pos c_F lam hα p_bits t (w_step ++ w_acc)

lemma compiledLeftSlotReplayProto_copies (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (c_F : Fin m → ℝ) (lam : ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    ∀ (t : ℕ) (w_acc : List (CliffordTGate n))
      (τ : AdaptiveBatchProtocol.Transcript (compiledLeftSlotReplayProto sk hm P_pos c_F lam hα p_bits t w_acc)),
      AdaptiveBatchProtocol.transcriptCopies τ ≤ 2
  | 0, w_acc, τ => by
      dsimp only [compiledLeftSlotReplayProto] at τ
      refine (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
        (fun τ₁ => (protoConstRand_copies _ _ τ₁).le)
        (fun _ τ₂ => (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
          (fun τa => (protoConstRand_copies _ _ τa).le)
          (fun _ τb => (twoCopyStep_copies _ τb).le) τ₂).trans_eq (by omega)) τ).trans_eq (by omega)
  | t + 1, w_acc, τ => by
      dsimp only [compiledLeftSlotReplayProto] at τ
      refine (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
        (fun τ₁ => (protoConstRand_copies _ _ τ₁).le)
        (fun iz τ₂ => compiledLeftSlotReplayProto_copies sk hm P_pos c_F lam hα p_bits t
          (compiledBranchWord sk hm P_pos c_F lam ((Fintype.equivFin (QubitVec m)).symm iz) 1 hα ++ w_acc) τ₂)
        τ).trans_eq (by omega)

lemma compiledLeftSlotReplayProto_tv (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (c_F : Fin m → ℝ) (lam : ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    let F : HermitianMat (QubitVec n) ℂ := ∑ i : Fin m, c_F i • pauliHerm (P_pos i)
    let D_br : ℝ := (∑ i : Fin m, |c_F i|) + |lam| * (m : ℝ) / 2
    ∀ (t : ℕ) (w_acc : List (CliffordTGate n)) (U_acc : Matrix (QubitVec n) (QubitVec n) ℂ)
      (hU_acc : U_acc ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (φ_acc err_acc : ℝ),
      ‖Complex.exp (Complex.I * (φ_acc : ℂ)) • evalCliffordTWord w_acc - U_acc‖ ≤ err_acc →
      ∀ (ρ : MState (QubitVec n)),
      ProtoOutTVLe id
        (compiledLeftSlotReplayProto sk hm P_pos c_F lam hα p_bits t w_acc)
        (twoCopyStep (unitaryPullbackPOVM (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
          (kronecker_mem_unitary hU_acc (Submonoid.one_mem _))
          (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam (bellPOVM n) t)))
        (AdaptiveBatchProtocol.iidSupply ρ)
        (D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) + ((t + 1 : ℕ) : ℝ) * α_pulse + err_acc) := by
  intro F D_br t
  have hD_branch_le : ∀ z : QubitVec m,
      ∑ i : Fin m, |c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2| ≤ D_br := fun z => by
    calc ∑ i : Fin m, |c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2|
        ≤ ∑ i : Fin m, (|c_F i| + |lam * WUP.WeakMeasurement.qubitSign (z i) / 2|) :=
          Finset.sum_le_sum fun i _ => abs_add_le _ _
      _ = (∑ i : Fin m, |c_F i|) + ∑ i : Fin m, |lam| / 2 := by
          rw [Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hs : |WUP.WeakMeasurement.qubitSign (z i)| = 1 := by unfold WUP.WeakMeasurement.qubitSign; split_ifs <;> norm_num
          rw [hs, mul_one]
      _ = D_br := by simp [D_br]; ring
  have hmul_approx : ∀ {W₁ W₂ U₁ U₂ : Matrix (QubitVec n) (QubitVec n) ℂ}
      (hW₂ : W₂ ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (hU₁ : U₁ ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
      {φ₁ φ₂ e₁ e₂ : ℝ},
      ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • W₁ - U₁‖ ≤ e₁ →
      ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂ - U₂‖ ≤ e₂ →
      ‖Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) • (W₁ * W₂) - U₁ * U₂‖ ≤ e₁ + e₂ := by
    intro W₁ W₂ U₁ U₂ hW₂ hU₁ φ₁ φ₂ e₁ e₂ h1 h2
    have hph : Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ₁ : ℂ)) * Complex.exp (Complex.I * (φ₂ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsp : Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) • (W₁ * W₂) - U₁ * U₂ =
        (Complex.exp (Complex.I * (φ₁ : ℂ)) • W₁ - U₁) * (Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂) +
        U₁ * (Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂ - U₂) := by
      rw [hph, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
    rw [hsp]
    have hnW₂ : ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]
      exact unitary_l2_opNorm_le_one hW₂
    have hnU₁ : ‖U₁‖ ≤ 1 := unitary_l2_opNorm_le_one hU₁
    calc ‖_ + _‖ ≤ ‖(Complex.exp (Complex.I * (φ₁ : ℂ)) • W₁ - U₁) * (Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂)‖ +
          ‖U₁ * (Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂ - U₂)‖ := norm_add_le _ _
      _ ≤ ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • W₁ - U₁‖ * ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂‖ +
          ‖U₁‖ * ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂ - U₂‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ e₁ * 1 + 1 * e₂ := add_le_add
          (mul_le_mul h1 hnW₂ (norm_nonneg _) (le_trans (norm_nonneg _) h1))
          (mul_le_mul hnU₁ h2 (norm_nonneg _) zero_le_one)
      _ = e₁ + e₂ := by ring
  induction t with
  | zero =>
      intro w_acc U_acc hU_acc φ_acc err_acc herr_acc ρ
      refine ProtoOutTVLe.of_tvDist ?_
      -- Compute exact outputLaw of `compiledLeftSlotReplayProto ... 0 w_acc` and compare to `leftReplayPOVM`!
      let eZ : Fin (Fintype.card (QubitVec m)) ≃ QubitVec m := (Fintype.equivFin (QubitVec m)).symm
      have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
      have hNq : 0 < 2 ^ p_bits := pow_pos (by norm_num) p_bits
      have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
      have : Nonempty (Fin (2 ^ p_bits)) := ⟨⟨0, hNq⟩⟩
      let Nq : ℕ := 2 ^ p_bits
      let τ_mid : Fin Nq → ℝ := fun q => ((q.val : ℝ) + 1 / 2) / (Nq : ℝ)
      let P_comp : QubitVec m → Fin Nq → ProbDistribution (Fin n → Qubit × Qubit) := fun z q =>
        let w_tot := compiledBranchWord sk hm P_pos c_F lam z (τ_mid q) hα ++ w_acc
        (bellPOVM n).measure (mstateConj (evalCliffordTWord w_tot ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
          (kronecker_mem_unitary (evalCliffordTWord_mem_unitary w_tot) (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ))
      let P_mid : QubitVec m → ProbDistribution (Fin n → Qubit × Qubit) := fun z =>
        ProbDistribution.mk'
          (fun y => (Nq : ℝ)⁻¹ * ∑ q : Fin Nq,
            ((bellPOVM n).measure ((mstateConj (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam z) (τ_mid q))
              (unitaryEvol_unitary _ _) (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ) y : ℝ))
          (fun y => mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => prob_nonneg _ y))
          (by
            rw [← Finset.mul_sum, Finset.sum_comm]
            have h1 : ∀ q : Fin Nq, ∑ y, ((bellPOVM n).measure
                ((mstateConj (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam z) (τ_mid q))
                  (unitaryEvol_unitary _ _) (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ) y : ℝ) = 1 :=
              fun q => ((bellPOVM n).measure _).normalized
            simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            exact inv_mul_cancel₀ (by positivity))
      let P_ideal : QubitVec m → ProbDistribution (Fin n → Qubit × Qubit) := fun z =>
        (leftUnitaryIntegralPOVM (branchH F (fun i => singleTestOp (P_pos i)) lam z) (bellPOVM n)).measure
          ((mstateConj U_acc hU_acc ρ) ⊗ᴹ ρ)
      -- Show `outputLaw (compiled ... 0 w_acc) y = (card (QubitVec m))⁻¹ * ∑ z, (Nq)⁻¹ * ∑ q, P_comp z q y`
      have hout_c : ∀ y : Fin n → Qubit × Qubit,
          (AdaptiveBatchProtocol.outputLaw (compiledLeftSlotReplayProto sk hm P_pos c_F lam hα p_bits 0 w_acc)
            (AdaptiveBatchProtocol.iidSupply ρ) y : ℝ) =
          (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z : QubitVec m, (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp z q y : ℝ) := by
        intro y
        classical
        change (AdaptiveBatchProtocol.outputLaw
          (protoBind (protoConstRand hcardZ (unifProb (α := Fin (Fintype.card (QubitVec m))))) fun iz =>
            let z := eZ iz
            protoBind (protoConstRand hNq (unifProb (α := Fin (2 ^ p_bits)))) fun q =>
              let τ_q : ℝ := ((q.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ)
              let w_tot := compiledBranchWord sk hm P_pos c_F lam z τ_q hα ++ w_acc
              twoCopyStep (unitaryPullbackPOVM (evalCliffordTWord w_tot ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
                (kronecker_mem_unitary (evalCliffordTWord_mem_unitary w_tot) (Submonoid.one_mem _)) (bellPOVM n)))
          (AdaptiveBatchProtocol.iidSupply ρ) y : ℝ) = _
        rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
        change probEvent (AdaptiveBatchProtocol.transcriptLaw
          (protoBind (protoConstRand hcardZ (unifProb (α := Fin (Fintype.card (QubitVec m))))) fun iz =>
            protoBind (protoConstRand hNq (unifProb (α := Fin (2 ^ p_bits)))) fun q =>
              twoCopyStep (unitaryPullbackPOVM
                (evalCliffordTWord (compiledBranchWord sk hm P_pos c_F lam (eZ iz) (τ_mid q) hα ++ w_acc) ⊗ₖ
                  (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
                (kronecker_mem_unitary (evalCliffordTWord_mem_unitary _) (Submonoid.one_mem _)) (bellPOVM n)))
          (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
        rw [protoBind_probEvent_out (E := (· = y))]
        have hinner1 : ∀ iz : Fin (Fintype.card (QubitVec m)),
            probEvent (AdaptiveBatchProtocol.transcriptLaw
                (protoBind (protoConstRand hNq (unifProb (α := Fin (2 ^ p_bits)))) fun q =>
                  twoCopyStep (unitaryPullbackPOVM
                    (evalCliffordTWord (compiledBranchWord sk hm P_pos c_F lam (eZ iz) (τ_mid q) hα ++ w_acc) ⊗ₖ 1)
                    (kronecker_mem_unitary (evalCliffordTWord_mem_unitary _) (Submonoid.one_mem _)) (bellPOVM n)))
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
            (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp (eZ iz) q y : ℝ) := fun iz => by
          rw [protoBind_probEvent_out (E := (· = y))]
          have hinner2 : ∀ q : Fin Nq,
              probEvent (AdaptiveBatchProtocol.transcriptLaw
                  (twoCopyStep (unitaryPullbackPOVM
                    (evalCliffordTWord (compiledBranchWord sk hm P_pos c_F lam (eZ iz) (τ_mid q) hα ++ w_acc) ⊗ₖ 1)
                    (kronecker_mem_unitary (evalCliffordTWord_mem_unitary _) (Submonoid.one_mem _)) (bellPOVM n)))
                  (AdaptiveBatchProtocol.iidSupply ρ))
                (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
              (P_comp (eZ iz) q y : ℝ) := fun q => by
            have h1 := congrArg (fun p => (p y : ℝ)) (twoCopyStep_outputLaw
              (unitaryPullbackPOVM
                (evalCliffordTWord (compiledBranchWord sk hm P_pos c_F lam (eZ iz) (τ_mid q) hα ++ w_acc) ⊗ₖ 1)
                (kronecker_mem_unitary (evalCliffordTWord_mem_unitary _) (Submonoid.one_mem _)) (bellPOVM n)) ρ)
            rw [unitaryPullbackPOVM_measure] at h1
            simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent, P_comp] using h1
          simp_rw [hinner2]
          rw [probExpect_transcript_eq_output (f := fun q : Fin Nq => (P_comp (eZ iz) q y : ℝ)),
            protoConstRand_outputLaw]
          unfold probExpect unifProb
          simp only [probMk'_apply, Fintype.card_fin, ← Finset.mul_sum]; rfl
        simp_rw [hinner1]
        rw [probExpect_transcript_eq_output (f := fun iz : Fin (Fintype.card (QubitVec m)) =>
            (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp (eZ iz) q y : ℝ)),
          protoConstRand_outputLaw]
        unfold probExpect unifProb
        simp only [probMk'_apply, Fintype.card_fin, ← Finset.mul_sum]
        congr 1; congr 1; exact Equiv.sum_comp eZ (fun z => ∑ q : Fin Nq, (P_comp z q y : ℝ))
      have hout_i : ∀ y : Fin n → Qubit × Qubit,
          (AdaptiveBatchProtocol.outputLaw (twoCopyStep (unitaryPullbackPOVM (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
            (kronecker_mem_unitary hU_acc (Submonoid.one_mem _))
            (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam (bellPOVM n) 0)))
            (AdaptiveBatchProtocol.iidSupply ρ) y : ℝ) =
          (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z : QubitVec m, (P_ideal z y : ℝ) := fun y => by
        rw [twoCopyStep_outputLaw, unitaryPullbackPOVM_measure]
        have hst : mstateConj (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
            (kronecker_mem_unitary hU_acc (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ) =
            (mstateConj U_acc hU_acc ρ) ⊗ᴹ ρ := by
          apply MState.ext_m
          change (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) * (ρ.m ⊗ₖ ρ.m) *
            (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ = (U_acc * ρ.m * U_accᴴ) ⊗ₖ ρ.m
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        rw [hst]
        simp only [leftSlotReplayPOVM, leftReplayPOVM, convexMixPOVM_measure, unifProb,
          probMk'_apply, P_ideal]
        rw [← Finset.mul_sum]
      -- Bound TV for each `z`!
      have hper_z : ∀ z : QubitVec m,
          (1 / 2 : ℝ) * ∑ y, |(Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp z q y : ℝ) - (P_ideal z y : ℝ)| ≤
            D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse + err_acc := by
        intro z
        let P_comp_avg : ProbDistribution (Fin n → Qubit × Qubit) :=
          ProbDistribution.mk' (fun y => (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp z q y : ℝ))
            (fun y => mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => prob_nonneg _ y))
            (by
              rw [← Finset.mul_sum, Finset.sum_comm]
              simp_rw [(P_comp z _).normalized, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
              exact inv_mul_cancel₀ (by positivity))
        have htri := tvDist_triangle P_comp_avg (P_mid z) (P_ideal z)
        have h1 : tvDist P_comp_avg (P_mid z) ≤ α_pulse + err_acc := by
          unfold tvDist
          have hsub : ∀ y, (P_comp_avg y : ℝ) - (P_mid z y : ℝ) =
              (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, ((P_comp z q y : ℝ) -
                ((bellPOVM n).measure ((mstateConj (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam z) (τ_mid q))
                  (unitaryEvol_unitary _ _) (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ) y : ℝ)) := fun y => by
            dsimp only [P_comp_avg, P_mid, probMk'_apply]
            rw [← mul_sub, ← Finset.sum_sub_distrib]
          simp_rw [hsub]
          have hq_bd : ∀ q : Fin Nq,
              (1 / 2 : ℝ) * ∑ y, |(P_comp z q y : ℝ) -
                ((bellPOVM n).measure ((mstateConj (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam z) (τ_mid q))
                  (unitaryEvol_unitary _ _) (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ) y : ℝ)| ≤ α_pulse + err_acc := by
            intro q
            obtain ⟨φ_q, herr_q, _⟩ := compiledBranchWord_spec sk hm P_pos c_F lam z (τ_mid q) hα
            have hcomp_err : ‖Complex.exp (Complex.I * ((φ_q + φ_acc : ℝ) : ℂ)) •
                evalCliffordTWord (compiledBranchWord sk hm P_pos c_F lam z (τ_mid q) hα ++ w_acc) -
                unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam z) (τ_mid q) * U_acc‖ ≤
                α_pulse + err_acc := by
              rw [evalCliffordTWord_append]
              exact hmul_approx (evalCliffordTWord_mem_unitary w_acc) (unitaryEvol_unitary _ _) herr_q herr_acc
            have hst2 : (mstateConj (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam z) (τ_mid q))
                (unitaryEvol_unitary _ _) (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ =
                mstateConj ((unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam z) (τ_mid q) * U_acc) ⊗ₖ 1)
                  (kronecker_mem_unitary (Submonoid.mul_mem _ (unitaryEvol_unitary _ _) hU_acc) (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ) := by
              apply MState.ext_m
              change (unitaryEvol _ _ * (U_acc * ρ.m * U_accᴴ) * (unitaryEvol _ _)ᴴ) ⊗ₖ ρ.m =
                ((unitaryEvol _ _ * U_acc) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) * (ρ.m ⊗ₖ ρ.m) *
                  ((unitaryEvol _ _ * U_acc) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ
              rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
                ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
            rw [hst2]
            exact (leftUnitary_tvDist_le_opNorm (bellPOVM n) (evalCliffordTWord_mem_unitary _)
              (Submonoid.mul_mem _ (unitaryEvol_unitary _ _) hU_acc) (φ_q + φ_acc) ρ ρ).trans hcomp_err
          calc (1 / 2 : ℝ) * ∑ y, |(Nq : ℝ)⁻¹ * ∑ q : Fin Nq, _|
              ≤ (1 / 2 : ℝ) * ∑ y, (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, |_| := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
                rw [abs_mul, abs_of_nonneg (by positivity)]
                exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ = (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, ((1 / 2 : ℝ) * ∑ y, |_|) := by
                simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]; ring
            _ ≤ (Nq : ℝ)⁻¹ * ∑ _q : Fin Nq, (α_pulse + err_acc) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hq_bd q) (by positivity)
            _ = α_pulse + err_acc := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ (by positivity : (Nq : ℝ) ≠ 0), one_mul]
        have h2 : tvDist (P_mid z) (P_ideal z) ≤ D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
          have hst := leftStopping_midpoint_tvDist_le P_pos (fun i => c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2)
            p_bits (bellPOVM n) (mstateConj U_acc hU_acc ρ) ρ
          rw [← branchH_eq_pauliSum] at hst
          exact hst.trans (mul_le_mul_of_nonneg_right (hD_branch_le z) (by positivity))
        change tvDist P_comp_avg (P_ideal z) ≤ _; linarith
      unfold tvDist
      simp_rw [hout_c, hout_i]
      have hcard_pos : (0 : ℝ) < (Fintype.card (QubitVec m) : ℝ) := Nat.cast_pos.mpr hcardZ
      calc (1 / 2 : ℝ) * ∑ y, |(Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z, _ - (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z, _|
          ≤ (1 / 2 : ℝ) * ∑ y, (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z : QubitVec m,
              |(Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp z q y : ℝ) - (P_ideal z y : ℝ)| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
            rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z : QubitVec m,
              ((1 / 2 : ℝ) * ∑ y, |(Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp z q y : ℝ) - (P_ideal z y : ℝ)|) := by
            simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]; ring
        _ ≤ (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ _z : QubitVec m, (D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse + err_acc) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hper_z z) (by positivity)
        _ = D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) + ((0 + 1 : ℕ) : ℝ) * α_pulse + err_acc := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hcard_pos.ne', one_mul, zero_add, Nat.cast_one]
  | succ t ih =>
      intro w_acc U_acc hU_acc φ_acc err_acc herr_acc ρ
      let eZ : Fin (Fintype.card (QubitVec m)) ≃ QubitVec m := (Fintype.equivFin (QubitVec m)).symm
      have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
      have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
      -- Decompose ideal `twoCopyStep (unitaryPullbackPOVM (U_acc ⊗ 1) (leftSlotReplayPOVM ... (t+1)))`
      -- as `protoBind (protoConstRand unif) (fun iz => twoCopyStep (unitaryPullbackPOVM ((U_z * U_acc) ⊗ 1) (leftSlotReplayPOVM ... t)))`!
      let idealStep : AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
        protoBind (protoConstRand hcardZ (unifProb (α := Fin (Fintype.card (QubitVec m))))) fun iz =>
          let z := eZ iz
          let U_z := unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam z) 1
          twoCopyStep (unitaryPullbackPOVM ((U_z * U_acc) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
            (kronecker_mem_unitary (Submonoid.mul_mem _ (unitaryEvol_unitary _ 1) hU_acc) (Submonoid.one_mem _))
            (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam (bellPOVM n) t))
      have hideal_eq : AdaptiveBatchProtocol.outputLaw idealStep (AdaptiveBatchProtocol.iidSupply ρ) =
          AdaptiveBatchProtocol.outputLaw (twoCopyStep (unitaryPullbackPOVM (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
            (kronecker_mem_unitary hU_acc (Submonoid.one_mem _))
            (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam (bellPOVM n) (t + 1))))
            (AdaptiveBatchProtocol.iidSupply ρ) := by
        classical
        ext y
        rw [twoCopyStep_outputLaw, unitaryPullbackPOVM_measure]
        simp only [leftSlotReplayPOVM, leftReducedStepPOVM, convexMixPOVM_measure, unifProb,
          probMk'_apply]
        rw [← Finset.mul_sum]
        rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
        change probEvent (AdaptiveBatchProtocol.transcriptLaw idealStep (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
        dsimp only [idealStep]
        rw [protoBind_probEvent_out (E := (· = y))]
        have hinner : ∀ iz : Fin (Fintype.card (QubitVec m)),
            probEvent (AdaptiveBatchProtocol.transcriptLaw
                (twoCopyStep (unitaryPullbackPOVM
                  ((unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 * U_acc) ⊗ₖ 1) _
                  (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam (bellPOVM n) t)))
                (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
            ((unitaryPullbackPOVM (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 ⊗ₖ 1)
              (kronecker_mem_unitary (unitaryEvol_unitary _ 1) (Submonoid.one_mem _))
              (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam (bellPOVM n) t)).measure
              (mstateConj (U_acc ⊗ₖ 1) (kronecker_mem_unitary hU_acc (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ)) y : ℝ) := fun iz => by
          have h1 := congrArg (fun p => (p y : ℝ)) (twoCopyStep_outputLaw
            (unitaryPullbackPOVM
              ((unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 * U_acc) ⊗ₖ 1)
              (kronecker_mem_unitary (Submonoid.mul_mem _ (unitaryEvol_unitary _ 1) hU_acc) (Submonoid.one_mem _))
              (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam (bellPOVM n) t)) ρ)
          rw [unitaryPullbackPOVM_measure] at h1
          rw [unitaryPullbackPOVM_measure]
          have hconj : mstateConj ((unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 * U_acc) ⊗ₖ 1)
              (kronecker_mem_unitary (Submonoid.mul_mem _ (unitaryEvol_unitary _ 1) hU_acc) (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ) =
              mstateConj (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 ⊗ₖ 1)
                (kronecker_mem_unitary (unitaryEvol_unitary _ 1) (Submonoid.one_mem _))
                (mstateConj (U_acc ⊗ₖ 1) (kronecker_mem_unitary hU_acc (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ)) := by
            apply MState.ext_m
            change ((unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 * U_acc) ⊗ₖ
                (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) * (ρ ⊗ᴹ ρ).m *
                ((unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 * U_acc) ⊗ₖ
                  (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ =
              (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 ⊗ₖ
                (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) *
                ((U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) * (ρ ⊗ᴹ ρ).m *
                  (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ) *
                (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 ⊗ₖ
                  (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ
            have hmul : (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 * U_acc) ⊗ₖ
                (1 : Matrix (QubitVec n) (QubitVec n) ℂ) =
                (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 ⊗ₖ
                  (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) *
                (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
            rw [hmul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          rw [← hconj]
          simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent] using h1
        simp_rw [hinner]
        rw [probExpect_transcript_eq_output (f := fun iz : Fin (Fintype.card (QubitVec m)) =>
          ((unitaryPullbackPOVM (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 ⊗ₖ 1)
            (kronecker_mem_unitary (unitaryEvol_unitary _ 1) (Submonoid.one_mem _))
            (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam (bellPOVM n) t)).measure
            (mstateConj (U_acc ⊗ₖ 1) (kronecker_mem_unitary hU_acc (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ)) y : ℝ)),
          protoConstRand_outputLaw]
        unfold probExpect unifProb
        simp only [probMk'_apply, Fintype.card_fin, ← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp eZ (fun z : QubitVec m =>
          ((unitaryPullbackPOVM (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam z) 1 ⊗ₖ 1)
            (kronecker_mem_unitary (unitaryEvol_unitary _ 1) (Submonoid.one_mem _))
            (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam (bellPOVM n) t)).measure
            (mstateConj (U_acc ⊗ₖ 1) (kronecker_mem_unitary hU_acc (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ)) y : ℝ))
      have hbind := ProtoOutTVLe.protoBindVal
        (ProtoOutTVLe.refl (protoConstRand hcardZ (unifProb (α := Fin (Fintype.card (QubitVec m))))) (AdaptiveBatchProtocol.iidSupply ρ))
        (K₁ := fun iz => compiledLeftSlotReplayProto sk hm P_pos c_F lam hα p_bits t
          (compiledBranchWord sk hm P_pos c_F lam (eZ iz) 1 hα ++ w_acc))
        (K₂ := fun iz => twoCopyStep (unitaryPullbackPOVM
          ((unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 * U_acc) ⊗ₖ 1)
          (kronecker_mem_unitary (Submonoid.mul_mem _ (unitaryEvol_unitary _ 1) hU_acc) (Submonoid.one_mem _))
          (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam (bellPOVM n) t)))
        (fun iz => by
          obtain ⟨φ_z, herr_z, _⟩ := compiledBranchWord_spec sk hm P_pos c_F lam (eZ iz) 1 hα
          have herr_new : ‖Complex.exp (Complex.I * ((φ_z + φ_acc : ℝ) : ℂ)) •
              evalCliffordTWord (compiledBranchWord sk hm P_pos c_F lam (eZ iz) 1 hα ++ w_acc) -
              unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam (eZ iz)) 1 * U_acc‖ ≤ α_pulse + err_acc := by
            rw [evalCliffordTWord_append]
            exact hmul_approx (evalCliffordTWord_mem_unitary w_acc) (unitaryEvol_unitary _ 1) herr_z herr_acc
          exact ih _ _ (Submonoid.mul_mem _ (unitaryEvol_unitary _ 1) hU_acc) (φ_z + φ_acc) (α_pulse + err_acc) herr_new ρ)
      intro f hf0 hf1
      have heq_f : probExpect (AdaptiveBatchProtocol.transcriptLaw idealStep (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
          probExpect (AdaptiveBatchProtocol.transcriptLaw
            (twoCopyStep (unitaryPullbackPOVM (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
              (kronecker_mem_unitary hU_acc (Submonoid.one_mem _))
              (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam (bellPOVM n) (t + 1))))
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
        rw [probExpect_transcript_eq_output, probExpect_transcript_eq_output, hideal_eq]
      rw [← heq_f]
      refine (hbind f hf0 hf1).trans ?_
      push_cast; linarith

/-- Saved Pauli circuit carrying explicit Pauli-sum field coefficients `fieldCoeffs : Fin nMix → Fin m → ℝ`
    so every readout and Bell-comparison pulse compiles to Clifford+T with 0 extra ancillas! -/
structure CompiledPauliSavedCircuit (n m : ℕ) where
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
  fieldCoeffs : Fin nMix → Fin m → ℝ

namespace CompiledPauliSavedCircuit

def toIdeal {n m : ℕ} (C : CompiledPauliSavedCircuit n m) : PauliSavedCircuit n m where
  P_pos := C.P_pos
  u := C.u
  hu := C.hu
  k := C.k
  hk := C.hk
  L := C.L
  hL := C.hL
  nMix := C.nMix
  hnMix := C.hnMix
  weights := C.weights
  fields := fun j => ∑ i : Fin m, C.fieldCoeffs j i • pauliHerm (C.P_pos i)

def lam {n m : ℕ} (C : CompiledPauliSavedCircuit n m) : ℝ := 2 * C.u / Real.sqrt (C.L : ℝ)

lemma lam_eq {n m : ℕ} (C : CompiledPauliSavedCircuit n m) : C.lam = C.toIdeal.lam := rfl

/-- Compiled single-copy CountSketch readout protocol (`1` copy, `4 k + n ≤ 2 n` live qubits, 0 ancillas). -/
noncomputable def compiledReadoutProto (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (C : CompiledPauliSavedCircuit n m) {α_slot : ℝ} (hα : 0 < α_slot) (p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin C.L → SlotOutcome m C.k) 2 :=
  let : Nonempty (Fin (4 * C.k)) := ⟨⟨0, by have := C.hk; omega⟩⟩
  protoBind (protoConstRand C.hnMix (roundCumProbDist C.weights p_bits)) fun j =>
    singleCopyStep (compiledMultiSlotPOVM sk hm C.hk C.P_pos (C.fieldCoeffs j) C.P_pos C.lam hα p_bits C.L)

lemma compiledReadoutProto_copies (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (C : CompiledPauliSavedCircuit n m) {α_slot : ℝ} (hα : 0 < α_slot) (p_bits : ℕ)
    (τ : AdaptiveBatchProtocol.Transcript (C.compiledReadoutProto sk hm hα p_bits)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ 1 := by
  let : Nonempty (Fin (4 * C.k)) := ⟨⟨0, by have := C.hk; omega⟩⟩
  unfold compiledReadoutProto at τ
  exact (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 1) _ _
    (fun τ₁ => (protoConstRand_copies _ _ τ₁).le)
    (fun _ τ₂ => (singleCopyStep_copies _ τ₂).le) τ).trans_eq (by omega)

lemma compiledReadoutProto_tv (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (C : CompiledPauliSavedCircuit n m) {α_slot : ℝ} (hα : 0 < α_slot) (p_bits : ℕ)
    (ρ : MState (QubitVec n)) :
    ProtoOutTVLe id (C.compiledReadoutProto sk hm hα p_bits) C.toIdeal.readoutProto
      (AdaptiveBatchProtocol.iidSupply ρ)
      ((C.nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
        (C.L : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) := by
  classical
  let : Nonempty (Fin (4 * C.k)) := ⟨⟨0, by have := C.hk; omega⟩⟩
  unfold compiledReadoutProto PauliSavedCircuit.readoutProto
  refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) ?_ (fun j => ?_)
  · refine ProtoOutTVLe.of_tvDist ?_
    change tvDist ((protoConstRand C.hnMix (roundCumProbDist C.weights p_bits)).outputLaw (AdaptiveBatchProtocol.iidSupply ρ))
      ((protoConstRand C.hnMix C.weights).outputLaw (AdaptiveBatchProtocol.iidSupply ρ)) ≤ _
    rw [protoConstRand_outputLaw, protoConstRand_outputLaw]
    exact roundCumProbDist_tvDist_le C.weights p_bits
  · refine ProtoOutTVLe.of_tvDist ?_
    change tvDist ((singleCopyStep (compiledMultiSlotPOVM sk hm C.hk C.P_pos (C.fieldCoeffs j) C.P_pos C.lam hα p_bits C.L)).outputLaw (AdaptiveBatchProtocol.iidSupply ρ))
      ((singleCopyStep (multiSlotPOVM (C.toIdeal.fields j) (fun i => singleTestOp (C.P_pos i)) C.lam C.hk C.L)).outputLaw (AdaptiveBatchProtocol.iidSupply ρ)) ≤ _
    rw [singleCopyStep_outputLaw, singleCopyStep_outputLaw]
    exact compiledMultiSlotPOVM_tvDist_le sk hm C.hk C.P_pos (C.fieldCoeffs j) C.P_pos C.lam hα p_bits C.L ρ

/-- Compiled two-copy Bell comparison protocol (`2` copies, `2 n` live qubits, 0 ancillas). -/
noncomputable def compiledBellCompareProto (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (C : CompiledPauliSavedCircuit n m) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  have : Nonempty (Fin C.L) := ⟨⟨0, C.hL⟩⟩
  protoBind (protoConstRand C.hnMix (roundCumProbDist C.weights p_bits)) fun j =>
    protoBind (protoConstRand C.hL (roundCumProbDist (unifProb (α := Fin C.L)) p_bits)) fun t =>
      compiledLeftSlotReplayProto sk hm C.P_pos (C.fieldCoeffs j) C.lam hα p_bits t.val []

lemma compiledBellCompareProto_copies (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (C : CompiledPauliSavedCircuit n m) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (τ : AdaptiveBatchProtocol.Transcript (C.compiledBellCompareProto sk hm hα p_bits)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ 2 := by
  have : Nonempty (Fin C.L) := ⟨⟨0, C.hL⟩⟩
  unfold compiledBellCompareProto at τ
  exact (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
    (fun τ₁ => (protoConstRand_copies _ _ τ₁).le)
    (fun _ τ₂ => (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
      (fun τa => (protoConstRand_copies _ _ τa).le)
      (fun _ τb => compiledLeftSlotReplayProto_copies sk hm C.P_pos _ C.lam hα p_bits _ [] τb) τ₂).trans_eq (by omega)) τ).trans_eq (by omega)

lemma compiledBellCompareProto_tv (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (C : CompiledPauliSavedCircuit n m) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    {D_F : ℝ} (hDF : ∀ j : Fin C.nMix, ∑ i : Fin m, |C.fieldCoeffs j i| ≤ D_F)
    (ρ : MState (QubitVec n)) :
    ProtoOutTVLe id (C.compiledBellCompareProto sk hm hα p_bits) C.toIdeal.bellCompareProto
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((C.nMix : ℝ) + (C.L : ℝ) + D_F + |C.lam| * (m : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
        (C.L : ℝ) * α_pulse) := by
  have : Nonempty (Fin C.L) := ⟨⟨0, C.hL⟩⟩
  -- Rewrite ideal `C.toIdeal.bellCompareProto` via `protoBind (protoConstRand C.weights) idealInner`!
  let idealInner : Fin C.nMix → AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 := fun j =>
    protoBind (protoConstRand C.hL (unifProb (α := Fin C.L))) fun t =>
      twoCopyStep (leftSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam (bellPOVM n) t.val)
  have hinner_eq : ∀ j : Fin C.nMix,
      AdaptiveBatchProtocol.outputLaw (idealInner j) (AdaptiveBatchProtocol.iidSupply ρ) =
      AdaptiveBatchProtocol.outputLaw
        (twoCopyStep (leftMultiSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam C.L C.hL (bellPOVM n)))
        (AdaptiveBatchProtocol.iidSupply ρ) := fun j => by
    classical
    ext y
    rw [twoCopyStep_outputLaw]
    simp only [leftMultiSlotReplayPOVM, convexMixPOVM_measure, unifProb, probMk'_apply, Fintype.card_fin, ← Finset.mul_sum]
    rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
    change probEvent (AdaptiveBatchProtocol.transcriptLaw (idealInner j) (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
    dsimp only [idealInner]
    rw [protoBind_probEvent_out (E := (· = y))]
    have h1 : ∀ t : Fin C.L,
        probEvent (AdaptiveBatchProtocol.transcriptLaw
            (twoCopyStep (leftSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam (bellPOVM n) t.val))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
        ((leftSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam (bellPOVM n) t.val).measure (ρ ⊗ᴹ ρ) y : ℝ) := fun t => by
      have h2 := congrArg (fun p => (p y : ℝ)) (twoCopyStep_outputLaw
        (leftSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam (bellPOVM n) t.val) ρ)
      simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent] using h2
    simp_rw [h1]
    rw [probExpect_transcript_eq_output (f := fun t : Fin C.L =>
      ((leftSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam (bellPOVM n) t.val).measure (ρ ⊗ᴹ ρ) y : ℝ)),
      protoConstRand_outputLaw]
    unfold probExpect unifProb
    simp only [probMk'_apply, Fintype.card_fin, ← Finset.mul_sum]
  have hstep : ProtoOutTVLe id
      (C.compiledBellCompareProto sk hm hα p_bits)
      (protoBind (protoConstRand C.hnMix C.weights) idealInner)
      (AdaptiveBatchProtocol.iidSupply ρ)
      ((C.nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
        ((C.L : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
          ((D_F + |C.lam| * (m : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + (C.L : ℝ) * α_pulse))) := by
    unfold compiledBellCompareProto
    refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) ?_ (fun j => ?_)
    · refine ProtoOutTVLe.of_tvDist ?_
      rw [protoConstRand_outputLaw, protoConstRand_outputLaw]
      exact roundCumProbDist_tvDist_le C.weights p_bits
    · refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) ?_ (fun t => ?_)
      · refine ProtoOutTVLe.of_tvDist ?_
        rw [protoConstRand_outputLaw, protoConstRand_outputLaw]
        exact roundCumProbDist_tvDist_le _ p_bits
      · have h0 := compiledLeftSlotReplayProto_tv sk hm C.P_pos (C.fieldCoeffs j) C.lam hα p_bits t.val
          [] (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (Submonoid.one_mem _) 0 0
          (by simp [evalCliffordTWord]) ρ
        change ProtoOutTVLe id _ (twoCopyStep (unitaryPullbackPOVM
              ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
              (kronecker_mem_unitary (Submonoid.one_mem _) (Submonoid.one_mem _))
              (leftSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam (bellPOVM n) t.val))) _ _ at h0
        have hp_eq : unitaryPullbackPOVM
              ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
              (kronecker_mem_unitary (Submonoid.one_mem _) (Submonoid.one_mem _))
              (leftSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam (bellPOVM n) t.val) =
            leftSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam (bellPOVM n) t.val := by
          have hPOVM : ∀ {α d : Type} [Fintype α] [Fintype d] [DecidableEq d] {P Q : POVM α d},
              (∀ y, P.mats y = Q.mats y) → P = Q := by
            intro α d _ _ _ P Q h
            cases P; cases Q; congr 1; funext y; exact h y
          refine hPOVM fun y => Subtype.ext ?_
          change (((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ * _ *
            ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))) = _
          simp
        rw [hp_eq] at h0
        refine h0.mono ?_
        have ht_le : ((t.val + 1 : ℕ) : ℝ) ≤ (C.L : ℝ) := by exact_mod_cast t.isLt
        have hDF_j := hDF j
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) by positivity]
  have houter_law : AdaptiveBatchProtocol.outputLaw (protoBind (protoConstRand C.hnMix C.weights) idealInner)
      (AdaptiveBatchProtocol.iidSupply ρ) =
      AdaptiveBatchProtocol.outputLaw C.toIdeal.bellCompareProto (AdaptiveBatchProtocol.iidSupply ρ) := by
    classical
    ext y
    rw [PauliSavedCircuit.bellCompareProto, twoCopyStep_outputLaw, PauliSavedCircuit.bellComparePOVM,
      convexMixPOVM_measure]
    rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
    change probEvent (AdaptiveBatchProtocol.transcriptLaw (protoBind (protoConstRand C.hnMix C.weights) idealInner)
      (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
    rw [protoBind_probEvent_out (E := (· = y))]
    have hstep_j : ∀ j : Fin C.nMix,
        probEvent (AdaptiveBatchProtocol.transcriptLaw (idealInner j) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
        ((leftMultiSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam C.L C.hL (bellPOVM n)).measure (ρ ⊗ᴹ ρ) y : ℝ) := fun j => by
      have h2 := congrArg (fun p => (p y : ℝ)) (hinner_eq j)
      rw [twoCopyStep_outputLaw] at h2
      simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent] using h2
    simp_rw [hstep_j]
    rw [probExpect_transcript_eq_output (f := fun j : Fin C.nMix =>
      ((leftMultiSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam C.L C.hL (bellPOVM n)).measure (ρ ⊗ᴹ ρ) y : ℝ)),
      protoConstRand_outputLaw]
    rfl
  intro f hf0 hf1
  have houter_eq : probExpect (AdaptiveBatchProtocol.transcriptLaw (protoBind (protoConstRand C.hnMix C.weights) idealInner)
        (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw C.toIdeal.bellCompareProto (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
    rw [probExpect_transcript_eq_output, probExpect_transcript_eq_output, houter_law]
  rw [← houter_eq]
  exact (hstep f hf0 hf1).trans (by ring_nf; exact le_rfl)

end CompiledPauliSavedCircuit

end MainTheorem1Compiled

end WUP.PauliTomography
