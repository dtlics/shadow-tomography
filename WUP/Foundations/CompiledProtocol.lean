import WUP.Foundations

/-!
# Compiled Costed Protocols, TV Combinators & Unitary Born-Rule Perturbation (`WUP.Foundations.CompiledProtocol`)

Shared Wave 1 foundation for genuine finite-precision compiled quantum protocols across
`PauliTomography`, `GeneralTomography`, and `ADAPTGradients`.

Depends ONLY on `WUP.Foundations` (zero circularity, fast build).

## Contents
1. **Compositional `AdaptiveBatchProtocol` combinators** (`batchBind`, `batchMap`, `batchSeq`,
   `batchRepeat`, `batchDepSeq`, `batchDepPath`) with exact transcript equivalences, copy bounds,
   and output-law lemmas (`batchSeq_outputLaw`).
2. **`CostedBatchProtocol d Out B`**: adaptive quantum batch protocol with explicit per-step
   executed `gateOps`, `oracleCalls`, `bitOps`, and `liveQubits` accounting:
   - Exact erasure `toProtocol : CostedBatchProtocol d Out B → AdaptiveBatchProtocol d Out B`
     with definitional transcript/law/output/copy correspondence (`P.Transcript = P.toProtocol.Transcript`,
     `transcriptEquiv := Equiv.refl _`).
   - Exact structural counters along every transcript `τ`: `transcriptGates`,
     `transcriptOracleCalls`, `transcriptBitOps`, `transcriptWork := gates + oracles + bitOps`,
     and `transcriptPeakQubits`.
   - Arbitrary finite nonempty outcome measurement constructor `measure` (plus `singleStep`),
     and cost-preserving combinators `costedMap`, `costedBind`, `costedSeq`, `costedRepeat`,
     `costedDepSeq`, `costedDepPath` with exact erasure lemmas and exact additive/max bounds.
3. **Event-level protocol TV combinators (`BatchProtoTVLe`) & dependent-type Sigma chain rule
   (`sigmaBindDist`, `tvDist_probBindSigma_le`)**:
   - `BatchProtoTVLe` (requires no `[Fintype Out]`, definitionally compatible with
     `WUP.PauliTomography.ProtoOutTVLe`) with `.refl`, `.mono`, `.symm`, `.trans`, `.probEvent_le`,
     `.probEvent_ge`, `.of_tvDist`, `.tvDist_outputLaw_le`, `.step`, `.batchMap`, `.batchBind`,
     `.batchBindVal`, `.batchSeq`, `.batchRepeat`, `.batchDepSeq`, `.batchDepPath`, plus direct
     `CostedBatchProtocol` versions.
   - `tvDist_probBindSigma_le` and `tvDist_probBindSigma_le_of_good` working directly on any
     two-stage dependent Sigma distribution whose entries factor as `(p a : ℝ) * (K a b : ℝ)`.
4. **Uniform Born-rule TV perturbation bounds from unitary / vector approximation**:
   - `ketPOVM_tvDist_le`, `isoPullbackPOVM`, `isoPullbackPOVM_tvDist_le`,
   - Left-ancilla (`Anc × Data`): `ancillaUnitaryPOVM`, `unitaryPOVM_tvDist_le`,
     `unitaryPOVM_tvDist_le_opNorm`, `unitaryPOVM_tvDist_le_opNorm_phase`,
   - Right-ancilla (`Data × Anc`): `ancillaRightUnitaryPOVM`, `unitaryRightPOVM_tvDist_le`,
     `unitaryRightPOVM_tvDist_le_opNorm`, `unitaryRightPOVM_tvDist_le_opNorm_phase`,
   - Direct unitary (`Data`): `directUnitaryPOVM`, `directUnitaryPOVM_tvDist_le`,
     `directUnitaryPOVM_tvDist_le_opNorm`,
   - Computational-basis projective POVM `stdBasisPOVM` and basis ket `stdBasisKet`.
-/

noncomputable section

namespace WUP.Foundations

open BigOperators Matrix
open scoped ComplexOrder RealInnerProductSpace

/-! ## Section 1: Compositional Combinators on `AdaptiveBatchProtocol` -/

section AdaptiveCombinators

variable {d : Type} [Fintype d] [DecidableEq d]

private lemma probConst_self' {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (ProbDistribution.constant a a : ℝ) = 1 := by
  simp [ProbDistribution.constant]

private lemma probExpect_halt_eq {Out : Type} {B : ℕ} (out : Out)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (f : Out → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (.halt out : AdaptiveBatchProtocol d Out B) sup)
      (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) = f out := by
  unfold probExpect
  change ∑ τ : PUnit, (ProbDistribution.constant PUnit.unit τ : ℝ) * f out = f out
  rw [Fintype.sum_unique, probConst_self', one_mul]

/-- Sequential composition (`bind`) of `AdaptiveBatchProtocol`s. -/
def batchBind {α β : Type} {B : ℕ} :
    AdaptiveBatchProtocol d α B → (α → AdaptiveBatchProtocol d β B) →
      AdaptiveBatchProtocol d β B
  | .halt a, f => f a
  | .step k hk m hm Λ next, f => .step k hk m hm Λ (fun y => batchBind (next y) f)

/-- Classical output post-processing (`map`) of an `AdaptiveBatchProtocol`. -/
def batchMap {α β : Type} {B : ℕ} (g : α → β) (P : AdaptiveBatchProtocol d α B) :
    AdaptiveBatchProtocol d β B :=
  batchBind P (fun a => .halt (g a))

/-- Transcript equivalence for `batchBind`. -/
def batchBindTranscriptEquiv {α β : Type} {B : ℕ} :
    (P : AdaptiveBatchProtocol d α B) → (f : α → AdaptiveBatchProtocol d β B) →
      AdaptiveBatchProtocol.Transcript (batchBind P f) ≃
        Σ τ₁ : AdaptiveBatchProtocol.Transcript P,
          AdaptiveBatchProtocol.Transcript (f (AdaptiveBatchProtocol.transcriptOut τ₁))
  | .halt _, _ =>
      { toFun := fun τ₂ => ⟨PUnit.unit, τ₂⟩
        invFun := fun p => p.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨⟩, _⟩ => rfl }
  | .step _ _ _ _ _ next, f =>
      { toFun := fun ⟨y, t⟩ =>
          let p := batchBindTranscriptEquiv (next y) f t
          ⟨⟨y, p.1⟩, p.2⟩
        invFun := fun ⟨⟨y, t₁⟩, t₂⟩ =>
          ⟨y, (batchBindTranscriptEquiv (next y) f).symm ⟨t₁, t₂⟩⟩
        left_inv := fun ⟨y, t⟩ => by
          dsimp only
          congr 1
          exact (batchBindTranscriptEquiv (next y) f).symm_apply_apply t
        right_inv := fun ⟨⟨y, t₁⟩, t₂⟩ => by
          dsimp only
          have h := (batchBindTranscriptEquiv (next y) f).apply_symm_apply ⟨t₁, t₂⟩
          cases h1 : (batchBindTranscriptEquiv (next y) f)
              ((batchBindTranscriptEquiv (next y) f).symm ⟨t₁, t₂⟩) with
          | mk a b =>
            rw [h1] at h
            cases h
            rfl }

lemma batchBind_transcriptOut {α β : Type} {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
      (τ : AdaptiveBatchProtocol.Transcript (batchBind P f)),
      AdaptiveBatchProtocol.transcriptOut τ =
        AdaptiveBatchProtocol.transcriptOut (batchBindTranscriptEquiv P f τ).2
  | .halt _, _, _ => rfl
  | .step _ _ _ _ _ next, f, ⟨y, t⟩ => batchBind_transcriptOut (next y) f t

lemma batchBind_transcriptCopies {α β : Type} {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
      (τ : AdaptiveBatchProtocol.Transcript (batchBind P f)),
      AdaptiveBatchProtocol.transcriptCopies τ =
        AdaptiveBatchProtocol.transcriptCopies (batchBindTranscriptEquiv P f τ).1 +
        AdaptiveBatchProtocol.transcriptCopies (batchBindTranscriptEquiv P f τ).2
  | .halt _, _, _ => (Nat.zero_add _).symm
  | .step k _ _ _ _ next, f, ⟨y, t⟩ => by
      change k + AdaptiveBatchProtocol.transcriptCopies t =
        (k + AdaptiveBatchProtocol.transcriptCopies (batchBindTranscriptEquiv (next y) f t).1) +
        AdaptiveBatchProtocol.transcriptCopies (batchBindTranscriptEquiv (next y) f t).2
      rw [batchBind_transcriptCopies (next y) f t, Nat.add_assoc]

lemma batchBind_transcriptLaw_apply {α β : Type} {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
      (sup : AdaptiveBatchProtocol.BatchSupply d B)
      (τ : AdaptiveBatchProtocol.Transcript (batchBind P f)),
      (AdaptiveBatchProtocol.transcriptLaw (batchBind P f) sup τ : ℝ) =
        (AdaptiveBatchProtocol.transcriptLaw P sup (batchBindTranscriptEquiv P f τ).1 : ℝ) *
        (AdaptiveBatchProtocol.transcriptLaw (f (AdaptiveBatchProtocol.transcriptOut
          (batchBindTranscriptEquiv P f τ).1)) sup (batchBindTranscriptEquiv P f τ).2 : ℝ)
  | .halt out, f, sup, τ => by
      change (AdaptiveBatchProtocol.transcriptLaw (f out) sup τ : ℝ) =
        (ProbDistribution.constant PUnit.unit PUnit.unit : ℝ) *
        (AdaptiveBatchProtocol.transcriptLaw (f out) sup τ : ℝ)
      rw [probConst_self', one_mul]
  | .step _ _ _ _ _ next, f, sup, ⟨y, t⟩ => by
      change (_ : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (batchBind (next y) f) sup t : ℝ) =
        ((_ : ℝ) * _) * _
      rw [batchBind_transcriptLaw_apply (next y) f sup t, mul_assoc]
      rfl

lemma batchBind_probExpect {α β : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (g : AdaptiveBatchProtocol.Transcript (batchBind P f) → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (batchBind P f) sup) g =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P sup) (fun τ₁ =>
        probExpect (AdaptiveBatchProtocol.transcriptLaw
            (f (AdaptiveBatchProtocol.transcriptOut τ₁)) sup)
          (fun τ₂ => g ((batchBindTranscriptEquiv P f).symm ⟨τ₁, τ₂⟩))) := by
  unfold probExpect
  rw [← Equiv.sum_comp (batchBindTranscriptEquiv P f).symm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ₂ _ => ?_
  have hlaw := batchBind_transcriptLaw_apply P f sup ((batchBindTranscriptEquiv P f).symm ⟨τ₁, τ₂⟩)
  rw [Equiv.apply_symm_apply] at hlaw
  rw [hlaw, mul_assoc]

lemma batchBind_probExpect_out {α β : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (g : β → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (batchBind P f) sup)
      (fun τ => g (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P sup) (fun τ₁ =>
        probExpect (AdaptiveBatchProtocol.transcriptLaw
            (f (AdaptiveBatchProtocol.transcriptOut τ₁)) sup)
          (fun τ₂ => g (AdaptiveBatchProtocol.transcriptOut τ₂))) := by
  rw [batchBind_probExpect]
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun τ₂ _ => ?_
  congr 2
  dsimp only
  rw [batchBind_transcriptOut, Equiv.apply_symm_apply]

lemma batchBind_probEvent_out {α β : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (E : β → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (batchBind P f) sup)
      (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P sup) (fun τ₁ =>
        probEvent (AdaptiveBatchProtocol.transcriptLaw
            (f (AdaptiveBatchProtocol.transcriptOut τ₁)) sup)
          (fun τ₂ => E (AdaptiveBatchProtocol.transcriptOut τ₂))) := by
  rw [probEvent_eq_expect, batchBind_probExpect_out (g := fun b => if E b then (1 : ℝ) else 0)]
  congr 1
  funext τ₁
  exact (probEvent_eq_expect _ _).symm

lemma batchMap_probExpect_out {α β : Type} {B : ℕ} (g : α → β)
    (P : AdaptiveBatchProtocol d α B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (h : β → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (batchMap g P) sup)
      (fun τ => h (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P sup)
        (fun τ => h (g (AdaptiveBatchProtocol.transcriptOut τ))) := by
  unfold batchMap
  rw [batchBind_probExpect_out]
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  congr 1
  exact probExpect_halt_eq (g (AdaptiveBatchProtocol.transcriptOut τ₁)) sup h

lemma batchMap_probEvent_out {α β : Type} {B : ℕ} (g : α → β)
    (P : AdaptiveBatchProtocol d α B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (E : β → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (batchMap g P) sup)
      (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P sup)
        (fun τ => E (g (AdaptiveBatchProtocol.transcriptOut τ))) := by
  rw [probEvent_eq_expect, batchMap_probExpect_out (h := fun b => if E b then (1 : ℝ) else 0),
    ← probEvent_eq_expect]

/-- Sequential execution of `N` independent protocols, collecting all `N` outputs. -/
def batchSeq {α : Type} {B : ℕ} :
    (N : ℕ) → (Fin N → AdaptiveBatchProtocol d α B) → AdaptiveBatchProtocol d (Fin N → α) B
  | 0, _ => .halt Fin.elim0
  | N + 1, Ps =>
      batchBind (batchSeq N (fun i => Ps i.castSucc)) fun pref =>
        batchMap (fun last => Fin.snoc pref last) (Ps (Fin.last N))

/-- Repeat one `AdaptiveBatchProtocol` `N` times independently. -/
def batchRepeat {α : Type} {B : ℕ} (N : ℕ) (P : AdaptiveBatchProtocol d α B) :
    AdaptiveBatchProtocol d (Fin N → α) B :=
  batchSeq N (fun _ => P)

/-- Sequential execution of `G` independent protocols with dependent output types `α g`. -/
def batchDepSeq {B : ℕ} :
    (G : ℕ) → {α : Fin G → Type} → (∀ g : Fin G, AdaptiveBatchProtocol d (α g) B) →
      AdaptiveBatchProtocol d (∀ g : Fin G, α g) B
  | 0, _, _ => .halt (fun g => Fin.elim0 g)
  | G + 1, α, Ps =>
      batchBind (batchDepSeq G (fun g => Ps g.castSucc)) fun pref =>
        batchMap (fun last => Fin.snoc (α := α) pref last) (Ps (Fin.last G))

/-- Prefix tuple type for adaptive `n`-step dependent-type sequential protocols. -/
abbrev BatchDepPrefix (α : ℕ → Type) (k : ℕ) : Type := (j : Fin k) → α j.val

/-- Adaptive `n`-step dependent-type sequential `AdaptiveBatchProtocol`. -/
def batchDepPath {B : ℕ} (α : ℕ → Type)
    (K : ∀ k : ℕ, BatchDepPrefix α k → AdaptiveBatchProtocol d (α k) B) :
    (n : ℕ) → AdaptiveBatchProtocol d (BatchDepPrefix α n) B
  | 0 => .halt (fun j => Fin.elim0 j)
  | n + 1 =>
      batchBind (batchDepPath α K n) fun pref =>
        batchMap (fun last (j : Fin (n + 1)) => Fin.lastCases last (fun i => pref i) j) (K n pref)

lemma batchSeq_outputLaw {α : Type} [Fintype α] [DecidableEq α] {B : ℕ} :
    ∀ (N : ℕ) (Ps : Fin N → AdaptiveBatchProtocol d α B)
      (sup : AdaptiveBatchProtocol.BatchSupply d B),
      AdaptiveBatchProtocol.outputLaw (batchSeq N Ps) sup =
        probProdPi (fun i : Fin N => AdaptiveBatchProtocol.outputLaw (Ps i) sup)
  | 0, _, sup => by
      ext x
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hx
      rw [AdaptiveBatchProtocol.outputLaw, probMap_apply, probProdPi_apply, Fin.prod_univ_zero]
      change ∑ τ ∈ Finset.univ.filter (fun _ : PUnit => (Fin.elim0 : Fin 0 → α) = Fin.elim0),
        (ProbDistribution.constant PUnit.unit τ : ℝ) = 1
      rw [Finset.filter_true_of_mem (fun _ _ => rfl), Fintype.sum_unique, probConst_self']
  | N + 1, Ps, sup => by
      ext x
      have h1 : (AdaptiveBatchProtocol.outputLaw (batchSeq (N + 1) Ps) sup x : ℝ) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw (batchSeq (N + 1) Ps) sup)
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = x) := by
        classical
        simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent]
      rw [h1, batchSeq, batchBind_probEvent_out (E := fun y => y = x)]
      have hinner : ∀ τ₁ : AdaptiveBatchProtocol.Transcript (batchSeq N (fun i => Ps i.castSucc)),
          probEvent (AdaptiveBatchProtocol.transcriptLaw
              (batchMap (fun last => Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁) last)
                (Ps (Fin.last N))) sup)
            (fun τ₂ => AdaptiveBatchProtocol.transcriptOut τ₂ = x) =
          (if AdaptiveBatchProtocol.transcriptOut τ₁ = Fin.init x then (1 : ℝ) else 0) *
            (AdaptiveBatchProtocol.outputLaw (Ps (Fin.last N)) sup (x (Fin.last N)) : ℝ) := by
        intro τ₁
        rw [batchMap_probEvent_out (E := fun y => y = x)]
        by_cases hpre : AdaptiveBatchProtocol.transcriptOut τ₁ = Fin.init x
        · simp only [hpre, ↓reduceIte, one_mul]
          have hiff : ∀ last : α, Fin.snoc (Fin.init x) last = x ↔ last = x (Fin.last N) :=
            fun last => by
              constructor
              · intro h; have := congrFun h (Fin.last N); simpa [Fin.snoc] using this
              · rintro rfl; exact Fin.snoc_init_self x
          classical
          simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent, hiff]
        · simp only [hpre, ↓reduceIte, zero_mul]
          have hne : ∀ last : α, Fin.snoc (AdaptiveBatchProtocol.transcriptOut τ₁) last ≠ x :=
            fun last heq =>
              hpre (by funext i; have := congrFun heq i.castSucc; simpa [Fin.snoc, Fin.init] using this)
          classical
          simp [probEvent, hne]
      simp_rw [hinner]
      have hpull : probExpect (AdaptiveBatchProtocol.transcriptLaw (batchSeq N (fun i => Ps i.castSucc)) sup)
          (fun τ₁ => (if AdaptiveBatchProtocol.transcriptOut τ₁ = Fin.init x then (1 : ℝ) else 0) *
            (AdaptiveBatchProtocol.outputLaw (Ps (Fin.last N)) sup (x (Fin.last N)) : ℝ)) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw (batchSeq N (fun i => Ps i.castSucc)) sup)
            (fun τ₁ => AdaptiveBatchProtocol.transcriptOut τ₁ = Fin.init x) *
            (AdaptiveBatchProtocol.outputLaw (Ps (Fin.last N)) sup (x (Fin.last N)) : ℝ) := by
        rw [probEvent_eq_expect]
        unfold probExpect
        simp_rw [← mul_assoc, ← Finset.sum_mul]
      rw [hpull]
      have hprev : probEvent (AdaptiveBatchProtocol.transcriptLaw
            (batchSeq N (fun i => Ps i.castSucc)) sup)
          (fun τ₁ => AdaptiveBatchProtocol.transcriptOut τ₁ = Fin.init x) =
          (AdaptiveBatchProtocol.outputLaw (batchSeq N (fun i => Ps i.castSucc)) sup (Fin.init x) : ℝ) := by
        classical
        simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent]
      rw [hprev, batchSeq_outputLaw N (fun i => Ps i.castSucc) sup, probProdPi_apply,
        probProdPi_apply, Fin.prod_univ_castSucc]
      rfl

lemma probExpect_transcript_eq_output {Out : Type} [Fintype Out] [DecidableEq Out] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (f : Out → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw P sup)
      (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.outputLaw P sup) f :=
  (probExpect_map AdaptiveBatchProtocol.transcriptOut _ f).symm

end AdaptiveCombinators

/-! ## Section 2: `CostedBatchProtocol` & Exact Executed Resource Accounting -/

/-- A finite adaptive quantum batch protocol with explicit per-step executed resource accounting:
    - `halt out postBitOps liveQubits`: halt with output `out`, paying `postBitOps` classical
      post-processing bit-operations and holding `liveQubits` live qubits.
    - `step k hk m hm Λ gateOps oracleCalls bitOps liveQubits next`: perform a `k`-copy (`k ≤ B`)
      quantum measurement `Λ : POVM (Fin m) (Fin k → d)` using `gateOps` quantum gates,
      `oracleCalls` block-encoding/oracle queries, `bitOps` classical bit-operations, and
      `liveQubits` simultaneously live qubits, then branch adaptively via `next`.

    Use `CostedBatchProtocol.measure` for arbitrary finite nonempty outcome types `α` with
    `M : POVM α (Fin k → d)`. -/
inductive CostedBatchProtocol (d : Type) [Fintype d] [DecidableEq d]
    (Out : Type) (B : ℕ) : Type 1 where
  | halt (out : Out) (postBitOps liveQubits : ℕ) : CostedBatchProtocol d Out B
  | step (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
      (Λ : POVM (Fin m) (Fin k → d))
      (gateOps oracleCalls bitOps liveQubits : ℕ)
      (next : Fin m → CostedBatchProtocol d Out B) :
      CostedBatchProtocol d Out B

namespace CostedBatchProtocol

variable {d : Type} [Fintype d] [DecidableEq d]
variable {Out : Type} {B : ℕ}

/-- Outcome-reindexing helper scoped to `CostedBatchProtocol` (clash-free with `GeneralTomography`). -/
def reindexPOVM {ι₁ ι₂ d' : Type} [Fintype ι₁] [Fintype ι₂] [Fintype d'] [DecidableEq d']
    (e : ι₁ ≃ ι₂) (M : POVM ι₂ d') : POVM ι₁ d' where
  mats i := M.mats (e i)
  nonneg i := M.nonneg (e i)
  normalized := (Equiv.sum_comp e M.mats).trans M.normalized

lemma reindexPOVM_measure {ι₁ ι₂ d' : Type} [Fintype ι₁] [Fintype ι₂] [Fintype d'] [DecidableEq d']
    (e : ι₁ ≃ ι₂) (M : POVM ι₂ d') (ρ : MState d') (i : ι₁) :
    ((reindexPOVM e M).measure ρ i : ℝ) = (M.measure ρ (e i) : ℝ) := rfl

/-- Smart constructor allowing an arbitrary finite nonempty outcome type `α` and `M : POVM α (Fin k → d)`. -/
def measure {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d))
    (gateOps oracleCalls bitOps liveQubits : ℕ)
    (next : α → CostedBatchProtocol d Out B) :
    CostedBatchProtocol d Out B :=
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  .step k hk (Fintype.card α) Fintype.card_pos (reindexPOVM e.symm M)
    gateOps oracleCalls bitOps liveQubits (fun i => next (e.symm i))

/-- Single-step costed measurement followed immediately by halting with `f y`. -/
def singleStep {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d))
    (gateOps oracleCalls bitOps postBitOps liveQubits : ℕ)
    (f : α → Out) :
    CostedBatchProtocol d Out B :=
  measure hk M gateOps oracleCalls bitOps liveQubits (fun y => .halt (f y) postBitOps liveQubits)

/-- Exact resource-erasure forgetful map to `AdaptiveBatchProtocol`. -/
def toProtocol : CostedBatchProtocol d Out B → AdaptiveBatchProtocol d Out B
  | .halt out _ _ => .halt out
  | .step k hk m hm Λ _ _ _ _ next =>
      .step k hk m hm Λ (fun y => (next y).toProtocol)

/-- Transcript type of a `CostedBatchProtocol`: definitionally identical to `P.toProtocol.Transcript`. -/
abbrev Transcript (P : CostedBatchProtocol d Out B) : Type :=
  AdaptiveBatchProtocol.Transcript P.toProtocol

/-- Definitional equivalence between transcripts of `P` and `P.toProtocol`. -/
def transcriptEquiv (P : CostedBatchProtocol d Out B) :
    P.Transcript ≃ P.toProtocol.Transcript :=
  Equiv.refl _

/-- Classical output of a transcript (definitionally equal to `AdaptiveBatchProtocol.transcriptOut`). -/
abbrev transcriptOut {P : CostedBatchProtocol d Out B} (τ : P.Transcript) : Out :=
  AdaptiveBatchProtocol.transcriptOut τ

/-- Total copies consumed along a transcript (definitionally equal to `AdaptiveBatchProtocol.transcriptCopies`). -/
abbrev transcriptCopies {P : CostedBatchProtocol d Out B} (τ : P.Transcript) : ℕ :=
  AdaptiveBatchProtocol.transcriptCopies τ

/-- Born-rule transcript distribution (definitionally equal to `P.toProtocol.transcriptLaw sup`). -/
abbrev transcriptLaw (P : CostedBatchProtocol d Out B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) : ProbDistribution P.Transcript :=
  AdaptiveBatchProtocol.transcriptLaw P.toProtocol sup

/-- Born-rule output distribution against `sup`. -/
abbrev outputLaw [Fintype Out] [DecidableEq Out] (P : CostedBatchProtocol d Out B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) : ProbDistribution Out :=
  AdaptiveBatchProtocol.outputLaw P.toProtocol sup

/-- Born-rule output distribution on i.i.d. copies of `ρ`. -/
abbrev protocolLaw [Fintype Out] [DecidableEq Out] (P : CostedBatchProtocol d Out B)
    (ρ : MState d) : ProbDistribution Out :=
  AdaptiveBatchProtocol.protocolLaw P.toProtocol ρ

/-- Total quantum gates executed along transcript `τ`. -/
def transcriptGates : {P : CostedBatchProtocol d Out B} → P.Transcript → ℕ
  | .halt _ _ _, _ => 0
  | .step _ _ _ _ _ g _ _ _ _, ⟨_, t⟩ => g + transcriptGates t

/-- Total oracle / block-encoding calls executed along transcript `τ`. -/
def transcriptOracleCalls : {P : CostedBatchProtocol d Out B} → P.Transcript → ℕ
  | .halt _ _ _, _ => 0
  | .step _ _ _ _ _ _ o _ _ _, ⟨_, t⟩ => o + transcriptOracleCalls t

/-- Total classical bit-operations executed along transcript `τ`. -/
def transcriptBitOps : {P : CostedBatchProtocol d Out B} → P.Transcript → ℕ
  | .halt _ b _, _ => b
  | .step _ _ _ _ _ _ _ b _ _, ⟨_, t⟩ => b + transcriptBitOps t

/-- Total executed work (`gates + oracleCalls + bitOps`) along transcript `τ`. -/
def transcriptWork {P : CostedBatchProtocol d Out B} (τ : P.Transcript) : ℕ :=
  transcriptGates τ + transcriptOracleCalls τ + transcriptBitOps τ

/-- Peak number of simultaneously live qubits along transcript `τ`. -/
def transcriptPeakQubits : {P : CostedBatchProtocol d Out B} → P.Transcript → ℕ
  | .halt _ _ q, _ => q
  | .step _ _ _ _ _ _ _ _ q _, ⟨_, t⟩ => max q (transcriptPeakQubits t)

@[simp]
lemma transcriptOut_transcriptEquiv {P : CostedBatchProtocol d Out B} (τ : P.Transcript) :
    AdaptiveBatchProtocol.transcriptOut (P.transcriptEquiv τ) = P.transcriptOut τ := rfl

@[simp]
lemma transcriptCopies_transcriptEquiv {P : CostedBatchProtocol d Out B} (τ : P.Transcript) :
    AdaptiveBatchProtocol.transcriptCopies (P.transcriptEquiv τ) = P.transcriptCopies τ := rfl

@[simp]
lemma transcriptLaw_transcriptEquiv {P : CostedBatchProtocol d Out B}
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (τ : P.Transcript) :
    (P.toProtocol.transcriptLaw sup (P.transcriptEquiv τ) : ℝ) =
      (P.transcriptLaw sup τ : ℝ) := rfl

@[simp]
lemma transcriptGates_halt (out : Out) (b q : ℕ) (τ : Transcript (.halt out b q : CostedBatchProtocol d Out B)) :
    transcriptGates τ = 0 := rfl

@[simp]
lemma transcriptOracleCalls_halt (out : Out) (b q : ℕ) (τ : Transcript (.halt out b q : CostedBatchProtocol d Out B)) :
    transcriptOracleCalls τ = 0 := rfl

@[simp]
lemma transcriptBitOps_halt (out : Out) (b q : ℕ) (τ : Transcript (.halt out b q : CostedBatchProtocol d Out B)) :
    transcriptBitOps τ = b := rfl

@[simp]
lemma transcriptWork_halt (out : Out) (b q : ℕ) (τ : Transcript (.halt out b q : CostedBatchProtocol d Out B)) :
    transcriptWork τ = b := by
  simp [transcriptWork]

@[simp]
lemma transcriptPeakQubits_halt (out : Out) (b q : ℕ) (τ : Transcript (.halt out b q : CostedBatchProtocol d Out B)) :
    transcriptPeakQubits τ = q := rfl

@[simp]
lemma transcriptWork_step {k : ℕ} {hk : k ≤ B} {m : ℕ} {hm : 0 < m}
    {Λ : POVM (Fin m) (Fin k → d)} {g o b q : ℕ}
    {next : Fin m → CostedBatchProtocol d Out B} (y : Fin m) (t : (next y).Transcript) :
    transcriptWork (P := .step k hk m hm Λ g o b q next) ⟨y, t⟩ =
      (g + o + b) + transcriptWork t := by
  change (g + transcriptGates t) + (o + transcriptOracleCalls t) + (b + transcriptBitOps t) =
    (g + o + b) + (transcriptGates t + transcriptOracleCalls t + transcriptBitOps t)
  omega

/-- Transcript equivalence for `measure hk M ... next` exposing the native outcome type `α`. -/
def measureTranscriptEquiv {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b q : ℕ) (next : α → CostedBatchProtocol d Out B) :
    (measure hk M g o b q next).Transcript ≃ Σ y : α, (next y).Transcript :=
  let e : (Σ y : α, (next y).Transcript) ≃
      (Σ i : Fin (Fintype.card α), (next ((Fintype.equivFin α).symm i)).Transcript) :=
    Equiv.sigmaCongrLeft' (Fintype.equivFin α)
  e.symm

lemma measure_probExpect_out {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b q : ℕ) (next : α → CostedBatchProtocol d Out B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (f : Out → ℝ) :
    probExpect ((measure hk M g o b q next).transcriptLaw sup) (fun τ => f (transcriptOut τ)) =
      probExpect (M.measure (sup k hk)) (fun y =>
        probExpect ((next y).transcriptLaw sup) (fun t => f (transcriptOut t))) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  unfold probExpect measure
  change ∑ τ : AdaptiveBatchProtocol.Transcript
      (.step k hk (Fintype.card α) Fintype.card_pos (reindexPOVM e.symm M)
        (fun i => (next (e.symm i)).toProtocol)), _ = _
  rw [AdaptiveBatchProtocol.sum_transcript_step]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ((M.measure (sup k hk) (e.symm i) : ℝ) *
      ((next (e.symm i)).transcriptLaw sup t : ℝ)) * f (transcriptOut t) = _
  ring

lemma measure_probEvent_out {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b q : ℕ) (next : α → CostedBatchProtocol d Out B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (E : Out → Prop) [DecidablePred E] :
    probEvent ((measure hk M g o b q next).transcriptLaw sup) (fun τ => E (transcriptOut τ)) =
      probExpect (M.measure (sup k hk)) (fun y =>
        probEvent ((next y).transcriptLaw sup) (fun t => E (transcriptOut t))) := by
  rw [probEvent_eq_expect, measure_probExpect_out (f := fun x => if E x then (1 : ℝ) else 0)]
  congr 1
  funext y
  exact (probEvent_eq_expect _ _).symm

lemma measure_transcriptCopies_le {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b q C : ℕ) (next : α → CostedBatchProtocol d Out B)
    (hnext : ∀ y τ, (next y).transcriptCopies τ ≤ C)
    (τ : (measure hk M g o b q next).Transcript) :
    transcriptCopies τ ≤ k + C := by
  rcases τ with ⟨i, t⟩
  exact Nat.add_le_add_left (hnext _ t) k

lemma measure_transcriptGates_le {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b q C : ℕ) (next : α → CostedBatchProtocol d Out B)
    (hnext : ∀ y τ, (next y).transcriptGates τ ≤ C)
    (τ : (measure hk M g o b q next).Transcript) :
    transcriptGates τ ≤ g + C := by
  rcases τ with ⟨i, t⟩
  exact Nat.add_le_add_left (hnext _ t) g

lemma measure_transcriptOracleCalls_le {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b q C : ℕ) (next : α → CostedBatchProtocol d Out B)
    (hnext : ∀ y τ, (next y).transcriptOracleCalls τ ≤ C)
    (τ : (measure hk M g o b q next).Transcript) :
    transcriptOracleCalls τ ≤ o + C := by
  rcases τ with ⟨i, t⟩
  exact Nat.add_le_add_left (hnext _ t) o

lemma measure_transcriptBitOps_le {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b q C : ℕ) (next : α → CostedBatchProtocol d Out B)
    (hnext : ∀ y τ, (next y).transcriptBitOps τ ≤ C)
    (τ : (measure hk M g o b q next).Transcript) :
    transcriptBitOps τ ≤ b + C := by
  rcases τ with ⟨i, t⟩
  exact Nat.add_le_add_left (hnext _ t) b

lemma measure_transcriptWork_le {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b q C : ℕ) (next : α → CostedBatchProtocol d Out B)
    (hnext : ∀ y τ, (next y).transcriptWork τ ≤ C)
    (τ : (measure hk M g o b q next).Transcript) :
    transcriptWork τ ≤ (g + o + b) + C := by
  rcases τ with ⟨i, t⟩
  have ht := hnext ((Fintype.equivFin α).symm i) t
  unfold transcriptWork at ht ⊢
  change (g + transcriptGates t) + (o + transcriptOracleCalls t) + (b + transcriptBitOps t) ≤
    (g + o + b) + C
  omega

lemma measure_transcriptPeakQubits_le {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b q Q : ℕ) (next : α → CostedBatchProtocol d Out B)
    (hq : q ≤ Q) (hnext : ∀ y τ, (next y).transcriptPeakQubits τ ≤ Q)
    (τ : (measure hk M g o b q next).Transcript) :
    transcriptPeakQubits τ ≤ Q := by
  rcases τ with ⟨i, t⟩
  exact max_le hq (hnext _ t)

lemma singleStep_transcriptCopies {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b postB q : ℕ) (f : α → Out)
    (τ : (singleStep hk M g o b postB q f).Transcript) :
    transcriptCopies τ = k := by
  rcases τ with ⟨_, ⟨⟩⟩
  rfl

lemma singleStep_transcriptGates {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b postB q : ℕ) (f : α → Out)
    (τ : (singleStep hk M g o b postB q f).Transcript) :
    transcriptGates τ = g := by
  rcases τ with ⟨_, ⟨⟩⟩
  rfl

lemma singleStep_transcriptOracleCalls {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b postB q : ℕ) (f : α → Out)
    (τ : (singleStep hk M g o b postB q f).Transcript) :
    transcriptOracleCalls τ = o := by
  rcases τ with ⟨_, ⟨⟩⟩
  rfl

lemma singleStep_transcriptBitOps {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b postB q : ℕ) (f : α → Out)
    (τ : (singleStep hk M g o b postB q f).Transcript) :
    transcriptBitOps τ = b + postB := by
  rcases τ with ⟨_, ⟨⟩⟩
  rfl

lemma singleStep_transcriptWork {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b postB q : ℕ) (f : α → Out)
    (τ : (singleStep hk M g o b postB q f).Transcript) :
    transcriptWork τ = g + o + (b + postB) := by
  rcases τ with ⟨_, ⟨⟩⟩
  rfl

lemma singleStep_transcriptPeakQubits {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b postB q : ℕ) (f : α → Out)
    (τ : (singleStep hk M g o b postB q f).Transcript) :
    transcriptPeakQubits τ = q := by
  rcases τ with ⟨_, ⟨⟩⟩
  exact max_self q

lemma singleStep_probExpect_out {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b postB q : ℕ) (f : α → Out)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (h : Out → ℝ) :
    probExpect ((singleStep hk M g o b postB q f).transcriptLaw sup) (fun τ => h (transcriptOut τ)) =
      probExpect (M.measure (sup k hk)) (fun y => h (f y)) := by
  unfold singleStep
  rw [measure_probExpect_out]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  exact probExpect_halt_eq (f y) sup h

lemma singleStep_probEvent_out {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : POVM α (Fin k → d)) (g o b postB q : ℕ) (f : α → Out)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (E : Out → Prop) [DecidablePred E] :
    probEvent ((singleStep hk M g o b postB q f).transcriptLaw sup) (fun τ => E (transcriptOut τ)) =
      probEvent (M.measure (sup k hk)) (fun y => E (f y)) := by
  rw [probEvent_eq_expect, singleStep_probExpect_out (h := fun x => if E x then (1 : ℝ) else 0),
    ← probEvent_eq_expect]

/-! ### Exact Cost-Preserving Combinators (`addEntryCost`, `costedBind`, `costedMap`, `costedSeq`, `costedRepeat`, `costedDepSeq`, `costedDepPath`) -/

/-- Prepend classical bit-ops and minimum live-qubit floor onto the entry node of a protocol
    without altering `toProtocol`, transcripts, outputs, copies, gates, or oracle calls. -/
def addEntryCost (extraBitOps minQubits : ℕ) :
    CostedBatchProtocol d Out B → CostedBatchProtocol d Out B
  | .halt out b q => .halt out (extraBitOps + b) (max minQubits q)
  | .step k hk m hm Λ g o b q next =>
      .step k hk m hm Λ g o (extraBitOps + b) (max minQubits q) next

@[simp]
lemma toProtocol_addEntryCost (b q : ℕ) :
    ∀ P : CostedBatchProtocol d Out B, (addEntryCost b q P).toProtocol = P.toProtocol
  | .halt _ _ _ => rfl
  | .step _ _ _ _ _ _ _ _ _ _ => rfl

/-- Definitional transcript equivalence for `addEntryCost`. -/
def addEntryCostTranscriptEquiv (b q : ℕ) :
    (P : CostedBatchProtocol d Out B) → (addEntryCost b q P).Transcript ≃ P.Transcript
  | .halt _ _ _ => Equiv.refl _
  | .step _ _ _ _ _ _ _ _ _ _ => Equiv.refl _

lemma addEntryCost_transcriptOut (b q : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (τ : (addEntryCost b q P).Transcript),
      transcriptOut τ = transcriptOut (addEntryCostTranscriptEquiv b q P τ)
  | .halt _ _ _, _ => rfl
  | .step _ _ _ _ _ _ _ _ _ _, _ => rfl

lemma addEntryCost_transcriptCopies (b q : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (τ : (addEntryCost b q P).Transcript),
      transcriptCopies τ = transcriptCopies (addEntryCostTranscriptEquiv b q P τ)
  | .halt _ _ _, _ => rfl
  | .step _ _ _ _ _ _ _ _ _ _, _ => rfl

lemma addEntryCost_transcriptGates (b q : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (τ : (addEntryCost b q P).Transcript),
      transcriptGates τ = transcriptGates (addEntryCostTranscriptEquiv b q P τ)
  | .halt _ _ _, _ => rfl
  | .step _ _ _ _ _ _ _ _ _ _, _ => rfl

lemma addEntryCost_transcriptOracleCalls (b q : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (τ : (addEntryCost b q P).Transcript),
      transcriptOracleCalls τ = transcriptOracleCalls (addEntryCostTranscriptEquiv b q P τ)
  | .halt _ _ _, _ => rfl
  | .step _ _ _ _ _ _ _ _ _ _, _ => rfl

lemma addEntryCost_transcriptBitOps (b q : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (τ : (addEntryCost b q P).Transcript),
      transcriptBitOps τ = b + transcriptBitOps (addEntryCostTranscriptEquiv b q P τ)
  | .halt _ _ _, _ => rfl
  | .step _ _ _ _ _ _ _ _ _ _, ⟨_, t⟩ => Nat.add_assoc b _ (transcriptBitOps t)

lemma addEntryCost_transcriptWork (b q : ℕ) (P : CostedBatchProtocol d Out B)
    (τ : (addEntryCost b q P).Transcript) :
    transcriptWork τ = b + transcriptWork (addEntryCostTranscriptEquiv b q P τ) := by
  unfold transcriptWork
  rw [addEntryCost_transcriptGates, addEntryCost_transcriptOracleCalls,
    addEntryCost_transcriptBitOps]
  omega

lemma addEntryCost_transcriptPeakQubits (b q : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (τ : (addEntryCost b q P).Transcript),
      transcriptPeakQubits τ = max q (transcriptPeakQubits (addEntryCostTranscriptEquiv b q P τ))
  | .halt _ _ _, _ => rfl
  | .step _ _ _ _ _ _ _ _ _ _, ⟨_, t⟩ => Nat.max_assoc q _ (transcriptPeakQubits t)

/-- Sequential composition (`bind`) of `CostedBatchProtocol`s preserving ALL executed costs
    (including `postBitOps` and `liveQubits` at `halt` leaves). -/
def costedBind {α β : Type} :
    CostedBatchProtocol d α B → (α → CostedBatchProtocol d β B) → CostedBatchProtocol d β B
  | .halt a b₁ q₁, f => addEntryCost b₁ q₁ (f a)
  | .step k hk m hm Λ g o b q next, f =>
      .step k hk m hm Λ g o b q (fun y => costedBind (next y) f)

/-- Classical post-processing (`map`) on a `CostedBatchProtocol`, charging `extraBitOps`
    and requiring at least `liveQubits` live qubits at the final halt step. -/
def costedMap {α β : Type} (g : α → β) (extraBitOps liveQubits : ℕ)
    (P : CostedBatchProtocol d α B) : CostedBatchProtocol d β B :=
  costedBind P (fun a => .halt (g a) extraBitOps liveQubits)

@[simp]
lemma toProtocol_costedBind {α β : Type} :
    ∀ (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B),
      (costedBind P f).toProtocol = batchBind P.toProtocol (fun a => (f a).toProtocol)
  | .halt a b₁ q₁, f => toProtocol_addEntryCost b₁ q₁ (f a)
  | .step k hk m hm Λ _ _ _ _ next, f => by
      change AdaptiveBatchProtocol.step k hk m hm Λ (fun y => (costedBind (next y) f).toProtocol) =
        AdaptiveBatchProtocol.step k hk m hm Λ
          (fun y => batchBind (next y).toProtocol (fun a => (f a).toProtocol))
      congr 1
      funext y
      exact toProtocol_costedBind (next y) f

@[simp]
lemma toProtocol_costedMap {α β : Type} (g : α → β) (extraBitOps liveQubits : ℕ)
    (P : CostedBatchProtocol d α B) :
    (costedMap g extraBitOps liveQubits P).toProtocol = batchMap g P.toProtocol :=
  toProtocol_costedBind P (fun a => .halt (g a) extraBitOps liveQubits)

/-- Exact transcript equivalence for `costedBind`. -/
def costedBindTranscriptEquiv {α β : Type} :
    (P : CostedBatchProtocol d α B) → (f : α → CostedBatchProtocol d β B) →
      (costedBind P f).Transcript ≃
        Σ τ₁ : P.Transcript, (f (transcriptOut τ₁)).Transcript
  | .halt a b₁ q₁, f =>
      (addEntryCostTranscriptEquiv b₁ q₁ (f a)).trans
        { toFun := fun τ₂ => ⟨PUnit.unit, τ₂⟩
          invFun := fun p => p.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨⟩, _⟩ => rfl }
  | .step _ _ _ _ _ _ _ _ _ next, f =>
      { toFun := fun ⟨y, t⟩ =>
          let p := costedBindTranscriptEquiv (next y) f t
          ⟨⟨y, p.1⟩, p.2⟩
        invFun := fun ⟨⟨y, t₁⟩, t₂⟩ =>
          ⟨y, (costedBindTranscriptEquiv (next y) f).symm ⟨t₁, t₂⟩⟩
        left_inv := fun ⟨y, t⟩ => by
          dsimp only
          congr 1
          exact (costedBindTranscriptEquiv (next y) f).symm_apply_apply t
        right_inv := fun ⟨⟨y, t₁⟩, t₂⟩ => by
          dsimp only
          have h := (costedBindTranscriptEquiv (next y) f).apply_symm_apply ⟨t₁, t₂⟩
          cases h1 : (costedBindTranscriptEquiv (next y) f)
              ((costedBindTranscriptEquiv (next y) f).symm ⟨t₁, t₂⟩) with
          | mk a b =>
            rw [h1] at h
            cases h
            rfl }

lemma costedBind_transcriptOut {α β : Type} :
    ∀ (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
      (τ : (costedBind P f).Transcript),
      transcriptOut τ = transcriptOut (costedBindTranscriptEquiv P f τ).2
  | .halt a b₁ q₁, f, τ => addEntryCost_transcriptOut b₁ q₁ (f a) τ
  | .step _ _ _ _ _ _ _ _ _ next, f, ⟨y, t⟩ => costedBind_transcriptOut (next y) f t

lemma costedBind_transcriptCopies {α β : Type} :
    ∀ (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
      (τ : (costedBind P f).Transcript),
      transcriptCopies τ =
        transcriptCopies (costedBindTranscriptEquiv P f τ).1 +
        transcriptCopies (costedBindTranscriptEquiv P f τ).2
  | .halt a b₁ q₁, f, τ => by
      change transcriptCopies τ = 0 + transcriptCopies (addEntryCostTranscriptEquiv b₁ q₁ (f a) τ)
      rw [Nat.zero_add]
      exact addEntryCost_transcriptCopies b₁ q₁ (f a) τ
  | .step k _ _ _ _ _ _ _ _ next, f, ⟨y, t⟩ => by
      change k + transcriptCopies t =
        (k + transcriptCopies (costedBindTranscriptEquiv (next y) f t).1) +
        transcriptCopies (costedBindTranscriptEquiv (next y) f t).2
      rw [costedBind_transcriptCopies (next y) f t, Nat.add_assoc]

lemma costedBind_transcriptGates {α β : Type} :
    ∀ (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
      (τ : (costedBind P f).Transcript),
      transcriptGates τ =
        transcriptGates (costedBindTranscriptEquiv P f τ).1 +
        transcriptGates (costedBindTranscriptEquiv P f τ).2
  | .halt a b₁ q₁, f, τ => by
      change transcriptGates τ = 0 + transcriptGates (addEntryCostTranscriptEquiv b₁ q₁ (f a) τ)
      rw [Nat.zero_add]
      exact addEntryCost_transcriptGates b₁ q₁ (f a) τ
  | .step _ _ _ _ _ g _ _ _ next, f, ⟨y, t⟩ => by
      change g + transcriptGates t =
        (g + transcriptGates (costedBindTranscriptEquiv (next y) f t).1) +
        transcriptGates (costedBindTranscriptEquiv (next y) f t).2
      rw [costedBind_transcriptGates (next y) f t, Nat.add_assoc]

lemma costedBind_transcriptOracleCalls {α β : Type} :
    ∀ (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
      (τ : (costedBind P f).Transcript),
      transcriptOracleCalls τ =
        transcriptOracleCalls (costedBindTranscriptEquiv P f τ).1 +
        transcriptOracleCalls (costedBindTranscriptEquiv P f τ).2
  | .halt a b₁ q₁, f, τ => by
      change transcriptOracleCalls τ =
        0 + transcriptOracleCalls (addEntryCostTranscriptEquiv b₁ q₁ (f a) τ)
      rw [Nat.zero_add]
      exact addEntryCost_transcriptOracleCalls b₁ q₁ (f a) τ
  | .step _ _ _ _ _ _ o _ _ next, f, ⟨y, t⟩ => by
      change o + transcriptOracleCalls t =
        (o + transcriptOracleCalls (costedBindTranscriptEquiv (next y) f t).1) +
        transcriptOracleCalls (costedBindTranscriptEquiv (next y) f t).2
      rw [costedBind_transcriptOracleCalls (next y) f t, Nat.add_assoc]

lemma costedBind_transcriptBitOps {α β : Type} :
    ∀ (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
      (τ : (costedBind P f).Transcript),
      transcriptBitOps τ =
        transcriptBitOps (costedBindTranscriptEquiv P f τ).1 +
        transcriptBitOps (costedBindTranscriptEquiv P f τ).2
  | .halt a b₁ q₁, f, τ => addEntryCost_transcriptBitOps b₁ q₁ (f a) τ
  | .step _ _ _ _ _ _ _ b _ next, f, ⟨y, t⟩ => by
      change b + transcriptBitOps t =
        (b + transcriptBitOps (costedBindTranscriptEquiv (next y) f t).1) +
        transcriptBitOps (costedBindTranscriptEquiv (next y) f t).2
      rw [costedBind_transcriptBitOps (next y) f t, Nat.add_assoc]

lemma costedBind_transcriptWork {α β : Type}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (τ : (costedBind P f).Transcript) :
    transcriptWork τ =
      transcriptWork (costedBindTranscriptEquiv P f τ).1 +
      transcriptWork (costedBindTranscriptEquiv P f τ).2 := by
  unfold transcriptWork
  rw [costedBind_transcriptGates, costedBind_transcriptOracleCalls, costedBind_transcriptBitOps]
  omega

lemma costedBind_transcriptPeakQubits {α β : Type} :
    ∀ (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
      (τ : (costedBind P f).Transcript),
      transcriptPeakQubits τ =
        max (transcriptPeakQubits (costedBindTranscriptEquiv P f τ).1)
            (transcriptPeakQubits (costedBindTranscriptEquiv P f τ).2)
  | .halt a b₁ q₁, f, τ => addEntryCost_transcriptPeakQubits b₁ q₁ (f a) τ
  | .step _ _ _ _ _ _ _ _ q next, f, ⟨y, t⟩ => by
      change max q (transcriptPeakQubits t) =
        max (max q (transcriptPeakQubits (costedBindTranscriptEquiv (next y) f t).1))
            (transcriptPeakQubits (costedBindTranscriptEquiv (next y) f t).2)
      rw [costedBind_transcriptPeakQubits (next y) f t, Nat.max_assoc]

lemma costedBind_transcriptCopies_le {α β : Type} {C₁ C₂ : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (h₁ : ∀ τ, P.transcriptCopies τ ≤ C₁) (h₂ : ∀ a τ, (f a).transcriptCopies τ ≤ C₂)
    (τ : (costedBind P f).Transcript) :
    transcriptCopies τ ≤ C₁ + C₂ := by
  rw [costedBind_transcriptCopies]
  exact Nat.add_le_add (h₁ _) (h₂ _ _)

lemma costedBind_transcriptGates_le {α β : Type} {C₁ C₂ : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (h₁ : ∀ τ, P.transcriptGates τ ≤ C₁) (h₂ : ∀ a τ, (f a).transcriptGates τ ≤ C₂)
    (τ : (costedBind P f).Transcript) :
    transcriptGates τ ≤ C₁ + C₂ := by
  rw [costedBind_transcriptGates]
  exact Nat.add_le_add (h₁ _) (h₂ _ _)

lemma costedBind_transcriptOracleCalls_le {α β : Type} {C₁ C₂ : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (h₁ : ∀ τ, P.transcriptOracleCalls τ ≤ C₁) (h₂ : ∀ a τ, (f a).transcriptOracleCalls τ ≤ C₂)
    (τ : (costedBind P f).Transcript) :
    transcriptOracleCalls τ ≤ C₁ + C₂ := by
  rw [costedBind_transcriptOracleCalls]
  exact Nat.add_le_add (h₁ _) (h₂ _ _)

lemma costedBind_transcriptBitOps_le {α β : Type} {C₁ C₂ : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (h₁ : ∀ τ, P.transcriptBitOps τ ≤ C₁) (h₂ : ∀ a τ, (f a).transcriptBitOps τ ≤ C₂)
    (τ : (costedBind P f).Transcript) :
    transcriptBitOps τ ≤ C₁ + C₂ := by
  rw [costedBind_transcriptBitOps]
  exact Nat.add_le_add (h₁ _) (h₂ _ _)

lemma costedBind_transcriptWork_le {α β : Type} {C₁ C₂ : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (h₁ : ∀ τ, P.transcriptWork τ ≤ C₁) (h₂ : ∀ a τ, (f a).transcriptWork τ ≤ C₂)
    (τ : (costedBind P f).Transcript) :
    transcriptWork τ ≤ C₁ + C₂ := by
  rw [costedBind_transcriptWork]
  exact Nat.add_le_add (h₁ _) (h₂ _ _)

lemma costedBind_transcriptPeakQubits_le {α β : Type} {Q₁ Q₂ : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (h₁ : ∀ τ, P.transcriptPeakQubits τ ≤ Q₁) (h₂ : ∀ a τ, (f a).transcriptPeakQubits τ ≤ Q₂)
    (τ : (costedBind P f).Transcript) :
    transcriptPeakQubits τ ≤ max Q₁ Q₂ := by
  rw [costedBind_transcriptPeakQubits]
  exact max_le_max (h₁ _) (h₂ _ _)

lemma costedBind_probExpect_out {α β : Type}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (g : β → ℝ) :
    probExpect ((costedBind P f).transcriptLaw sup) (fun τ => g (transcriptOut τ)) =
      probExpect (P.transcriptLaw sup) (fun τ₁ =>
        probExpect ((f (transcriptOut τ₁)).transcriptLaw sup) (fun τ₂ => g (transcriptOut τ₂))) := by
  have heq : (costedBind P f).toProtocol = batchBind P.toProtocol (fun a => (f a).toProtocol) :=
    toProtocol_costedBind P f
  change probExpect (AdaptiveBatchProtocol.transcriptLaw (costedBind P f).toProtocol sup)
      (fun τ => g (AdaptiveBatchProtocol.transcriptOut τ)) = _
  rw [heq]
  exact batchBind_probExpect_out P.toProtocol (fun a => (f a).toProtocol) sup g

lemma costedBind_probEvent_out {α β : Type}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (E : β → Prop) [DecidablePred E] :
    probEvent ((costedBind P f).transcriptLaw sup) (fun τ => E (transcriptOut τ)) =
      probExpect (P.transcriptLaw sup) (fun τ₁ =>
        probEvent ((f (transcriptOut τ₁)).transcriptLaw sup) (fun τ₂ => E (transcriptOut τ₂))) := by
  rw [probEvent_eq_expect, costedBind_probExpect_out (g := fun b => if E b then (1 : ℝ) else 0)]
  congr 1
  funext τ₁
  exact (probEvent_eq_expect _ _).symm

lemma costedMap_transcriptCopies_le {α β : Type} {C : ℕ}
    (g : α → β) (extraBitOps liveQubits : ℕ) (P : CostedBatchProtocol d α B)
    (h : ∀ τ, P.transcriptCopies τ ≤ C)
    (τ : (costedMap g extraBitOps liveQubits P).Transcript) :
    transcriptCopies τ ≤ C := by
  have hle := costedBind_transcriptCopies_le (C₂ := 0) P
    (fun a => .halt (g a) extraBitOps liveQubits) h (fun _ _ => le_rfl) τ
  exact hle.trans (Nat.add_zero C).le

lemma costedMap_transcriptGates_le {α β : Type} {C : ℕ}
    (g : α → β) (extraBitOps liveQubits : ℕ) (P : CostedBatchProtocol d α B)
    (h : ∀ τ, P.transcriptGates τ ≤ C)
    (τ : (costedMap g extraBitOps liveQubits P).Transcript) :
    transcriptGates τ ≤ C := by
  have hle := costedBind_transcriptGates_le (C₂ := 0) P
    (fun a => .halt (g a) extraBitOps liveQubits) h (fun _ _ => le_rfl) τ
  exact hle.trans (Nat.add_zero C).le

lemma costedMap_transcriptOracleCalls_le {α β : Type} {C : ℕ}
    (g : α → β) (extraBitOps liveQubits : ℕ) (P : CostedBatchProtocol d α B)
    (h : ∀ τ, P.transcriptOracleCalls τ ≤ C)
    (τ : (costedMap g extraBitOps liveQubits P).Transcript) :
    transcriptOracleCalls τ ≤ C := by
  have hle := costedBind_transcriptOracleCalls_le (C₂ := 0) P
    (fun a => .halt (g a) extraBitOps liveQubits) h (fun _ _ => le_rfl) τ
  exact hle.trans (Nat.add_zero C).le

lemma costedMap_transcriptBitOps_le {α β : Type} {C : ℕ}
    (g : α → β) (extraBitOps liveQubits : ℕ) (P : CostedBatchProtocol d α B)
    (h : ∀ τ, P.transcriptBitOps τ ≤ C)
    (τ : (costedMap g extraBitOps liveQubits P).Transcript) :
    transcriptBitOps τ ≤ C + extraBitOps :=
  costedBind_transcriptBitOps_le P (fun a => .halt (g a) extraBitOps liveQubits)
    h (fun _ _ => le_rfl) τ

lemma costedMap_transcriptWork_le {α β : Type} {C : ℕ}
    (g : α → β) (extraBitOps liveQubits : ℕ) (P : CostedBatchProtocol d α B)
    (h : ∀ τ, P.transcriptWork τ ≤ C)
    (τ : (costedMap g extraBitOps liveQubits P).Transcript) :
    transcriptWork τ ≤ C + extraBitOps :=
  costedBind_transcriptWork_le P (fun a => .halt (g a) extraBitOps liveQubits)
    h (fun _ _ => by simp) τ

lemma costedMap_transcriptPeakQubits_le {α β : Type} {Q : ℕ}
    (g : α → β) (extraBitOps liveQubits : ℕ) (P : CostedBatchProtocol d α B)
    (h : ∀ τ, P.transcriptPeakQubits τ ≤ Q)
    (τ : (costedMap g extraBitOps liveQubits P).Transcript) :
    transcriptPeakQubits τ ≤ max Q liveQubits :=
  costedBind_transcriptPeakQubits_le P (fun a => .halt (g a) extraBitOps liveQubits)
    h (fun _ _ => le_rfl) τ

lemma costedMap_probExpect_out {α β : Type} (g : α → β) (extraBitOps liveQubits : ℕ)
    (P : CostedBatchProtocol d α B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (h : β → ℝ) :
    probExpect ((costedMap g extraBitOps liveQubits P).transcriptLaw sup)
      (fun τ => h (transcriptOut τ)) =
      probExpect (P.transcriptLaw sup) (fun τ => h (g (transcriptOut τ))) := by
  unfold costedMap
  rw [costedBind_probExpect_out]
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  congr 1
  exact probExpect_halt_eq (g (transcriptOut τ₁)) sup h

lemma costedMap_probEvent_out {α β : Type} (g : α → β) (extraBitOps liveQubits : ℕ)
    (P : CostedBatchProtocol d α B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (E : β → Prop) [DecidablePred E] :
    probEvent ((costedMap g extraBitOps liveQubits P).transcriptLaw sup)
      (fun τ => E (transcriptOut τ)) =
      probEvent (P.transcriptLaw sup) (fun τ => E (g (transcriptOut τ))) := by
  rw [probEvent_eq_expect, costedMap_probExpect_out (h := fun b => if E b then (1 : ℝ) else 0),
    ← probEvent_eq_expect]

/-- Sequential execution of `N` independent `CostedBatchProtocol`s, collecting all `N` outputs. -/
def costedSeq {α : Type} :
    (N : ℕ) → (Fin N → CostedBatchProtocol d α B) → CostedBatchProtocol d (Fin N → α) B
  | 0, _ => .halt Fin.elim0 0 0
  | N + 1, Ps =>
      costedBind (costedSeq N (fun i => Ps i.castSucc)) fun pref =>
        costedMap (fun last => Fin.snoc pref last) 0 0 (Ps (Fin.last N))

/-- Repeat one `CostedBatchProtocol` `N` times independently. -/
def costedRepeat {α : Type} (N : ℕ) (P : CostedBatchProtocol d α B) :
    CostedBatchProtocol d (Fin N → α) B :=
  costedSeq N (fun _ => P)

/-- Sequential execution of `G` independent `CostedBatchProtocol`s with dependent output types. -/
def costedDepSeq :
    (G : ℕ) → {α : Fin G → Type} → (∀ g : Fin G, CostedBatchProtocol d (α g) B) →
      CostedBatchProtocol d (∀ g : Fin G, α g) B
  | 0, _, _ => .halt (fun g => Fin.elim0 g) 0 0
  | G + 1, α, Ps =>
      costedBind (costedDepSeq G (fun g => Ps g.castSucc)) fun pref =>
        costedMap (fun last => Fin.snoc (α := α) pref last) 0 0 (Ps (Fin.last G))

/-- Adaptive `n`-step dependent-type sequential `CostedBatchProtocol`. -/
def costedDepPath (α : ℕ → Type)
    (K : ∀ k : ℕ, BatchDepPrefix α k → CostedBatchProtocol d (α k) B) :
    (n : ℕ) → CostedBatchProtocol d (BatchDepPrefix α n) B
  | 0 => .halt (fun j => Fin.elim0 j) 0 0
  | n + 1 =>
      costedBind (costedDepPath α K n) fun pref =>
        costedMap (fun last (j : Fin (n + 1)) => Fin.lastCases last (fun i => pref i) j) 0 0
          (K n pref)

@[simp]
lemma toProtocol_costedSeq {α : Type} :
    ∀ (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B),
      (costedSeq N Ps).toProtocol = batchSeq N (fun i => (Ps i).toProtocol)
  | 0, _ => rfl
  | N + 1, Ps => by
      dsimp only [costedSeq, batchSeq]
      rw [toProtocol_costedBind, toProtocol_costedSeq N (fun i => Ps i.castSucc)]
      congr 1
      funext pref
      exact toProtocol_costedMap _ 0 0 (Ps (Fin.last N))

@[simp]
lemma toProtocol_costedRepeat {α : Type} (N : ℕ) (P : CostedBatchProtocol d α B) :
    (costedRepeat N P).toProtocol = batchRepeat N P.toProtocol :=
  toProtocol_costedSeq N (fun _ => P)

@[simp]
lemma toProtocol_costedDepSeq :
    ∀ (G : ℕ) {α : Fin G → Type} (Ps : ∀ g : Fin G, CostedBatchProtocol d (α g) B),
      (costedDepSeq G Ps).toProtocol = batchDepSeq G (fun g => (Ps g).toProtocol)
  | 0, _, _ => rfl
  | G + 1, α, Ps => by
      dsimp only [costedDepSeq, batchDepSeq]
      rw [toProtocol_costedBind, toProtocol_costedDepSeq G (fun g => Ps g.castSucc)]
      congr 1
      funext pref
      exact toProtocol_costedMap _ 0 0 (Ps (Fin.last G))

@[simp]
lemma toProtocol_costedDepPath (α : ℕ → Type)
    (K : ∀ k : ℕ, BatchDepPrefix α k → CostedBatchProtocol d (α k) B) :
    ∀ n : ℕ,
      (costedDepPath α K n).toProtocol =
        batchDepPath α (fun k pref => (K k pref).toProtocol) n
  | 0 => rfl
  | n + 1 => by
      dsimp only [costedDepPath, batchDepPath]
      rw [toProtocol_costedBind, toProtocol_costedDepPath α K n]
      congr 1
      funext pref
      exact toProtocol_costedMap _ 0 0 (K n pref)

lemma costedSeq_transcriptCopies_le {α : Type} :
    ∀ (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B) (Cs : Fin N → ℕ),
      (∀ i τ, (Ps i).transcriptCopies τ ≤ Cs i) →
      ∀ τ, (costedSeq N Ps).transcriptCopies τ ≤ ∑ i : Fin N, Cs i
  | 0, _, _, _, ⟨⟩ => le_rfl
  | N + 1, Ps, Cs, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptCopies_le _ _
        (costedSeq_transcriptCopies_le N (fun i => Ps i.castSucc) (fun i => Cs i.castSucc)
          (fun i => hC i.castSucc))
        (fun _ τ' => costedMap_transcriptCopies_le _ 0 0 _ (hC (Fin.last N)) τ') τ

lemma costedSeq_transcriptGates_le {α : Type} :
    ∀ (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B) (Cs : Fin N → ℕ),
      (∀ i τ, (Ps i).transcriptGates τ ≤ Cs i) →
      ∀ τ, (costedSeq N Ps).transcriptGates τ ≤ ∑ i : Fin N, Cs i
  | 0, _, _, _, ⟨⟩ => le_rfl
  | N + 1, Ps, Cs, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptGates_le _ _
        (costedSeq_transcriptGates_le N (fun i => Ps i.castSucc) (fun i => Cs i.castSucc)
          (fun i => hC i.castSucc))
        (fun _ τ' => costedMap_transcriptGates_le _ 0 0 _ (hC (Fin.last N)) τ') τ

lemma costedSeq_transcriptOracleCalls_le {α : Type} :
    ∀ (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B) (Cs : Fin N → ℕ),
      (∀ i τ, (Ps i).transcriptOracleCalls τ ≤ Cs i) →
      ∀ τ, (costedSeq N Ps).transcriptOracleCalls τ ≤ ∑ i : Fin N, Cs i
  | 0, _, _, _, ⟨⟩ => le_rfl
  | N + 1, Ps, Cs, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptOracleCalls_le _ _
        (costedSeq_transcriptOracleCalls_le N (fun i => Ps i.castSucc) (fun i => Cs i.castSucc)
          (fun i => hC i.castSucc))
        (fun _ τ' => costedMap_transcriptOracleCalls_le _ 0 0 _ (hC (Fin.last N)) τ') τ

lemma costedSeq_transcriptBitOps_le {α : Type} :
    ∀ (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B) (Cs : Fin N → ℕ),
      (∀ i τ, (Ps i).transcriptBitOps τ ≤ Cs i) →
      ∀ τ, (costedSeq N Ps).transcriptBitOps τ ≤ ∑ i : Fin N, Cs i
  | 0, _, _, _, ⟨⟩ => le_rfl
  | N + 1, Ps, Cs, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptBitOps_le _ _
        (costedSeq_transcriptBitOps_le N (fun i => Ps i.castSucc) (fun i => Cs i.castSucc)
          (fun i => hC i.castSucc))
        (fun _ τ' => (costedMap_transcriptBitOps_le _ 0 0 _ (hC (Fin.last N)) τ').trans (by omega)) τ

lemma costedSeq_transcriptWork_le {α : Type} :
    ∀ (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B) (Cs : Fin N → ℕ),
      (∀ i τ, (Ps i).transcriptWork τ ≤ Cs i) →
      ∀ τ, (costedSeq N Ps).transcriptWork τ ≤ ∑ i : Fin N, Cs i
  | 0, _, _, _, ⟨⟩ => le_rfl
  | N + 1, Ps, Cs, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptWork_le _ _
        (costedSeq_transcriptWork_le N (fun i => Ps i.castSucc) (fun i => Cs i.castSucc)
          (fun i => hC i.castSucc))
        (fun _ τ' => (costedMap_transcriptWork_le _ 0 0 _ (hC (Fin.last N)) τ').trans (by omega)) τ

lemma costedSeq_transcriptPeakQubits_le {α : Type} :
    ∀ (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B) (Q : ℕ),
      (∀ i τ, (Ps i).transcriptPeakQubits τ ≤ Q) →
      ∀ τ, (costedSeq N Ps).transcriptPeakQubits τ ≤ Q
  | 0, _, _, _, ⟨⟩ => Nat.zero_le _
  | N + 1, Ps, Q, hQ, τ => by
      have h := costedBind_transcriptPeakQubits_le _ _
        (costedSeq_transcriptPeakQubits_le N (fun i => Ps i.castSucc) Q (fun i => hQ i.castSucc))
        (fun _ τ' => (costedMap_transcriptPeakQubits_le _ 0 0 _ (hQ (Fin.last N)) τ').trans
          (max_le le_rfl (Nat.zero_le _))) τ
      exact h.trans (max_le le_rfl le_rfl)

lemma costedRepeat_transcriptCopies_le {α : Type} {C : ℕ}
    (N : ℕ) (P : CostedBatchProtocol d α B) (h : ∀ τ, P.transcriptCopies τ ≤ C)
    (τ : (costedRepeat N P).Transcript) :
    transcriptCopies τ ≤ N * C := by
  simpa [costedRepeat] using costedSeq_transcriptCopies_le N (fun _ => P) (fun _ => C) (fun _ => h) τ

lemma costedRepeat_transcriptGates_le {α : Type} {C : ℕ}
    (N : ℕ) (P : CostedBatchProtocol d α B) (h : ∀ τ, P.transcriptGates τ ≤ C)
    (τ : (costedRepeat N P).Transcript) :
    transcriptGates τ ≤ N * C := by
  simpa [costedRepeat] using costedSeq_transcriptGates_le N (fun _ => P) (fun _ => C) (fun _ => h) τ

lemma costedRepeat_transcriptOracleCalls_le {α : Type} {C : ℕ}
    (N : ℕ) (P : CostedBatchProtocol d α B) (h : ∀ τ, P.transcriptOracleCalls τ ≤ C)
    (τ : (costedRepeat N P).Transcript) :
    transcriptOracleCalls τ ≤ N * C := by
  simpa [costedRepeat] using
    costedSeq_transcriptOracleCalls_le N (fun _ => P) (fun _ => C) (fun _ => h) τ

lemma costedRepeat_transcriptBitOps_le {α : Type} {C : ℕ}
    (N : ℕ) (P : CostedBatchProtocol d α B) (h : ∀ τ, P.transcriptBitOps τ ≤ C)
    (τ : (costedRepeat N P).Transcript) :
    transcriptBitOps τ ≤ N * C := by
  simpa [costedRepeat] using costedSeq_transcriptBitOps_le N (fun _ => P) (fun _ => C) (fun _ => h) τ

lemma costedRepeat_transcriptWork_le {α : Type} {C : ℕ}
    (N : ℕ) (P : CostedBatchProtocol d α B) (h : ∀ τ, P.transcriptWork τ ≤ C)
    (τ : (costedRepeat N P).Transcript) :
    transcriptWork τ ≤ N * C := by
  simpa [costedRepeat] using costedSeq_transcriptWork_le N (fun _ => P) (fun _ => C) (fun _ => h) τ

lemma costedRepeat_transcriptPeakQubits_le {α : Type} {Q : ℕ}
    (N : ℕ) (P : CostedBatchProtocol d α B) (h : ∀ τ, P.transcriptPeakQubits τ ≤ Q)
    (τ : (costedRepeat N P).Transcript) :
    transcriptPeakQubits τ ≤ Q :=
  costedSeq_transcriptPeakQubits_le N (fun _ => P) Q (fun _ => h) τ

lemma costedDepSeq_transcriptCopies_le :
    ∀ (G : ℕ) {α : Fin G → Type} (Ps : ∀ g, CostedBatchProtocol d (α g) B) (Cs : Fin G → ℕ),
      (∀ g τ, (Ps g).transcriptCopies τ ≤ Cs g) →
      ∀ τ, (costedDepSeq G Ps).transcriptCopies τ ≤ ∑ g : Fin G, Cs g
  | 0, _, _, _, _, ⟨⟩ => le_rfl
  | G + 1, _, Ps, Cs, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptCopies_le _ _
        (costedDepSeq_transcriptCopies_le G (fun g => Ps g.castSucc) (fun g => Cs g.castSucc)
          (fun g => hC g.castSucc))
        (fun _ τ' => costedMap_transcriptCopies_le _ 0 0 _ (hC (Fin.last G)) τ') τ

lemma costedDepSeq_transcriptGates_le :
    ∀ (G : ℕ) {α : Fin G → Type} (Ps : ∀ g, CostedBatchProtocol d (α g) B) (Cs : Fin G → ℕ),
      (∀ g τ, (Ps g).transcriptGates τ ≤ Cs g) →
      ∀ τ, (costedDepSeq G Ps).transcriptGates τ ≤ ∑ g : Fin G, Cs g
  | 0, _, _, _, _, ⟨⟩ => le_rfl
  | G + 1, _, Ps, Cs, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptGates_le _ _
        (costedDepSeq_transcriptGates_le G (fun g => Ps g.castSucc) (fun g => Cs g.castSucc)
          (fun g => hC g.castSucc))
        (fun _ τ' => costedMap_transcriptGates_le _ 0 0 _ (hC (Fin.last G)) τ') τ

lemma costedDepSeq_transcriptOracleCalls_le :
    ∀ (G : ℕ) {α : Fin G → Type} (Ps : ∀ g, CostedBatchProtocol d (α g) B) (Cs : Fin G → ℕ),
      (∀ g τ, (Ps g).transcriptOracleCalls τ ≤ Cs g) →
      ∀ τ, (costedDepSeq G Ps).transcriptOracleCalls τ ≤ ∑ g : Fin G, Cs g
  | 0, _, _, _, _, ⟨⟩ => le_rfl
  | G + 1, _, Ps, Cs, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptOracleCalls_le _ _
        (costedDepSeq_transcriptOracleCalls_le G (fun g => Ps g.castSucc) (fun g => Cs g.castSucc)
          (fun g => hC g.castSucc))
        (fun _ τ' => costedMap_transcriptOracleCalls_le _ 0 0 _ (hC (Fin.last G)) τ') τ

lemma costedDepSeq_transcriptBitOps_le :
    ∀ (G : ℕ) {α : Fin G → Type} (Ps : ∀ g, CostedBatchProtocol d (α g) B) (Cs : Fin G → ℕ),
      (∀ g τ, (Ps g).transcriptBitOps τ ≤ Cs g) →
      ∀ τ, (costedDepSeq G Ps).transcriptBitOps τ ≤ ∑ g : Fin G, Cs g
  | 0, _, _, _, _, ⟨⟩ => le_rfl
  | G + 1, _, Ps, Cs, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptBitOps_le _ _
        (costedDepSeq_transcriptBitOps_le G (fun g => Ps g.castSucc) (fun g => Cs g.castSucc)
          (fun g => hC g.castSucc))
        (fun _ τ' => (costedMap_transcriptBitOps_le _ 0 0 _ (hC (Fin.last G)) τ').trans (by omega)) τ

lemma costedDepSeq_transcriptWork_le :
    ∀ (G : ℕ) {α : Fin G → Type} (Ps : ∀ g, CostedBatchProtocol d (α g) B) (Cs : Fin G → ℕ),
      (∀ g τ, (Ps g).transcriptWork τ ≤ Cs g) →
      ∀ τ, (costedDepSeq G Ps).transcriptWork τ ≤ ∑ g : Fin G, Cs g
  | 0, _, _, _, _, ⟨⟩ => le_rfl
  | G + 1, _, Ps, Cs, hC, τ => by
      rw [Fin.sum_univ_castSucc]
      exact costedBind_transcriptWork_le _ _
        (costedDepSeq_transcriptWork_le G (fun g => Ps g.castSucc) (fun g => Cs g.castSucc)
          (fun g => hC g.castSucc))
        (fun _ τ' => (costedMap_transcriptWork_le _ 0 0 _ (hC (Fin.last G)) τ').trans (by omega)) τ

lemma costedDepSeq_transcriptPeakQubits_le :
    ∀ (G : ℕ) {α : Fin G → Type} (Ps : ∀ g, CostedBatchProtocol d (α g) B) (Q : ℕ),
      (∀ g τ, (Ps g).transcriptPeakQubits τ ≤ Q) →
      ∀ τ, (costedDepSeq G Ps).transcriptPeakQubits τ ≤ Q
  | 0, _, _, _, _, ⟨⟩ => Nat.zero_le _
  | G + 1, _, Ps, Q, hQ, τ => by
      have h := costedBind_transcriptPeakQubits_le _ _
        (costedDepSeq_transcriptPeakQubits_le G (fun g => Ps g.castSucc) Q (fun g => hQ g.castSucc))
        (fun _ τ' => (costedMap_transcriptPeakQubits_le _ 0 0 _ (hQ (Fin.last G)) τ').trans
          (max_le le_rfl (Nat.zero_le _))) τ
      exact h.trans (max_le le_rfl le_rfl)

lemma costedDepPath_transcriptCopies_le (α : ℕ → Type)
    (K : ∀ k : ℕ, BatchDepPrefix α k → CostedBatchProtocol d (α k) B) (Cs : ℕ → ℕ)
    (hC : ∀ k pref τ, (K k pref).transcriptCopies τ ≤ Cs k) :
    ∀ n τ, (costedDepPath α K n).transcriptCopies τ ≤ ∑ k ∈ Finset.range n, Cs k
  | 0, ⟨⟩ => le_rfl
  | n + 1, τ => by
      rw [Finset.sum_range_succ]
      exact costedBind_transcriptCopies_le _ _
        (costedDepPath_transcriptCopies_le α K Cs hC n)
        (fun pref τ' => costedMap_transcriptCopies_le _ 0 0 _ (hC n pref) τ') τ

lemma costedDepPath_transcriptGates_le (α : ℕ → Type)
    (K : ∀ k : ℕ, BatchDepPrefix α k → CostedBatchProtocol d (α k) B) (Cs : ℕ → ℕ)
    (hC : ∀ k pref τ, (K k pref).transcriptGates τ ≤ Cs k) :
    ∀ n τ, (costedDepPath α K n).transcriptGates τ ≤ ∑ k ∈ Finset.range n, Cs k
  | 0, ⟨⟩ => le_rfl
  | n + 1, τ => by
      rw [Finset.sum_range_succ]
      exact costedBind_transcriptGates_le _ _
        (costedDepPath_transcriptGates_le α K Cs hC n)
        (fun pref τ' => costedMap_transcriptGates_le _ 0 0 _ (hC n pref) τ') τ

lemma costedDepPath_transcriptOracleCalls_le (α : ℕ → Type)
    (K : ∀ k : ℕ, BatchDepPrefix α k → CostedBatchProtocol d (α k) B) (Cs : ℕ → ℕ)
    (hC : ∀ k pref τ, (K k pref).transcriptOracleCalls τ ≤ Cs k) :
    ∀ n τ, (costedDepPath α K n).transcriptOracleCalls τ ≤ ∑ k ∈ Finset.range n, Cs k
  | 0, ⟨⟩ => le_rfl
  | n + 1, τ => by
      rw [Finset.sum_range_succ]
      exact costedBind_transcriptOracleCalls_le _ _
        (costedDepPath_transcriptOracleCalls_le α K Cs hC n)
        (fun pref τ' => costedMap_transcriptOracleCalls_le _ 0 0 _ (hC n pref) τ') τ

lemma costedDepPath_transcriptBitOps_le (α : ℕ → Type)
    (K : ∀ k : ℕ, BatchDepPrefix α k → CostedBatchProtocol d (α k) B) (Cs : ℕ → ℕ)
    (hC : ∀ k pref τ, (K k pref).transcriptBitOps τ ≤ Cs k) :
    ∀ n τ, (costedDepPath α K n).transcriptBitOps τ ≤ ∑ k ∈ Finset.range n, Cs k
  | 0, ⟨⟩ => le_rfl
  | n + 1, τ => by
      rw [Finset.sum_range_succ]
      exact costedBind_transcriptBitOps_le _ _
        (costedDepPath_transcriptBitOps_le α K Cs hC n)
        (fun pref τ' => (costedMap_transcriptBitOps_le _ 0 0 _ (hC n pref) τ').trans (by omega)) τ

lemma costedDepPath_transcriptWork_le (α : ℕ → Type)
    (K : ∀ k : ℕ, BatchDepPrefix α k → CostedBatchProtocol d (α k) B) (Cs : ℕ → ℕ)
    (hC : ∀ k pref τ, (K k pref).transcriptWork τ ≤ Cs k) :
    ∀ n τ, (costedDepPath α K n).transcriptWork τ ≤ ∑ k ∈ Finset.range n, Cs k
  | 0, ⟨⟩ => le_rfl
  | n + 1, τ => by
      rw [Finset.sum_range_succ]
      exact costedBind_transcriptWork_le _ _
        (costedDepPath_transcriptWork_le α K Cs hC n)
        (fun pref τ' => (costedMap_transcriptWork_le _ 0 0 _ (hC n pref) τ').trans (by omega)) τ

lemma costedDepPath_transcriptPeakQubits_le (α : ℕ → Type)
    (K : ∀ k : ℕ, BatchDepPrefix α k → CostedBatchProtocol d (α k) B) (Q : ℕ)
    (hQ : ∀ k pref τ, (K k pref).transcriptPeakQubits τ ≤ Q) :
    ∀ n τ, (costedDepPath α K n).transcriptPeakQubits τ ≤ Q
  | 0, ⟨⟩ => Nat.zero_le _
  | n + 1, τ => by
      have h := costedBind_transcriptPeakQubits_le _ _
        (costedDepPath_transcriptPeakQubits_le α K Q hQ n)
        (fun pref τ' => (costedMap_transcriptPeakQubits_le _ 0 0 _ (hQ n pref) τ').trans
          (max_le le_rfl (Nat.zero_le _))) τ
      exact h.trans (max_le le_rfl le_rfl)

end CostedBatchProtocol

/-! ## Section 3: Event-Level Protocol TV Combinators (`BatchProtoTVLe`) & Sigma TV Chain Rule -/

section ProtocolTVCombinators

lemma tvDist_le_one {α : Type*} [Fintype α] (p q : ProbDistribution α) :
    tvDist p q ≤ 1 := by
  unfold tvDist
  have h : ∑ x : α, |(p x : ℝ) - (q x : ℝ)| ≤ ∑ x : α, ((p x : ℝ) + (q x : ℝ)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hp := prob_nonneg p x
    have hq := prob_nonneg q x
    rw [abs_le]
    constructor <;> linarith
  rw [Finset.sum_add_distrib, p.normalized, q.normalized] at h
  linarith

lemma tvDist_pushforward_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p q : ProbDistribution α) :
    tvDist (probMap f p) (probMap f q) ≤ tvDist p q := by
  unfold tvDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hfiber : ∀ y : β,
      |((probMap f p) y : ℝ) - ((probMap f q) y : ℝ)| ≤
        ∑ x ∈ Finset.univ.filter (fun x => f x = y), |(p x : ℝ) - (q x : ℝ)| := by
    intro y
    rw [probMap_apply, probMap_apply, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ∑ y : β, |((probMap f p) y : ℝ) - ((probMap f q) y : ℝ)|
      ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x => f x = y), |(p x : ℝ) - (q x : ℝ)| :=
        Finset.sum_le_sum fun y _ => hfiber y
    _ = ∑ x : α, |(p x : ℝ) - (q x : ℝ)| :=
        Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _) _

lemma probExpect_sub_le_tvDist {α : Type*} [Fintype α] (p q : ProbDistribution α)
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
        rw [abs_le]
        constructor <;> linarith [hf0 x, hf1 x]
    _ = (1 / 2 : ℝ) * ∑ x : α, |(p x : ℝ) - (q x : ℝ)| := by
        rw [← Finset.sum_mul, mul_comm]

/-- Event-level total variation bound `≤ ε` between two `AdaptiveBatchProtocol`s whose outputs
    are related via `π : Out₁ → Out₂` (requires NO `[Fintype Out]`). Definitionally compatible
    with `WUP.PauliTomography.ProtoOutTVLe`. -/
def BatchProtoTVLe {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (π : Out₁ → Out₂) (P₁ : AdaptiveBatchProtocol d Out₁ B) (P₂ : AdaptiveBatchProtocol d Out₂ B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (ε : ℝ) : Prop :=
  ∀ (f : Out₂ → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    |probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
        (fun τ => f (π (AdaptiveBatchProtocol.transcriptOut τ))) -
     probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup)
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ ε

namespace BatchProtoTVLe

variable {d : Type} [Fintype d] [DecidableEq d]

lemma refl {Out : Type} {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (sup : AdaptiveBatchProtocol.BatchSupply d B) :
    BatchProtoTVLe id P P sup 0 := by
  intro f _ _
  simp

lemma mono {Out₁ Out₂ : Type} {B : ℕ}
    {π : Out₁ → Out₂} {P₁ : AdaptiveBatchProtocol d Out₁ B} {P₂ : AdaptiveBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε₁ ε₂ : ℝ}
    (h : BatchProtoTVLe π P₁ P₂ sup ε₁) (hle : ε₁ ≤ ε₂) :
    BatchProtoTVLe π P₁ P₂ sup ε₂ :=
  fun f hf0 hf1 => (h f hf0 hf1).trans hle

lemma symm {Out : Type} {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : BatchProtoTVLe id P₁ P₂ sup ε) :
    BatchProtoTVLe id P₂ P₁ sup ε := by
  intro f hf0 hf1
  rw [abs_sub_comm]
  exact h f hf0 hf1

lemma trans {Out₁ Out₂ Out₃ : Type} {B : ℕ}
    {π₁₂ : Out₁ → Out₂} {π₂₃ : Out₂ → Out₃}
    {P₁ : AdaptiveBatchProtocol d Out₁ B}
    {P₂ : AdaptiveBatchProtocol d Out₂ B}
    {P₃ : AdaptiveBatchProtocol d Out₃ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε₁ ε₂ : ℝ}
    (h₁₂ : BatchProtoTVLe π₁₂ P₁ P₂ sup ε₁)
    (h₂₃ : BatchProtoTVLe π₂₃ P₂ P₃ sup ε₂) :
    BatchProtoTVLe (π₂₃ ∘ π₁₂) P₁ P₃ sup (ε₁ + ε₂) := by
  intro f hf0 hf1
  have h1 := h₁₂ (f ∘ π₂₃) (fun x => hf0 (π₂₃ x)) (fun x => hf1 (π₂₃ x))
  have h2 := h₂₃ f hf0 hf1
  have htri := abs_sub_le
    (probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
      (fun τ => f ((π₂₃ ∘ π₁₂) (AdaptiveBatchProtocol.transcriptOut τ))))
    (probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup)
      (fun τ => f (π₂₃ (AdaptiveBatchProtocol.transcriptOut τ))))
    (probExpect (AdaptiveBatchProtocol.transcriptLaw P₃ sup)
      (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)))
  exact htri.trans (add_le_add h1 h2)

lemma of_proto_eq {Out₁ Out₂ : Type} {B : ℕ}
    {π : Out₁ → Out₂} {P₁ P₁' : AdaptiveBatchProtocol d Out₁ B}
    {P₂ P₂' : AdaptiveBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h1 : P₁ = P₁') (h2 : P₂ = P₂') (h : BatchProtoTVLe π P₁' P₂' sup ε) :
    BatchProtoTVLe π P₁ P₂ sup ε := by
  subst h1; subst h2; exact h

lemma probEvent_le {Out₁ Out₂ : Type} {B : ℕ}
    {π : Out₁ → Out₂} {P₁ : AdaptiveBatchProtocol d Out₁ B} {P₂ : AdaptiveBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : BatchProtoTVLe π P₁ P₂ sup ε) (E : Out₂ → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
      (fun τ => E (π (AdaptiveBatchProtocol.transcriptOut τ))) ≤
    probEvent (AdaptiveBatchProtocol.transcriptLaw P₂ sup)
      (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) + ε := by
  have h1 := h (fun x => if E x then (1 : ℝ) else 0)
    (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)
  rw [← probEvent_eq_expect, ← probEvent_eq_expect] at h1
  linarith [(abs_sub_le_iff.mp h1).1]

lemma probEvent_ge {Out₁ Out₂ : Type} {B : ℕ}
    {π : Out₁ → Out₂} {P₁ : AdaptiveBatchProtocol d Out₁ B} {P₂ : AdaptiveBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : BatchProtoTVLe π P₁ P₂ sup ε) (E : Out₂ → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw P₂ sup)
      (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) - ε ≤
    probEvent (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
      (fun τ => E (π (AdaptiveBatchProtocol.transcriptOut τ))) := by
  have h1 := h (fun x => if E x then (1 : ℝ) else 0)
    (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)
  rw [← probEvent_eq_expect, ← probEvent_eq_expect] at h1
  linarith [(abs_sub_le_iff.mp h1).2]

lemma of_tvDist {Out : Type} [Fintype Out] [DecidableEq Out] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (htv : tvDist (AdaptiveBatchProtocol.outputLaw P₁ sup)
      (AdaptiveBatchProtocol.outputLaw P₂ sup) ≤ ε) :
    BatchProtoTVLe id P₁ P₂ sup ε := by
  intro f hf0 hf1
  change |probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
      (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) -
    probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup)
      (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ ε
  rw [probExpect_transcript_eq_output, probExpect_transcript_eq_output]
  exact (probExpect_sub_le_tvDist _ _ f hf0 hf1).trans htv

lemma tvDist_outputLaw_le {Out : Type} [Fintype Out] [DecidableEq Out] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : BatchProtoTVLe id P₁ P₂ sup ε) :
    tvDist (AdaptiveBatchProtocol.outputLaw P₁ sup)
      (AdaptiveBatchProtocol.outputLaw P₂ sup) ≤ ε := by
  classical
  let p := AdaptiveBatchProtocol.outputLaw P₁ sup
  let q := AdaptiveBatchProtocol.outputLaw P₂ sup
  let f : Out → ℝ := fun x => if (q x : ℝ) ≤ (p x : ℝ) then 1 else 0
  have h1 := h f (fun x => by dsimp only [f]; split_ifs <;> norm_num)
    (fun x => by dsimp only [f]; split_ifs <;> norm_num)
  change |probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
      (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) -
    probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup)
      (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ ε at h1
  rw [probExpect_transcript_eq_output, probExpect_transcript_eq_output] at h1
  have hdiff : probExpect p f - probExpect q f = tvDist p q := by
    rw [tvDist_eq_pos_part]
    unfold probExpect
    rw [← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => (q x : ℝ) ≤ (p x : ℝ))]
    have hpos : ∑ x ∈ Finset.univ.filter (fun x => (q x : ℝ) ≤ (p x : ℝ)),
        ((p x : ℝ) * f x - (q x : ℝ) * f x) =
        ∑ x ∈ Finset.univ.filter (fun x => (q x : ℝ) ≤ (p x : ℝ)), ((p x : ℝ) - (q x : ℝ)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [f, (Finset.mem_filter.mp hx).2, ↓reduceIte]
      ring
    have hneg : ∑ x ∈ Finset.univ.filter (fun x => ¬ (q x : ℝ) ≤ (p x : ℝ)),
        ((p x : ℝ) * f x - (q x : ℝ) * f x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [f, (Finset.mem_filter.mp hx).2, ↓reduceIte]
      ring
    rw [hpos, hneg, add_zero]
  have hge := (abs_le.mp h1).2
  change probExpect p f - probExpect q f ≤ ε at hge
  linarith

lemma tvDist_protocolLaw_le {Out : Type} [Fintype Out] [DecidableEq Out] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} {ρ : MState d} {ε : ℝ}
    (h : BatchProtoTVLe id P₁ P₂ (AdaptiveBatchProtocol.iidSupply ρ) ε) :
    tvDist (AdaptiveBatchProtocol.protocolLaw P₁ ρ)
      (AdaptiveBatchProtocol.protocolLaw P₂ ρ) ≤ ε :=
  tvDist_outputLaw_le h

lemma batchMap {Out₁ Out₂ Out₁' Out₂' : Type} {B : ℕ}
    {π : Out₁ → Out₂} {π' : Out₁' → Out₂'} {g₁ : Out₁ → Out₁'} {g₂ : Out₂ → Out₂'}
    {P₁ : AdaptiveBatchProtocol d Out₁ B} {P₂ : AdaptiveBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : BatchProtoTVLe π P₁ P₂ sup ε) (hcomm : ∀ x, π' (g₁ x) = g₂ (π x)) :
    BatchProtoTVLe π' (WUP.Foundations.batchMap g₁ P₁) (WUP.Foundations.batchMap g₂ P₂) sup ε := by
  intro f hf0 hf1
  rw [batchMap_probExpect_out (h := fun y => f (π' y)), batchMap_probExpect_out (h := f)]
  have heq : (fun τ : AdaptiveBatchProtocol.Transcript P₁ =>
      f (π' (g₁ (AdaptiveBatchProtocol.transcriptOut τ)))) =
      fun τ => (f ∘ g₂) (π (AdaptiveBatchProtocol.transcriptOut τ)) :=
    funext fun τ => by simp [Function.comp, hcomm]
  rw [heq]
  exact h (f ∘ g₂) (fun x => hf0 (g₂ x)) (fun x => hf1 (g₂ x))

lemma batchBind {α₁ α₂ β₁ β₂ : Type} {B : ℕ}
    {πα : α₁ → α₂} {πβ : β₁ → β₂}
    {P₁ : AdaptiveBatchProtocol d α₁ B} {P₂ : AdaptiveBatchProtocol d α₂ B}
    {K₁ : α₁ → AdaptiveBatchProtocol d β₁ B} {K₂ : α₂ → AdaptiveBatchProtocol d β₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε₁ ε₂ : ℝ}
    (hP : BatchProtoTVLe πα P₁ P₂ sup ε₁)
    (hK : ∀ τ₁ : AdaptiveBatchProtocol.Transcript P₁,
      BatchProtoTVLe πβ (K₁ (AdaptiveBatchProtocol.transcriptOut τ₁))
        (K₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁))) sup ε₂) :
    BatchProtoTVLe πβ (WUP.Foundations.batchBind P₁ K₁)
      (WUP.Foundations.batchBind P₂ K₂) sup (ε₁ + ε₂) := by
  intro f hf0 hf1
  rw [batchBind_probExpect_out (g := fun y => f (πβ y)), batchBind_probExpect_out (g := f)]
  let g₁ : α₁ → ℝ := fun x₁ =>
    probExpect (AdaptiveBatchProtocol.transcriptLaw (K₁ x₁) sup)
      (fun τ₂ => f (πβ (AdaptiveBatchProtocol.transcriptOut τ₂)))
  let g₂ : α₂ → ℝ := fun x₂ =>
    probExpect (AdaptiveBatchProtocol.transcriptLaw (K₂ x₂) sup)
      (fun τ₂ => f (AdaptiveBatchProtocol.transcriptOut τ₂))
  have hg₂_0 : ∀ x₂, 0 ≤ g₂ x₂ := fun x₂ =>
    probExpect_nonneg _ (fun τ₂ => hf0 (AdaptiveBatchProtocol.transcriptOut τ₂))
  have hg₂_1 : ∀ x₂, g₂ x₂ ≤ 1 := fun x₂ =>
    (probExpect_mono _ (fun τ₂ => hf1 (AdaptiveBatchProtocol.transcriptOut τ₂))).trans_eq
      (probExpect_const _ 1)
  have hpart1 : |probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
        (fun τ₁ => g₁ (AdaptiveBatchProtocol.transcriptOut τ₁)) -
      probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
        (fun τ₁ => g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁)))| ≤ ε₂ := by
    have hsub : probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
          (fun τ₁ => g₁ (AdaptiveBatchProtocol.transcriptOut τ₁)) -
        probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
          (fun τ₁ => g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁))) =
        probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
          (fun τ₁ => g₁ (AdaptiveBatchProtocol.transcriptOut τ₁) -
            g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁))) := by
      unfold probExpect
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ₁ _ => by ring
    rw [hsub]
    unfold probExpect
    calc |∑ τ₁, (AdaptiveBatchProtocol.transcriptLaw P₁ sup τ₁ : ℝ) *
            (g₁ (AdaptiveBatchProtocol.transcriptOut τ₁) -
              g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁)))|
        ≤ ∑ τ₁, |(AdaptiveBatchProtocol.transcriptLaw P₁ sup τ₁ : ℝ) *
            (g₁ (AdaptiveBatchProtocol.transcriptOut τ₁) -
              g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ τ₁, (AdaptiveBatchProtocol.transcriptLaw P₁ sup τ₁ : ℝ) * ε₂ := by
          refine Finset.sum_le_sum fun τ₁ _ => ?_
          rw [abs_mul, abs_of_nonneg (prob_nonneg _ τ₁)]
          exact mul_le_mul_of_nonneg_left (hK τ₁ f hf0 hf1) (prob_nonneg _ τ₁)
      _ = ε₂ := by
          rw [← Finset.sum_mul, (AdaptiveBatchProtocol.transcriptLaw P₁ sup).normalized, one_mul]
  have hpart2 : |probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
        (fun τ₁ => g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁))) -
      probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup)
        (fun τ₁ => g₂ (AdaptiveBatchProtocol.transcriptOut τ₁))| ≤ ε₁ :=
    hP g₂ hg₂_0 hg₂_1
  have htri := abs_sub_le
    (probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
      (fun τ₁ => g₁ (AdaptiveBatchProtocol.transcriptOut τ₁)))
    (probExpect (AdaptiveBatchProtocol.transcriptLaw P₁ sup)
      (fun τ₁ => g₂ (πα (AdaptiveBatchProtocol.transcriptOut τ₁))))
    (probExpect (AdaptiveBatchProtocol.transcriptLaw P₂ sup)
      (fun τ₁ => g₂ (AdaptiveBatchProtocol.transcriptOut τ₁)))
  linarith

lemma batchBindVal {α₁ α₂ β₁ β₂ : Type} {B : ℕ}
    {πα : α₁ → α₂} {πβ : β₁ → β₂}
    {P₁ : AdaptiveBatchProtocol d α₁ B} {P₂ : AdaptiveBatchProtocol d α₂ B}
    {K₁ : α₁ → AdaptiveBatchProtocol d β₁ B} {K₂ : α₂ → AdaptiveBatchProtocol d β₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε₁ ε₂ : ℝ}
    (hP : BatchProtoTVLe πα P₁ P₂ sup ε₁)
    (hK : ∀ x : α₁, BatchProtoTVLe πβ (K₁ x) (K₂ (πα x)) sup ε₂) :
    BatchProtoTVLe πβ (WUP.Foundations.batchBind P₁ K₁)
      (WUP.Foundations.batchBind P₂ K₂) sup (ε₁ + ε₂) :=
  batchBind hP (fun τ₁ => hK (AdaptiveBatchProtocol.transcriptOut τ₁))

lemma batchSeq {Out₁ Out₂ : Type} {B : ℕ} :
    ∀ (N : ℕ) {π : Out₁ → Out₂}
      (P₁ : Fin N → AdaptiveBatchProtocol d Out₁ B)
      (P₂ : Fin N → AdaptiveBatchProtocol d Out₂ B)
      (sup : AdaptiveBatchProtocol.BatchSupply d B) (ε : Fin N → ℝ),
      (∀ i, BatchProtoTVLe π (P₁ i) (P₂ i) sup (ε i)) →
      BatchProtoTVLe (fun (xs : Fin N → Out₁) (r : Fin N) => π (xs r))
        (WUP.Foundations.batchSeq N P₁) (WUP.Foundations.batchSeq N P₂) sup (∑ i : Fin N, ε i)
  | 0, π, _, _, sup, _, _ => by
      intro f _ _
      change |probExpect ((AdaptiveBatchProtocol.halt Fin.elim0).transcriptLaw sup)
          (fun τ => f (fun r : Fin 0 => π (AdaptiveBatchProtocol.transcriptOut τ r))) -
        probExpect ((AdaptiveBatchProtocol.halt Fin.elim0).transcriptLaw sup)
          (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ _
      rw [probExpect_halt_eq Fin.elim0 sup (fun xs => f (fun r : Fin 0 => π (xs r))),
        probExpect_halt_eq Fin.elim0 sup f]
      have h0 : (fun r : Fin 0 => π (Fin.elim0 r)) = Fin.elim0 := funext fun r => Fin.elim0 r
      simp [h0]
  | N + 1, π, P₁, P₂, sup, ε, h => by
      have ih := batchSeq N (fun i => P₁ i.castSucc) (fun i => P₂ i.castSucc) sup
        (fun i => ε i.castSucc) (fun i => h i.castSucc)
      rw [Fin.sum_univ_castSucc]
      exact batchBindVal ih (fun pref =>
        batchMap (π' := fun (xs : Fin (N + 1) → Out₁) (r : Fin (N + 1)) => π (xs r))
          (h (Fin.last N)) (fun last => by
            funext r
            refine Fin.lastCases ?_ (fun j => ?_) r <;> simp [Fin.snoc]))

lemma batchRepeat {Out₁ Out₂ : Type} {B : ℕ}
    {π : Out₁ → Out₂} {P₁ : AdaptiveBatchProtocol d Out₁ B} {P₂ : AdaptiveBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : BatchProtoTVLe π P₁ P₂ sup ε) (N : ℕ) :
    BatchProtoTVLe (fun (xs : Fin N → Out₁) (r : Fin N) => π (xs r))
      (WUP.Foundations.batchRepeat N P₁) (WUP.Foundations.batchRepeat N P₂) sup ((N : ℝ) * ε) := by
  have hseq := batchSeq N (fun _ => P₁) (fun _ => P₂) sup (fun _ => ε) (fun _ => h)
  simpa [WUP.Foundations.batchRepeat] using hseq

lemma batchDepSeq {B : ℕ} :
    ∀ (G : ℕ) {α₁ α₂ : Fin G → Type} (π : ∀ g, α₁ g → α₂ g)
      (P₁ : ∀ g, AdaptiveBatchProtocol d (α₁ g) B) (P₂ : ∀ g, AdaptiveBatchProtocol d (α₂ g) B)
      (sup : AdaptiveBatchProtocol.BatchSupply d B) (ε : Fin G → ℝ),
      (∀ g, BatchProtoTVLe (π g) (P₁ g) (P₂ g) sup (ε g)) →
      BatchProtoTVLe (fun (xs : ∀ g, α₁ g) g => π g (xs g))
        (WUP.Foundations.batchDepSeq G P₁) (WUP.Foundations.batchDepSeq G P₂) sup (∑ g : Fin G, ε g)
  | 0, _, _, π, _, _, sup, _, _ => by
      intro f _ _
      change |probExpect ((AdaptiveBatchProtocol.halt fun g => Fin.elim0 g).transcriptLaw sup)
          (fun τ => f (fun g : Fin 0 => π g (AdaptiveBatchProtocol.transcriptOut τ g))) -
        probExpect ((AdaptiveBatchProtocol.halt fun g => Fin.elim0 g).transcriptLaw sup)
          (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ _
      rw [probExpect_halt_eq (fun g => Fin.elim0 g) sup (fun xs => f (fun g : Fin 0 => π g (xs g))),
        probExpect_halt_eq (fun g => Fin.elim0 g) sup f]
      have h0 : (fun g : Fin 0 => π g (Fin.elim0 g)) = fun g => Fin.elim0 g :=
        funext fun g => Fin.elim0 g
      simp [h0]
  | G + 1, α₁, α₂, π, P₁, P₂, sup, ε, h => by
      have ih := batchDepSeq G (fun g => π g.castSucc) (fun g => P₁ g.castSucc)
        (fun g => P₂ g.castSucc) sup (fun g => ε g.castSucc) (fun g => h g.castSucc)
      rw [Fin.sum_univ_castSucc]
      exact batchBindVal ih (fun pref =>
        batchMap (π' := fun (xs : ∀ g : Fin (G + 1), α₁ g) g => π g (xs g))
          (h (Fin.last G)) (fun last => by
            funext g
            refine Fin.lastCases ?_ (fun j => ?_) g <;> simp [Fin.snoc]))

lemma batchDepPath {B : ℕ} (α : ℕ → Type)
    (K₁ K₂ : ∀ k : ℕ, BatchDepPrefix α k → AdaptiveBatchProtocol d (α k) B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (ε : ℕ → ℝ)
    (hK : ∀ k pref, BatchProtoTVLe id (K₁ k pref) (K₂ k pref) sup (ε k)) :
    ∀ n : ℕ,
      BatchProtoTVLe id (WUP.Foundations.batchDepPath α K₁ n)
        (WUP.Foundations.batchDepPath α K₂ n) sup (∑ k ∈ Finset.range n, ε k)
  | 0 => by
      change BatchProtoTVLe id (AdaptiveBatchProtocol.halt fun j => Fin.elim0 j)
        (AdaptiveBatchProtocol.halt fun j => Fin.elim0 j) sup 0
      exact refl _ sup
  | n + 1 => by
      rw [Finset.sum_range_succ]
      exact batchBindVal (batchDepPath α K₁ K₂ sup ε hK n) (fun pref =>
        batchMap (hK n pref) (fun _ => rfl))

/-- Single-step TV bound comparing two `AdaptiveBatchProtocol.step` nodes on the same outcome space. -/
lemma step {Out₁ Out₂ : Type} {B k m : ℕ} {hk : k ≤ B} {hm : 0 < m}
    {π : Out₁ → Out₂}
    {Λ₁ Λ₂ : POVM (Fin m) (Fin k → d)}
    {next₁ : Fin m → AdaptiveBatchProtocol d Out₁ B}
    {next₂ : Fin m → AdaptiveBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε₁ ε₂ : ℝ}
    (hstep : tvDist (Λ₁.measure (sup k hk)) (Λ₂.measure (sup k hk)) ≤ ε₁)
    (hnext : ∀ y : Fin m, BatchProtoTVLe π (next₁ y) (next₂ y) sup ε₂) :
    BatchProtoTVLe π (.step k hk m hm Λ₁ next₁) (.step k hk m hm Λ₂ next₂) sup (ε₁ + ε₂) := by
  intro f hf0 hf1
  let g₁ : Fin m → ℝ := fun y =>
    probExpect (AdaptiveBatchProtocol.transcriptLaw (next₁ y) sup)
      (fun t => f (π (AdaptiveBatchProtocol.transcriptOut t)))
  let g₂ : Fin m → ℝ := fun y =>
    probExpect (AdaptiveBatchProtocol.transcriptLaw (next₂ y) sup)
      (fun t => f (AdaptiveBatchProtocol.transcriptOut t))
  have hE1 : probExpect (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ₁ next₁) sup)
      (fun τ => f (π (AdaptiveBatchProtocol.transcriptOut τ))) =
      probExpect (Λ₁.measure (sup k hk)) g₁ := by
    unfold probExpect
    rw [AdaptiveBatchProtocol.sum_transcript_step]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [g₁, probExpect]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by
      change ((Λ₁.measure (sup k hk) y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next₁ y) sup t : ℝ)) *
        f (π (AdaptiveBatchProtocol.transcriptOut t)) = _
      ring
  have hE2 : probExpect (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ₂ next₂) sup)
      (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (Λ₂.measure (sup k hk)) g₂ := by
    unfold probExpect
    rw [AdaptiveBatchProtocol.sum_transcript_step]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [g₂, probExpect]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by
      change ((Λ₂.measure (sup k hk) y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next₂ y) sup t : ℝ)) *
        f (AdaptiveBatchProtocol.transcriptOut t) = _
      ring
  rw [hE1, hE2]
  have hg₂_0 : ∀ y, 0 ≤ g₂ y := fun y =>
    probExpect_nonneg _ (fun t => hf0 (AdaptiveBatchProtocol.transcriptOut t))
  have hg₂_1 : ∀ y, g₂ y ≤ 1 := fun y =>
    (probExpect_mono _ (fun t => hf1 (AdaptiveBatchProtocol.transcriptOut t))).trans_eq
      (probExpect_const _ 1)
  have hpart1 : |probExpect (Λ₁.measure (sup k hk)) g₁ - probExpect (Λ₁.measure (sup k hk)) g₂| ≤ ε₂ := by
    rw [← probExpect_sub]
    unfold probExpect
    calc |∑ y : Fin m, (Λ₁.measure (sup k hk) y : ℝ) * (g₁ y - g₂ y)|
        ≤ ∑ y : Fin m, |(Λ₁.measure (sup k hk) y : ℝ) * (g₁ y - g₂ y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Fin m, (Λ₁.measure (sup k hk) y : ℝ) * ε₂ := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (prob_nonneg _ y)]
          exact mul_le_mul_of_nonneg_left (hnext y f hf0 hf1) (prob_nonneg _ y)
      _ = ε₂ := by rw [← Finset.sum_mul, (Λ₁.measure (sup k hk)).normalized, one_mul]
  have hpart2 : |probExpect (Λ₁.measure (sup k hk)) g₂ - probExpect (Λ₂.measure (sup k hk)) g₂| ≤ ε₁ :=
    (probExpect_sub_le_tvDist _ _ g₂ hg₂_0 hg₂_1).trans hstep
  have htri := abs_sub_le (probExpect (Λ₁.measure (sup k hk)) g₁)
    (probExpect (Λ₁.measure (sup k hk)) g₂) (probExpect (Λ₂.measure (sup k hk)) g₂)
  linarith

end BatchProtoTVLe

/-! ### Direct `CostedBatchProtocol` TV Combinators -/

namespace CostedBatchProtocol

variable {d : Type} [Fintype d] [DecidableEq d]

lemma tvLe_measure {Out₁ Out₂ α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {B k : ℕ}
    {hk : k ≤ B} {π : Out₁ → Out₂}
    {M₁ M₂ : POVM α (Fin k → d)} {g₁ o₁ b₁ q₁ g₂ o₂ b₂ q₂ : ℕ}
    {next₁ : α → CostedBatchProtocol d Out₁ B}
    {next₂ : α → CostedBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε₁ ε₂ : ℝ}
    (hstep : tvDist (M₁.measure (sup k hk)) (M₂.measure (sup k hk)) ≤ ε₁)
    (hnext : ∀ y : α, BatchProtoTVLe π (next₁ y).toProtocol (next₂ y).toProtocol sup ε₂) :
    BatchProtoTVLe π
      (measure hk M₁ g₁ o₁ b₁ q₁ next₁).toProtocol
      (measure hk M₂ g₂ o₂ b₂ q₂ next₂).toProtocol sup (ε₁ + ε₂) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  refine BatchProtoTVLe.step ?_ (fun i => hnext (e.symm i))
  have htv_eq : tvDist ((reindexPOVM e.symm M₁).measure (sup k hk))
      ((reindexPOVM e.symm M₂).measure (sup k hk)) =
      tvDist (M₁.measure (sup k hk)) (M₂.measure (sup k hk)) := by
    unfold tvDist
    congr 1
    exact Equiv.sum_comp e.symm (fun y => |(M₁.measure (sup k hk) y : ℝ) - (M₂.measure (sup k hk) y : ℝ)|)
  rwa [htv_eq]

lemma tvLe_singleStep {Out₁ Out₂ α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {B k : ℕ}
    {hk : k ≤ B} {π : Out₁ → Out₂}
    {M₁ M₂ : POVM α (Fin k → d)} {g₁ o₁ b₁ pb₁ q₁ g₂ o₂ b₂ pb₂ q₂ : ℕ}
    {f₁ : α → Out₁} {f₂ : α → Out₂}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (hstep : tvDist (M₁.measure (sup k hk)) (M₂.measure (sup k hk)) ≤ ε)
    (hcomm : ∀ y : α, π (f₁ y) = f₂ y) :
    BatchProtoTVLe π
      (singleStep hk M₁ g₁ o₁ b₁ pb₁ q₁ f₁).toProtocol
      (singleStep hk M₂ g₂ o₂ b₂ pb₂ q₂ f₂).toProtocol sup ε := by
  have h := tvLe_measure (g₁ := g₁) (o₁ := o₁) (b₁ := b₁) (q₁ := q₁)
    (g₂ := g₂) (o₂ := o₂) (b₂ := b₂) (q₂ := q₂)
    (next₁ := fun y => .halt (f₁ y) pb₁ q₁) (next₂ := fun y => .halt (f₂ y) pb₂ q₂)
    hstep (ε₂ := 0) (fun y f _ _ => by
      change |probExpect ((AdaptiveBatchProtocol.halt (f₁ y)).transcriptLaw sup)
          (fun τ => f (π (AdaptiveBatchProtocol.transcriptOut τ))) -
        probExpect ((AdaptiveBatchProtocol.halt (f₂ y)).transcriptLaw sup)
          (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ 0
      rw [probExpect_halt_eq (f₁ y) sup (fun x => f (π x)), probExpect_halt_eq (f₂ y) sup f, hcomm y]
      simp)
  unfold singleStep
  exact h.mono (by linarith)

lemma tvLe_costedMap {Out₁ Out₂ Out₁' Out₂' : Type} {B : ℕ}
    {π : Out₁ → Out₂} {π' : Out₁' → Out₂'} {g₁ : Out₁ → Out₁'} {g₂ : Out₂ → Out₂'}
    {b₁ q₁ b₂ q₂ : ℕ}
    {P₁ : CostedBatchProtocol d Out₁ B} {P₂ : CostedBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : BatchProtoTVLe π P₁.toProtocol P₂.toProtocol sup ε)
    (hcomm : ∀ x, π' (g₁ x) = g₂ (π x)) :
    BatchProtoTVLe π'
      (costedMap g₁ b₁ q₁ P₁).toProtocol (costedMap g₂ b₂ q₂ P₂).toProtocol sup ε := by
  rw [toProtocol_costedMap, toProtocol_costedMap]
  exact BatchProtoTVLe.batchMap h hcomm

lemma tvLe_costedBind {α₁ α₂ β₁ β₂ : Type} {B : ℕ}
    {πα : α₁ → α₂} {πβ : β₁ → β₂}
    {P₁ : CostedBatchProtocol d α₁ B} {P₂ : CostedBatchProtocol d α₂ B}
    {K₁ : α₁ → CostedBatchProtocol d β₁ B} {K₂ : α₂ → CostedBatchProtocol d β₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε₁ ε₂ : ℝ}
    (hP : BatchProtoTVLe πα P₁.toProtocol P₂.toProtocol sup ε₁)
    (hK : ∀ x : α₁, BatchProtoTVLe πβ (K₁ x).toProtocol (K₂ (πα x)).toProtocol sup ε₂) :
    BatchProtoTVLe πβ
      (costedBind P₁ K₁).toProtocol (costedBind P₂ K₂).toProtocol sup (ε₁ + ε₂) := by
  rw [toProtocol_costedBind, toProtocol_costedBind]
  exact BatchProtoTVLe.batchBindVal hP hK

lemma tvLe_costedRepeat {Out₁ Out₂ : Type} {B : ℕ}
    {π : Out₁ → Out₂}
    {P₁ : CostedBatchProtocol d Out₁ B} {P₂ : CostedBatchProtocol d Out₂ B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : BatchProtoTVLe π P₁.toProtocol P₂.toProtocol sup ε) (N : ℕ) :
    BatchProtoTVLe (fun (xs : Fin N → Out₁) (r : Fin N) => π (xs r))
      (costedRepeat N P₁).toProtocol (costedRepeat N P₂).toProtocol sup ((N : ℝ) * ε) := by
  rw [toProtocol_costedRepeat, toProtocol_costedRepeat]
  exact BatchProtoTVLe.batchRepeat h N

lemma tvLe_costedDepSeq {B : ℕ}
    (G : ℕ) {α₁ α₂ : Fin G → Type} (π : ∀ g, α₁ g → α₂ g)
    (P₁ : ∀ g, CostedBatchProtocol d (α₁ g) B) (P₂ : ∀ g, CostedBatchProtocol d (α₂ g) B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (ε : Fin G → ℝ)
    (h : ∀ g, BatchProtoTVLe (π g) (P₁ g).toProtocol (P₂ g).toProtocol sup (ε g)) :
    BatchProtoTVLe (fun (xs : ∀ g, α₁ g) g => π g (xs g))
      (costedDepSeq G P₁).toProtocol (costedDepSeq G P₂).toProtocol sup (∑ g : Fin G, ε g) := by
  rw [toProtocol_costedDepSeq, toProtocol_costedDepSeq]
  exact BatchProtoTVLe.batchDepSeq G π (fun g => (P₁ g).toProtocol)
    (fun g => (P₂ g).toProtocol) sup ε h

lemma tvLe_costedDepPath {B : ℕ} (α : ℕ → Type)
    (K₁ K₂ : ∀ k : ℕ, BatchDepPrefix α k → CostedBatchProtocol d (α k) B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (ε : ℕ → ℝ)
    (hK : ∀ k pref, BatchProtoTVLe id (K₁ k pref).toProtocol (K₂ k pref).toProtocol sup (ε k))
    (n : ℕ) :
    BatchProtoTVLe id
      (costedDepPath α K₁ n).toProtocol (costedDepPath α K₂ n).toProtocol sup
      (∑ k ∈ Finset.range n, ε k) := by
  rw [toProtocol_costedDepPath, toProtocol_costedDepPath]
  exact BatchProtoTVLe.batchDepPath α (fun k pref => (K₁ k pref).toProtocol)
    (fun k pref => (K₂ k pref).toProtocol) sup ε hK n

end CostedBatchProtocol

/-! ### Dependent-Type Two-Stage Sigma TV Chain Rule (`sigmaBindDist`, `tvDist_probBindSigma_le`) -/

/-- Dependent-type (Sigma) two-stage joint distribution on `Σ a : α, β a`
    (clash-free with `WUP.ADAPTGradients.probBindSigma`). -/
def sigmaBindDist {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    (p : ProbDistribution α) (K : (a : α) → ProbDistribution (β a)) :
    ProbDistribution (Σ a : α, β a) :=
  ProbDistribution.mk'
    (fun xy => (p xy.1 : ℝ) * (K xy.1 xy.2 : ℝ))
    (fun xy => mul_nonneg (prob_nonneg p xy.1) (prob_nonneg (K xy.1) xy.2))
    (by
      rw [Fintype.sum_sigma]
      simp_rw [← Finset.mul_sum, (K _).normalized, mul_one]
      exact p.normalized)

lemma sigmaBindDist_apply {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    (p : ProbDistribution α) (K : (a : α) → ProbDistribution (β a)) (a : α) (b : β a) :
    (sigmaBindDist p K ⟨a, b⟩ : ℝ) = (p a : ℝ) * (K a b : ℝ) := rfl

/-- **General two-stage dependent Sigma TV chain rule (right/ideal conditioning):**
    Works directly on ANY two distributions `P₁, P₂` on `Σ a : α, β a` that factor as
    `P₁ ⟨a, b⟩ = p₁ a * K₁ a b` and `P₂ ⟨a, b⟩ = p₂ a * K₂ a b` (including
    `sigmaBindDist` and `WUP.ADAPTGradients.probBindSigma` via `fun _ _ => rfl`). -/
theorem tvDist_probBindSigma_le {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    {p₁ p₂ : ProbDistribution α}
    {K₁ K₂ : (a : α) → ProbDistribution (β a)}
    {P₁ P₂ : ProbDistribution (Σ a : α, β a)}
    (hP₁ : ∀ a b, (P₁ ⟨a, b⟩ : ℝ) = (p₁ a : ℝ) * (K₁ a b : ℝ))
    (hP₂ : ∀ a b, (P₂ ⟨a, b⟩ : ℝ) = (p₂ a : ℝ) * (K₂ a b : ℝ)) :
    tvDist P₁ P₂ ≤ tvDist p₁ p₂ + probExpect p₂ (fun a => tvDist (K₁ a) (K₂ a)) := by
  unfold tvDist probExpect
  rw [Fintype.sum_sigma]
  have hrow : ∀ a : α,
      ∑ b : β a, |(P₁ ⟨a, b⟩ : ℝ) - (P₂ ⟨a, b⟩ : ℝ)| ≤
        |(p₁ a : ℝ) - (p₂ a : ℝ)| + (p₂ a : ℝ) * ∑ b : β a, |(K₁ a b : ℝ) - (K₂ a b : ℝ)| := by
    intro a
    have hpt : ∀ b : β a,
        |(P₁ ⟨a, b⟩ : ℝ) - (P₂ ⟨a, b⟩ : ℝ)| ≤
          |(p₁ a : ℝ) - (p₂ a : ℝ)| * (K₁ a b : ℝ) +
          (p₂ a : ℝ) * |(K₁ a b : ℝ) - (K₂ a b : ℝ)| := by
      intro b
      rw [hP₁ a b, hP₂ a b]
      have hsplit : (p₁ a : ℝ) * (K₁ a b : ℝ) - (p₂ a : ℝ) * (K₂ a b : ℝ) =
          ((p₁ a : ℝ) - (p₂ a : ℝ)) * (K₁ a b : ℝ) +
          (p₂ a : ℝ) * ((K₁ a b : ℝ) - (K₂ a b : ℝ)) := by ring
      rw [hsplit]
      calc |((p₁ a : ℝ) - (p₂ a : ℝ)) * (K₁ a b : ℝ) +
              (p₂ a : ℝ) * ((K₁ a b : ℝ) - (K₂ a b : ℝ))|
          ≤ |((p₁ a : ℝ) - (p₂ a : ℝ)) * (K₁ a b : ℝ)| +
              |(p₂ a : ℝ) * ((K₁ a b : ℝ) - (K₂ a b : ℝ))| := abs_add_le _ _
        _ = |(p₁ a : ℝ) - (p₂ a : ℝ)| * (K₁ a b : ℝ) +
              (p₂ a : ℝ) * |(K₁ a b : ℝ) - (K₂ a b : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (prob_nonneg (K₁ a) b),
              abs_of_nonneg (prob_nonneg p₂ a)]
    calc ∑ b : β a, |(P₁ ⟨a, b⟩ : ℝ) - (P₂ ⟨a, b⟩ : ℝ)|
        ≤ ∑ b : β a, (|(p₁ a : ℝ) - (p₂ a : ℝ)| * (K₁ a b : ℝ) +
            (p₂ a : ℝ) * |(K₁ a b : ℝ) - (K₂ a b : ℝ)|) := Finset.sum_le_sum fun b _ => hpt b
      _ = |(p₁ a : ℝ) - (p₂ a : ℝ)| * (∑ b : β a, (K₁ a b : ℝ)) +
            (p₂ a : ℝ) * ∑ b : β a, |(K₁ a b : ℝ) - (K₂ a b : ℝ)| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = |(p₁ a : ℝ) - (p₂ a : ℝ)| +
            (p₂ a : ℝ) * ∑ b : β a, |(K₁ a b : ℝ) - (K₂ a b : ℝ)| := by
          rw [(K₁ a).normalized, mul_one]
  have hsum : ∑ a : α, ∑ b : β a, |(P₁ ⟨a, b⟩ : ℝ) - (P₂ ⟨a, b⟩ : ℝ)| ≤
      (∑ a : α, |(p₁ a : ℝ) - (p₂ a : ℝ)|) +
      ∑ a : α, (p₂ a : ℝ) * ∑ b : β a, |(K₁ a b : ℝ) - (K₂ a b : ℝ)| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => hrow a
  have hhalf : (1 / 2 : ℝ) * ∑ a : α, (p₂ a : ℝ) * ∑ b : β a, |(K₁ a b : ℝ) - (K₂ a b : ℝ)| =
      ∑ a : α, (p₂ a : ℝ) * ((1 / 2 : ℝ) * ∑ b : β a, |(K₁ a b : ℝ) - (K₂ a b : ℝ)|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Symmetric two-stage Sigma TV chain rule conditioning on `p₁`. -/
theorem tvDist_probBindSigma_le_left {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    {p₁ p₂ : ProbDistribution α}
    {K₁ K₂ : (a : α) → ProbDistribution (β a)}
    {P₁ P₂ : ProbDistribution (Σ a : α, β a)}
    (hP₁ : ∀ a b, (P₁ ⟨a, b⟩ : ℝ) = (p₁ a : ℝ) * (K₁ a b : ℝ))
    (hP₂ : ∀ a b, (P₂ ⟨a, b⟩ : ℝ) = (p₂ a : ℝ) * (K₂ a b : ℝ)) :
    tvDist P₁ P₂ ≤ tvDist p₁ p₂ + probExpect p₁ (fun a => tvDist (K₁ a) (K₂ a)) := by
  have h := tvDist_probBindSigma_le hP₂ hP₁
  rw [tvDist_comm P₂ P₁, tvDist_comm p₂ p₁] at h
  have hEq : probExpect p₁ (fun a => tvDist (K₂ a) (K₁ a)) =
      probExpect p₁ (fun a => tvDist (K₁ a) (K₂ a)) := by
    unfold probExpect
    refine Finset.sum_congr rfl fun a _ => by dsimp only; rw [tvDist_comm]
  rwa [hEq] at h

/-- Uniform-kernel corollary of `tvDist_probBindSigma_le`. -/
theorem tvDist_probBindSigma_le_add {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    {p₁ p₂ : ProbDistribution α}
    {K₁ K₂ : (a : α) → ProbDistribution (β a)}
    {P₁ P₂ : ProbDistribution (Σ a : α, β a)}
    {ε₁ ε₂ : ℝ}
    (hP₁ : ∀ a b, (P₁ ⟨a, b⟩ : ℝ) = (p₁ a : ℝ) * (K₁ a b : ℝ))
    (hP₂ : ∀ a b, (P₂ ⟨a, b⟩ : ℝ) = (p₂ a : ℝ) * (K₂ a b : ℝ))
    (hp : tvDist p₁ p₂ ≤ ε₁) (hK : ∀ a, tvDist (K₁ a) (K₂ a) ≤ ε₂) :
    tvDist P₁ P₂ ≤ ε₁ + ε₂ := by
  have h1 := tvDist_probBindSigma_le hP₁ hP₂
  have h2 : probExpect p₂ (fun a => tvDist (K₁ a) (K₂ a)) ≤ ε₂ :=
    (probExpect_mono p₂ hK).trans_eq (probExpect_const p₂ ε₂)
  linarith

/-- Good-event corollary of `tvDist_probBindSigma_le`: when Stage 2 kernels agree to `ε₂` on
    a good Stage 1 event `Good` with `p₂(¬ Good) ≤ δ_bad`, the full joint TV is at most
    `tvDist p₁ p₂ + δ_bad + ε₂`. -/
theorem tvDist_probBindSigma_le_of_good {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    {p₁ p₂ : ProbDistribution α}
    {K₁ K₂ : (a : α) → ProbDistribution (β a)}
    {P₁ P₂ : ProbDistribution (Σ a : α, β a)}
    (Good : α → Prop) [DecidablePred Good] {δ_bad ε₂ : ℝ}
    (hε₂ : 0 ≤ ε₂)
    (hP₁ : ∀ a b, (P₁ ⟨a, b⟩ : ℝ) = (p₁ a : ℝ) * (K₁ a b : ℝ))
    (hP₂ : ∀ a b, (P₂ ⟨a, b⟩ : ℝ) = (p₂ a : ℝ) * (K₂ a b : ℝ))
    (hbad : probEvent p₂ (fun a => ¬ Good a) ≤ δ_bad)
    (hK : ∀ a, Good a → tvDist (K₁ a) (K₂ a) ≤ ε₂) :
    tvDist P₁ P₂ ≤ tvDist p₁ p₂ + δ_bad + ε₂ := by
  have hmain := tvDist_probBindSigma_le hP₁ hP₂
  have hexp : probExpect p₂ (fun a => tvDist (K₁ a) (K₂ a)) ≤ δ_bad + ε₂ := by
    unfold probExpect
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := Good)]
    have hgood : ∑ a ∈ Finset.univ.filter Good, (p₂ a : ℝ) * tvDist (K₁ a) (K₂ a) ≤ ε₂ := by
      calc ∑ a ∈ Finset.univ.filter Good, (p₂ a : ℝ) * tvDist (K₁ a) (K₂ a)
          ≤ ∑ a ∈ Finset.univ.filter Good, (p₂ a : ℝ) * ε₂ :=
            Finset.sum_le_sum fun a ha =>
              mul_le_mul_of_nonneg_left (hK a (Finset.mem_filter.mp ha).2) (prob_nonneg p₂ a)
        _ = (∑ a ∈ Finset.univ.filter Good, (p₂ a : ℝ)) * ε₂ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ε₂ := mul_le_mul_of_nonneg_right (probEvent_le_one p₂ Good) hε₂
        _ = ε₂ := one_mul ε₂
    have hnot : ∑ a ∈ Finset.univ.filter (fun a => ¬ Good a),
          (p₂ a : ℝ) * tvDist (K₁ a) (K₂ a) ≤ δ_bad := by
      calc ∑ a ∈ Finset.univ.filter (fun a => ¬ Good a), (p₂ a : ℝ) * tvDist (K₁ a) (K₂ a)
          ≤ ∑ a ∈ Finset.univ.filter (fun a => ¬ Good a), (p₂ a : ℝ) * 1 :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (tvDist_le_one _ _) (prob_nonneg p₂ a)
        _ = probEvent p₂ (fun a => ¬ Good a) := by simp [probEvent]
        _ ≤ δ_bad := hbad
    linarith
  linarith

theorem tvDist_sigmaBindDist_le {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    (p₁ p₂ : ProbDistribution α) (K₁ K₂ : (a : α) → ProbDistribution (β a)) :
    tvDist (sigmaBindDist p₁ K₁) (sigmaBindDist p₂ K₂) ≤
      tvDist p₁ p₂ + probExpect p₂ (fun a => tvDist (K₁ a) (K₂ a)) :=
  tvDist_probBindSigma_le (fun _ _ => rfl) (fun _ _ => rfl)

end ProtocolTVCombinators

/-! ## Section 4: Uniform Born-Rule TV Perturbation from Unitary / Vector Approximation -/

section UnitaryPOVMPerturbation

private def quadForm {D : Type} [Fintype D] (v : EuclideanSpace ℂ D) (A : Matrix D D ℂ) : ℂ :=
  star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)

/-- Core spectral Cauchy-Schwarz pure-vector POVM perturbation bound:
    for ANY `Λ : POVM α D`, unit vectors `v w : EuclideanSpace ℂ D`, and global phase `φ : ℝ`,
    `(1/2) ∑ a, |Re ⟨v | Λ_a | v⟩ - Re ⟨w | Λ_a | w⟩| ≤ ‖e^{i φ} v - w‖`. -/
private lemma euclidean_povm_tv_le_phase {α D : Type} [Fintype α] [Fintype D] [DecidableEq D]
    (Λ : POVM α D) (v w : EuclideanSpace ℂ D) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (φ : ℝ) :
    (1 / 2 : ℝ) * ∑ a : α,
      |Complex.re (quadForm v (Λ.mats a).mat) - Complex.re (quadForm w (Λ.mats a).mat)| ≤
      ‖Complex.exp (Complex.I * (φ : ℂ)) • v - w‖ := by
  let eφ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have heφ_norm : ‖eφ‖ = 1 := Complex.norm_exp_I_mul_ofReal φ
  have heφ_conj : starRingEnd ℂ eφ * eφ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, heφ_norm]
    norm_num
  let v' : EuclideanSpace ℂ D := eφ • v
  have hv'_norm : ‖v'‖ = 1 := by rw [norm_smul, heφ_norm, hv, mul_one]
  have hphase : ∀ A : Matrix D D ℂ, quadForm v' A = quadForm v A := by
    intro A
    simp only [quadForm, v', PiLp.smul_apply, smul_eq_mul, Pi.star_apply, star_mul',
      Complex.star_def, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ j : D, (starRingEnd ℂ eφ * starRingEnd ℂ (v.ofLp i)) * (A i j * (eφ * v.ofLp j))
        = ∑ j : D, (starRingEnd ℂ eφ * eφ) * (starRingEnd ℂ (v.ofLp i) * (A i j * v.ofLp j)) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : D, starRingEnd ℂ (v.ofLp i) * (A i j * v.ofLp j) := by
          simp_rw [heφ_conj, one_mul]
  let eigVal : α → D → ℝ := fun a k => (Λ.mats a).H.eigenvalues k
  let eigVec : α → D → EuclideanSpace ℂ D := fun a k => (Λ.mats a).H.eigenvectorBasis k
  have heig_nn : ∀ a k, 0 ≤ eigVal a k := fun a k =>
    (HermitianMat.zero_le_iff.mp (Λ.nonneg a)).eigenvalues_nonneg k
  let coeff : α → D → EuclideanSpace ℂ D → ℂ := fun a k u =>
    ∑ i : D, starRingEnd ℂ ((eigVec a k).ofLp i) * u.ofLp i
  have hbilin : ∀ (a : α) (u z : EuclideanSpace ℂ D),
      (∑ i : D, starRingEnd ℂ (u.ofLp i) * ((Λ.mats a).mat *ᵥ z.ofLp) i) =
      ∑ k : D, (eigVal a k : ℂ) * starRingEnd ℂ (coeff a k u) * coeff a k z := by
    intro a u z
    have hspec : (Λ.mats a).mat =
        ((Λ.mats a).H.eigenvectorUnitary : Matrix D D ℂ) *
          Matrix.diagonal (fun k => (eigVal a k : ℂ)) *
          ((Λ.mats a).H.eigenvectorUnitary : Matrix D D ℂ)ᴴ := by
      simpa [eigVal, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        (Λ.mats a).H.spectral_theorem
    have hmat_entry : ∀ i j : D,
        (Λ.mats a).mat i j =
        ∑ k : D, (eigVal a k : ℂ) * (eigVec a k).ofLp i * starRingEnd ℂ ((eigVec a k).ofLp j) := by
      intro i j
      rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Complex.star_def, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ((Λ.mats a).H.eigenvectorUnitary : Matrix D D ℂ) i k = (eigVec a k).ofLp i := by
        simp [eigVec, Matrix.IsHermitian.eigenvectorUnitary_apply]
      have h2 : ((Λ.mats a).H.eigenvectorUnitary : Matrix D D ℂ) j k = (eigVec a k).ofLp j := by
        simp [eigVec, Matrix.IsHermitian.eigenvectorUnitary_apply]
      rw [h1, h2]; ring
    simp only [Matrix.mulVec, dotProduct]
    have hL : ∑ i : D, starRingEnd ℂ (u.ofLp i) * ∑ j : D, (Λ.mats a).mat i j * z.ofLp j =
        ∑ k : D, ∑ i : D, ∑ j : D,
          (eigVal a k : ℂ) * (starRingEnd ℂ (u.ofLp i) * (eigVec a k).ofLp i) *
            (starRingEnd ℂ ((eigVec a k).ofLp j) * z.ofLp j) := by
      simp_rw [hmat_entry, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ i : D, ∑ k : D, ∑ j : D,
          (eigVal a k : ℂ) * (starRingEnd ℂ (u.ofLp i) * (eigVec a k).ofLp i) *
            (starRingEnd ℂ ((eigVec a k).ofLp j) * z.ofLp j)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
    rw [hL]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconj : starRingEnd ℂ (coeff a k u) =
        ∑ i : D, starRingEnd ℂ (u.ofLp i) * (eigVec a k).ofLp i := by
      simp only [coeff, map_sum, map_mul, ← Complex.star_def, star_star]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hconj]
    dsimp only [coeff]
    rw [Finset.mul_sum (a := (eigVal a k : ℂ)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hsum_sq : ∀ u : EuclideanSpace ℂ D,
      ∑ a : α, ∑ k : D, eigVal a k * ‖coeff a k u‖ ^ 2 = ‖u‖ ^ 2 := by
    intro u
    have hC : ((∑ a : α, ∑ k : D, eigVal a k * ‖coeff a k u‖ ^ 2 : ℝ) : ℂ) =
        ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ a : α,
          ((∑ k : D, eigVal a k * ‖coeff a k u‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : D, starRingEnd ℂ (u.ofLp i) * ((Λ.mats a).mat *ᵥ u.ofLp) i := by
        intro a
        rw [hbilin a u u, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.ofReal_mul, mul_assoc]
        congr 1
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have h1 : ∀ i : D,
          ∑ a : α, starRingEnd ℂ (u.ofLp i) * ((Λ.mats a).mat *ᵥ u.ofLp) i =
          starRingEnd ℂ (u.ofLp i) * u.ofLp i := by
        intro i
        rw [← Finset.mul_sum]
        congr 1
        have hsum_mat : (∑ a : α, (Λ.mats a).mat) = 1 := by
          rw [← HermitianMat.mat_finset_sum, Λ.normalized]; rfl
        have hmul : ∑ a : α, ((Λ.mats a).mat *ᵥ u.ofLp) i =
            ((∑ a : α, (Λ.mats a).mat) *ᵥ u.ofLp) i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
          exact Finset.sum_comm
        rw [hmul, hsum_mat, Matrix.one_mulVec]
      simp_rw [h1]
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_injective hC
  let δv : EuclideanSpace ℂ D := v' - w
  have ha_bound : ∀ a : α,
      |Complex.re (quadForm v (Λ.mats a).mat) - Complex.re (quadForm w (Λ.mats a).mat)| ≤
      ∑ k : D, eigVal a k * ‖coeff a k δv‖ * (‖coeff a k v'‖ + ‖coeff a k w‖) := by
    intro a
    rw [← hphase (Λ.mats a).mat]
    have hre_diff :
        |Complex.re (quadForm v' (Λ.mats a).mat) - Complex.re (quadForm w (Λ.mats a).mat)| ≤
        ‖quadForm v' (Λ.mats a).mat - quadForm w (Λ.mats a).mat‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have hsplit : quadForm v' (Λ.mats a).mat - quadForm w (Λ.mats a).mat =
        ∑ k : D, (eigVal a k : ℂ) *
          (starRingEnd ℂ (coeff a k δv) * coeff a k v' +
           starRingEnd ℂ (coeff a k w) * coeff a k δv) := by
      have h1 : quadForm v' (Λ.mats a).mat =
          ∑ k : D, (eigVal a k : ℂ) * starRingEnd ℂ (coeff a k v') * coeff a k v' := by
        simpa [quadForm, dotProduct, Pi.star_apply, Complex.star_def] using hbilin a v' v'
      have h2 : quadForm w (Λ.mats a).mat =
          ∑ k : D, (eigVal a k : ℂ) * starRingEnd ℂ (coeff a k w) * coeff a k w := by
        simpa [quadForm, dotProduct, Pi.star_apply, Complex.star_def] using hbilin a w w
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : coeff a k δv = coeff a k v' - coeff a k w := by
        simp only [coeff, δv, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hsub, map_sub]; ring
    calc |Complex.re (quadForm v' (Λ.mats a).mat) - Complex.re (quadForm w (Λ.mats a).mat)|
        ≤ ‖quadForm v' (Λ.mats a).mat - quadForm w (Λ.mats a).mat‖ := hre_diff
      _ ≤ ∑ k : D, ‖(eigVal a k : ℂ) *
            (starRingEnd ℂ (coeff a k δv) * coeff a k v' +
             starRingEnd ℂ (coeff a k w) * coeff a k δv)‖ := by
          rw [hsplit]; exact norm_sum_le _ _
      _ ≤ ∑ k : D, eigVal a k * ‖coeff a k δv‖ * (‖coeff a k v'‖ + ‖coeff a k w‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heig_nn a k)]
          have htri := norm_add_le (starRingEnd ℂ (coeff a k δv) * coeff a k v')
            (starRingEnd ℂ (coeff a k w) * coeff a k δv)
          simp only [norm_mul, Complex.norm_conj] at htri
          have hnn := heig_nn a k
          nlinarith only [htri, hnn]
  let fA : α × D → ℝ := fun p => Real.sqrt (eigVal p.1 p.2) * ‖coeff p.1 p.2 δv‖
  let fB1 : α × D → ℝ := fun p => Real.sqrt (eigVal p.1 p.2) * ‖coeff p.1 p.2 v'‖
  let fB2 : α × D → ℝ := fun p => Real.sqrt (eigVal p.1 p.2) * ‖coeff p.1 p.2 w‖
  have hcs1 : ∑ p : α × D, fA p * fB1 p ≤ ‖δv‖ * ‖v'‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × D)) fA fB1
    have ha_sq : ∑ p : α × D, fA p ^ 2 = ‖δv‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [fA, mul_pow, Real.sq_sqrt (heig_nn _ _)]
      exact hsum_sq δv
    have hb1_sq : ∑ p : α × D, fB1 p ^ 2 = ‖v'‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [fB1, mul_pow, Real.sq_sqrt (heig_nn _ _)]
      exact hsum_sq v'
    rw [ha_sq, hb1_sq] at hcs
    have hnn1 : 0 ≤ ‖δv‖ * ‖v'‖ := by positivity
    have hsq : (∑ p : α × D, fA p * fB1 p) ^ 2 ≤ (‖δv‖ * ‖v'‖) ^ 2 := by
      linarith only [hcs, mul_pow ‖δv‖ ‖v'‖ 2]
    nlinarith only [hsq, hnn1]
  have hcs2 : ∑ p : α × D, fA p * fB2 p ≤ ‖δv‖ * ‖w‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × D)) fA fB2
    have ha_sq : ∑ p : α × D, fA p ^ 2 = ‖δv‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [fA, mul_pow, Real.sq_sqrt (heig_nn _ _)]
      exact hsum_sq δv
    have hb2_sq : ∑ p : α × D, fB2 p ^ 2 = ‖w‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [fB2, mul_pow, Real.sq_sqrt (heig_nn _ _)]
      exact hsum_sq w
    rw [ha_sq, hb2_sq] at hcs
    have hnn2 : 0 ≤ ‖δv‖ * ‖w‖ := by positivity
    have hsq : (∑ p : α × D, fA p * fB2 p) ^ 2 ≤ (‖δv‖ * ‖w‖) ^ 2 := by
      linarith only [hcs, mul_pow ‖δv‖ ‖w‖ 2]
    nlinarith only [hsq, hnn2]
  have hsum_ab : ∑ a : α, ∑ k : D, eigVal a k * ‖coeff a k δv‖ * (‖coeff a k v'‖ + ‖coeff a k w‖) =
      (∑ p : α × D, fA p * fB1 p) + (∑ p : α × D, fA p * fB2 p) := by
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only [fA, fB1, fB2]
    have hsq : Real.sqrt (eigVal a k) * Real.sqrt (eigVal a k) = eigVal a k :=
      Real.mul_self_sqrt (heig_nn a k)
    calc eigVal a k * ‖coeff a k δv‖ * (‖coeff a k v'‖ + ‖coeff a k w‖)
        = (Real.sqrt (eigVal a k) * Real.sqrt (eigVal a k)) *
            ‖coeff a k δv‖ * (‖coeff a k v'‖ + ‖coeff a k w‖) := by rw [hsq]
      _ = Real.sqrt (eigVal a k) * ‖coeff a k δv‖ * (Real.sqrt (eigVal a k) * ‖coeff a k v'‖) +
          Real.sqrt (eigVal a k) * ‖coeff a k δv‖ * (Real.sqrt (eigVal a k) * ‖coeff a k w‖) := by ring
  have htot : ∑ a : α, |Complex.re (quadForm v (Λ.mats a).mat) - Complex.re (quadForm w (Λ.mats a).mat)| ≤
      2 * ‖δv‖ := by
    calc ∑ a : α, |Complex.re (quadForm v (Λ.mats a).mat) - Complex.re (quadForm w (Λ.mats a).mat)|
        ≤ ∑ a : α, ∑ k : D, eigVal a k * ‖coeff a k δv‖ * (‖coeff a k v'‖ + ‖coeff a k w‖) :=
          Finset.sum_le_sum fun a _ => ha_bound a
      _ = (∑ p : α × D, fA p * fB1 p) + (∑ p : α × D, fA p * fB2 p) := hsum_ab
      _ ≤ ‖δv‖ * ‖v'‖ + ‖δv‖ * ‖w‖ := add_le_add hcs1 hcs2
      _ = 2 * ‖δv‖ := by rw [hv'_norm, hw]; ring
  linarith

private lemma ket_toLp_norm_one {D : Type} [Fintype D] (ψ : Ket D) :
    ‖WithLp.toLp 2 ψ.vec‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ψ.vec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact ψ.normalized'
  nlinarith [norm_nonneg (WithLp.toLp 2 ψ.vec)]

private lemma pure_measure_eq_quadForm {α D : Type} [Fintype α] [Fintype D] [DecidableEq D]
    (Λ : POVM α D) (ψ : Ket D) (a : α) :
    (Λ.measure (MState.pure ψ) a : ℝ) = Complex.re (quadForm (WithLp.toLp 2 ψ.vec) (Λ.mats a).mat) := by
  change Complex.re ((Λ.mats a).mat * (MState.pure ψ).m).trace = _
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply,
    quadForm, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (Λ.mats a).mat i j * (ψ.vec j * starRingEnd ℂ (ψ.vec i)) =
    starRingEnd ℂ (ψ.vec i) * ((Λ.mats a).mat i j * ψ.vec j)
  ring

/-- Pure-state POVM TV bound up to global phase `φ : ℝ`. -/
theorem ketPOVM_tvDist_le_phase {α D : Type} [Fintype α] [Fintype D] [DecidableEq D]
    (Λ : POVM α D) (ψ φ : Ket D) (θ : ℝ) :
    tvDist (Λ.measure (MState.pure ψ)) (Λ.measure (MState.pure φ)) ≤
      ‖Complex.exp (Complex.I * (θ : ℂ)) • WithLp.toLp 2 ψ.vec - WithLp.toLp 2 φ.vec‖ := by
  unfold tvDist
  simp_rw [pure_measure_eq_quadForm]
  exact euclidean_povm_tv_le_phase Λ _ _ (ket_toLp_norm_one ψ) (ket_toLp_norm_one φ) θ

/-- Pure-state POVM TV bound: `TV(Λ(|ψ⟩⟨ψ|), Λ(|φ⟩⟨φ|)) ≤ ‖ψ - φ‖₂`. -/
theorem ketPOVM_tvDist_le {α D : Type} [Fintype α] [Fintype D] [DecidableEq D]
    (Λ : POVM α D) (ψ φ : Ket D) :
    tvDist (Λ.measure (MState.pure ψ)) (Λ.measure (MState.pure φ)) ≤
      ‖WithLp.toLp 2 ψ.vec - WithLp.toLp 2 φ.vec‖ := by
  simpa using ketPOVM_tvDist_le_phase Λ ψ φ 0

/-- Pure-state POVM TV bound with factor `2`: `TV(Λ(|ψ⟩⟨ψ|), Λ(|φ⟩⟨φ|)) ≤ 2 * ‖ψ - φ‖₂`. -/
theorem ketPOVM_tvDist_le_two {α D : Type} [Fintype α] [Fintype D] [DecidableEq D]
    (Λ : POVM α D) (ψ φ : Ket D) :
    tvDist (Λ.measure (MState.pure ψ)) (Λ.measure (MState.pure φ)) ≤
      2 * ‖WithLp.toLp 2 ψ.vec - WithLp.toLp 2 φ.vec‖ := by
  have h := ketPOVM_tvDist_le Λ ψ φ
  linarith [norm_nonneg (WithLp.toLp 2 ψ.vec - WithLp.toLp 2 φ.vec)]

private lemma mstate_spectral_decomp_internal {D : Type} [Fintype D] [DecidableEq D] (ρ : MState D) :
    ∃ (p : D → ℝ) (φ : D → Ket D),
      (∀ k, 0 ≤ p k) ∧
      (∑ k, p k = 1) ∧
      (ρ.m = ∑ k : D, (p k : ℂ) • (MState.pure (φ k)).m) := by
  let p : D → ℝ := ρ.M.H.eigenvalues
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k =>
    (HermitianMat.zero_le_iff.mp ρ.nonneg).eigenvalues_nonneg k
  have hphi_norm : ∀ k : D, ∑ x : D, ‖(ρ.M.H.eigenvectorBasis k).ofLp x‖ ^ 2 = 1 := by
    intro k
    have h1 := (ρ.M.H.eigenvectorBasis k).norm_sq_eq
    have hu : ‖ρ.M.H.eigenvectorBasis k‖ = 1 := ρ.M.H.eigenvectorBasis.orthonormal.1 k
    rw [hu, one_pow] at h1
    exact h1.symm
  let φ : D → Ket D := fun k => ⟨(ρ.M.H.eigenvectorBasis k).ofLp, hphi_norm k⟩
  have hdecomp : ρ.m = ∑ k : D, (p k : ℂ) • (MState.pure (φ k)).m := by
    have hspec := ρ.M.H.spectral_theorem
    set U := (ρ.M.H.eigenvectorUnitary : Matrix D D ℂ)
    have hspec' : ρ.m = U * Matrix.diagonal (fun k => (p k : ℂ)) * Uᴴ := by
      simpa [U, p, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        hspec
    rw [hspec']
    ext x y
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, MState.pure_apply, smul_eq_mul, φ, Complex.star_def]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hUx : U x k = (ρ.M.H.eigenvectorBasis k).ofLp x := by
      simp [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    have hUy : U y k = (ρ.M.H.eigenvectorBasis k).ofLp y := by
      simp [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [hUx, hUy]
    change (ρ.M.H.eigenvectorBasis k).ofLp x * (p k : ℂ) *
        starRingEnd ℂ ((ρ.M.H.eigenvectorBasis k).ofLp y) =
      (p k : ℂ) * ((ρ.M.H.eigenvectorBasis k).ofLp x *
        starRingEnd ℂ ((ρ.M.H.eigenvectorBasis k).ofLp y))
    ring
  have hp_sum : ∑ k, p k = 1 := by
    have htr := congrArg Matrix.trace hdecomp
    have hρtr : ρ.m.trace = 1 := by simp
    rw [hρtr, Matrix.trace_sum] at htr
    have htr_term : ∀ k : D, ((p k : ℂ) • (MState.pure (φ k)).m).trace = (p k : ℂ) := fun k => by
      have hpure_tr : (MState.pure (φ k)).m.trace = 1 := by simp
      rw [Matrix.trace_smul, hpure_tr, smul_eq_mul, mul_one]
    simp_rw [htr_term, ← Complex.ofReal_sum] at htr
    exact Complex.ofReal_injective htr.symm
  exact ⟨p, φ, hp_nonneg, hp_sum, hdecomp⟩

/-- General isometry-pullback POVM `V† Λ_a V` for any isometry `V : Matrix D₂ D₁ ℂ`
    (`Vᴴ * V = 1`). Unifies direct unitaries, left-ancilla (`Anc × Data`), and
    right-ancilla (`Data × Anc`) measurements (clash-free with `ADAPTGradients`). -/
def isoPullbackPOVM {α D₁ D₂ : Type} [Fintype α] [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂]
    (V : Matrix D₂ D₁ ℂ) (hV : Vᴴ * V = 1) (Λ : POVM α D₂) : POVM α D₁ :=
  let M_of : α → HermitianMat D₁ ℂ := fun a =>
    ⟨Vᴴ * (Λ.mats a).mat * V, by
      show (Vᴴ * (Λ.mats a).mat * V)ᴴ = Vᴴ * (Λ.mats a).mat * V
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (Λ.mats a).H, Matrix.mul_assoc]⟩
  { mats := M_of
    nonneg := fun a => by
      rw [HermitianMat.zero_le_iff]
      simpa [M_of, Matrix.conjTranspose_conjTranspose] using
        (HermitianMat.zero_le_iff.mp (Λ.nonneg a)).mul_mul_conjTranspose_same Vᴴ
    normalized := by
      change (∑ a : α, M_of a) = 1
      apply Subtype.ext
      change (∑ a : α, M_of a).mat = (1 : HermitianMat D₁ ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      have hsum : (∑ a : α, Vᴴ * (Λ.mats a).mat * V) = Vᴴ * (∑ a : α, (Λ.mats a).mat) * V := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
      have hnorm : (∑ a : α, (Λ.mats a).mat) = 1 := by
        simpa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using
          congrArg HermitianMat.mat Λ.normalized
      change (∑ a : α, Vᴴ * (Λ.mats a).mat * V) = 1
      rw [hsum, hnorm, Matrix.mul_one, hV] }

lemma isoPullbackPOVM_measure_eq {α D₁ D₂ : Type} [Fintype α] [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂]
    (V : Matrix D₂ D₁ ℂ) (hV : Vᴴ * V = 1) (Λ : POVM α D₂) (ρ : MState D₁) (a : α) :
    ((isoPullbackPOVM V hV Λ).measure ρ a : ℝ) =
      Complex.re ((Λ.mats a).mat * (V * ρ.m * Vᴴ)).trace := by
  change Complex.re ((Vᴴ * (Λ.mats a).mat * V) * ρ.m).trace = _
  congr 1
  calc (Vᴴ * (Λ.mats a).mat * V * ρ.m).trace
      = (Vᴴ * ((Λ.mats a).mat * V * ρ.m)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Λ.mats a).mat * V * ρ.m * Vᴴ).trace := Matrix.trace_mul_comm _ _
    _ = ((Λ.mats a).mat * (V * ρ.m * Vᴴ)).trace := by simp only [Matrix.mul_assoc]

private lemma isometry_mulVec_norm_one {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂] [DecidableEq D₁]
    (V : Matrix D₂ D₁ ℂ) (hV : Vᴴ * V = 1) (ψ : Ket D₁) :
    ‖WithLp.toLp 2 (V *ᵥ ψ.vec)‖ = 1 := by
  have hsqC : ((‖WithLp.toLp 2 (V *ᵥ ψ.vec)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    have hterm : ∀ i : D₂, ((‖(V *ᵥ ψ.vec) i‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ ((V *ᵥ ψ.vec) i) * (V *ᵥ ψ.vec) i := fun i => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    have hdot : ∑ i : D₂, starRingEnd ℂ ((V *ᵥ ψ.vec) i) * (V *ᵥ ψ.vec) i =
        ∑ j : D₁, starRingEnd ℂ (ψ.vec j) * ((Vᴴ * V) *ᵥ ψ.vec) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, map_sum, map_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ i : D₂, ∑ j : D₁, ∑ k : D₁,
              starRingEnd ℂ (V i j) * starRingEnd ℂ (ψ.vec j) * (V i k * ψ.vec k)
          = ∑ j : D₁, ∑ i : D₂, ∑ k : D₁,
              starRingEnd ℂ (V i j) * starRingEnd ℂ (ψ.vec j) * (V i k * ψ.vec k) :=
            Finset.sum_comm
        _ = ∑ j : D₁, ∑ k : D₁, ∑ i : D₂,
              starRingEnd ℂ (ψ.vec j) * (starRingEnd ℂ (V i j) * V i k * ψ.vec k) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, hV, Matrix.one_mulVec]
    have hnorm : ∑ j : D₁, starRingEnd ℂ (ψ.vec j) * ψ.vec j = 1 := by
      have ht : ∀ j : D₁, starRingEnd ℂ (ψ.vec j) * ψ.vec j = ((‖ψ.vec j‖ ^ 2 : ℝ) : ℂ) := fun j => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [ht, ← Complex.ofReal_sum, ψ.normalized', Complex.ofReal_one]
    exact hnorm
  have hsq : ‖WithLp.toLp 2 (V *ᵥ ψ.vec)‖ ^ 2 = 1 := Complex.ofReal_injective hsqC
  nlinarith [norm_nonneg (WithLp.toLp 2 (V *ᵥ ψ.vec))]

/-- **Universal mixed-state POVM TV bound for any two isometries `V₁, V₂` up to global phase `φ`:**
    If `∀ ψ : Ket D₁, ‖e^{i φ} (V₁ ψ) - V₂ ψ‖₂ ≤ η`, then for EVERY mixed state `ρ : MState D₁`,
    `tvDist ((isoPullbackPOVM V₁ hV₁ Λ).measure ρ) ((isoPullbackPOVM V₂ hV₂ Λ).measure ρ) ≤ η`. -/
theorem isoPullbackPOVM_tvDist_le_phase {α D₁ D₂ : Type} [Fintype α] [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂]
    (V₁ V₂ : Matrix D₂ D₁ ℂ) (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1)
    (Λ : POVM α D₂) (φ η : ℝ)
    (hvec : ∀ ψ : Ket D₁,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • WithLp.toLp 2 (V₁ *ᵥ ψ.vec) -
        WithLp.toLp 2 (V₂ *ᵥ ψ.vec)‖ ≤ η)
    (ρ : MState D₁) :
    tvDist ((isoPullbackPOVM V₁ hV₁ Λ).measure ρ) ((isoPullbackPOVM V₂ hV₂ Λ).measure ρ) ≤ η := by
  obtain ⟨p, ket, hp_nn, hp_sum, hdecomp⟩ := mstate_spectral_decomp_internal ρ
  have hmeas : ∀ (V : Matrix D₂ D₁ ℂ) (hV : Vᴴ * V = 1) (a : α),
      ((isoPullbackPOVM V hV Λ).measure ρ a : ℝ) =
      ∑ k : D₁, p k * Complex.re (quadForm (WithLp.toLp 2 (V *ᵥ (ket k).vec)) (Λ.mats a).mat) := by
    intro V hV a
    rw [isoPullbackPOVM_measure_eq, hdecomp, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsm : (Λ.mats a).mat * (V * ((p k : ℂ) • (MState.pure (ket k)).m) * Vᴴ) =
        (p k : ℂ) • ((Λ.mats a).mat * (V * (MState.pure (ket k)).m * Vᴴ)) := by simp
    rw [hsm, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    let ψk : EuclideanSpace ℂ D₂ := WithLp.toLp 2 (V *ᵥ (ket k).vec)
    have htr_eq : ((Λ.mats a).mat * (V * (MState.pure (ket k)).m * Vᴴ)).trace =
        quadForm ψk (Λ.mats a).mat := by
      have hpure_conj : V * (MState.pure (ket k)).m * Vᴴ =
          Matrix.of fun i j => ψk.ofLp i * starRingEnd ℂ (ψk.ofLp j) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, MState.pure_apply,
          Matrix.of_apply, ψk, Matrix.mulVec, dotProduct, Complex.star_def]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_mul]
        change V i c * ((ket k).vec c * starRingEnd ℂ ((ket k).vec b)) * starRingEnd ℂ (V j b) =
          V i c * (ket k).vec c * (starRingEnd ℂ (V j b) * starRingEnd ℂ ((ket k).vec b))
        ring
      rw [hpure_conj, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, quadForm, Matrix.mulVec,
        dotProduct, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [htr_eq]
  unfold tvDist
  calc (1 / 2 : ℝ) * ∑ a : α,
        |((isoPullbackPOVM V₁ hV₁ Λ).measure ρ a : ℝ) - ((isoPullbackPOVM V₂ hV₂ Λ).measure ρ a : ℝ)|
      ≤ ∑ k : D₁, p k * ((1 / 2 : ℝ) * ∑ a : α,
          |Complex.re (quadForm (WithLp.toLp 2 (V₁ *ᵥ (ket k).vec)) (Λ.mats a).mat) -
           Complex.re (quadForm (WithLp.toLp 2 (V₂ *ᵥ (ket k).vec)) (Λ.mats a).mat)|) := by
        have hstep : ∑ a : α,
            |((isoPullbackPOVM V₁ hV₁ Λ).measure ρ a : ℝ) -
              ((isoPullbackPOVM V₂ hV₂ Λ).measure ρ a : ℝ)| ≤
            ∑ k : D₁, p k * ∑ a : α,
              |Complex.re (quadForm (WithLp.toLp 2 (V₁ *ᵥ (ket k).vec)) (Λ.mats a).mat) -
               Complex.re (quadForm (WithLp.toLp 2 (V₂ *ᵥ (ket k).vec)) (Λ.mats a).mat)| := by
          have ha : ∀ a : α,
              |((isoPullbackPOVM V₁ hV₁ Λ).measure ρ a : ℝ) -
                ((isoPullbackPOVM V₂ hV₂ Λ).measure ρ a : ℝ)| ≤
              ∑ k : D₁, p k *
                |Complex.re (quadForm (WithLp.toLp 2 (V₁ *ᵥ (ket k).vec)) (Λ.mats a).mat) -
                 Complex.re (quadForm (WithLp.toLp 2 (V₂ *ᵥ (ket k).vec)) (Λ.mats a).mat)| := by
            intro a
            rw [hmeas V₁ hV₁ a, hmeas V₂ hV₂ a, ← Finset.sum_sub_distrib]
            calc |∑ k : D₁, (p k * Complex.re (quadForm (WithLp.toLp 2 (V₁ *ᵥ (ket k).vec)) (Λ.mats a).mat) -
                    p k * Complex.re (quadForm (WithLp.toLp 2 (V₂ *ᵥ (ket k).vec)) (Λ.mats a).mat))|
                ≤ ∑ k : D₁, |p k * Complex.re (quadForm (WithLp.toLp 2 (V₁ *ᵥ (ket k).vec)) (Λ.mats a).mat) -
                    p k * Complex.re (quadForm (WithLp.toLp 2 (V₂ *ᵥ (ket k).vec)) (Λ.mats a).mat)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ k : D₁, p k *
                    |Complex.re (quadForm (WithLp.toLp 2 (V₁ *ᵥ (ket k).vec)) (Λ.mats a).mat) -
                     Complex.re (quadForm (WithLp.toLp 2 (V₂ *ᵥ (ket k).vec)) (Λ.mats a).mat)| := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [← mul_sub, abs_mul, abs_of_nonneg (hp_nn k)]
          calc ∑ a : α, |((isoPullbackPOVM V₁ hV₁ Λ).measure ρ a : ℝ) -
                  ((isoPullbackPOVM V₂ hV₂ Λ).measure ρ a : ℝ)|
              ≤ ∑ a : α, ∑ k : D₁, p k *
                  |Complex.re (quadForm (WithLp.toLp 2 (V₁ *ᵥ (ket k).vec)) (Λ.mats a).mat) -
                   Complex.re (quadForm (WithLp.toLp 2 (V₂ *ᵥ (ket k).vec)) (Λ.mats a).mat)| :=
                Finset.sum_le_sum fun a _ => ha a
            _ = ∑ k : D₁, p k * ∑ a : α,
                  |Complex.re (quadForm (WithLp.toLp 2 (V₁ *ᵥ (ket k).vec)) (Λ.mats a).mat) -
                   Complex.re (quadForm (WithLp.toLp 2 (V₂ *ᵥ (ket k).vec)) (Λ.mats a).mat)| := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        calc (1 / 2 : ℝ) * ∑ a : α,
              |((isoPullbackPOVM V₁ hV₁ Λ).measure ρ a : ℝ) -
                ((isoPullbackPOVM V₂ hV₂ Λ).measure ρ a : ℝ)|
            ≤ (1 / 2 : ℝ) * ∑ k : D₁, p k * ∑ a : α,
                |Complex.re (quadForm (WithLp.toLp 2 (V₁ *ᵥ (ket k).vec)) (Λ.mats a).mat) -
                 Complex.re (quadForm (WithLp.toLp 2 (V₂ *ᵥ (ket k).vec)) (Λ.mats a).mat)| :=
              mul_le_mul_of_nonneg_left hstep (by norm_num)
          _ = ∑ k : D₁, p k * ((1 / 2 : ℝ) * ∑ a : α,
                |Complex.re (quadForm (WithLp.toLp 2 (V₁ *ᵥ (ket k).vec)) (Λ.mats a).mat) -
                 Complex.re (quadForm (WithLp.toLp 2 (V₂ *ᵥ (ket k).vec)) (Λ.mats a).mat)|) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k : D₁, p k * η := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hp_nn k)
        exact (euclidean_povm_tv_le_phase Λ _ _ (isometry_mulVec_norm_one V₁ hV₁ (ket k))
          (isometry_mulVec_norm_one V₂ hV₂ (ket k)) φ).trans (hvec (ket k))
    _ = η := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Universal mixed-state POVM TV bound for any two isometries `V₁, V₂` (phase `0`). -/
theorem isoPullbackPOVM_tvDist_le {α D₁ D₂ : Type} [Fintype α] [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂]
    (V₁ V₂ : Matrix D₂ D₁ ℂ) (hV₁ : V₁ᴴ * V₁ = 1) (hV₂ : V₂ᴴ * V₂ = 1)
    (Λ : POVM α D₂) (η : ℝ)
    (hvec : ∀ ψ : Ket D₁, ‖WithLp.toLp 2 (V₁ *ᵥ ψ.vec) - WithLp.toLp 2 (V₂ *ᵥ ψ.vec)‖ ≤ η)
    (ρ : MState D₁) :
    tvDist ((isoPullbackPOVM V₁ hV₁ Λ).measure ρ) ((isoPullbackPOVM V₂ hV₂ Λ).measure ρ) ≤ η :=
  isoPullbackPOVM_tvDist_le_phase V₁ V₂ hV₁ hV₂ Λ 0 η (by simpa using hvec) ρ

/-! ### Left-Ancilla Unitary POVM (`Anc × Data`, `|ψ₀⟩_Anc ⊗ ρ`) -/

/-- Tensor-product ket `|ψ₀⟩_Anc ⊗ |ψ⟩_Data` on `Anc × Data`. -/
def ketProdLeft {Anc Data : Type} [Fintype Anc] [Fintype Data]
    (ψ₀ : Ket Anc) (ψ : Ket Data) : Ket (Anc × Data) where
  vec p := ψ₀.vec p.1 * ψ.vec p.2
  normalized' := by
    rw [Fintype.sum_prod_type]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ψ.normalized', mul_one]
    exact ψ₀.normalized'

/-- Ancilla-preparation isometry `|ψ₀⟩_Anc ⊗ I_Data : Data → Anc × Data`. -/
def ancillaLeftEmbed {Anc Data : Type} [Fintype Anc] [DecidableEq Data] (ψ₀ : Ket Anc) :
    Matrix (Anc × Data) Data ℂ :=
  Matrix.of fun p y => if p.2 = y then ψ₀.vec p.1 else 0

lemma ancillaLeftEmbed_isometry {Anc Data : Type} [Fintype Anc] [Fintype Data] [DecidableEq Data]
    (ψ₀ : Ket Anc) :
    (ancillaLeftEmbed (Data := Data) ψ₀)ᴴ * ancillaLeftEmbed (Data := Data) ψ₀ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ancillaLeftEmbed, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hinner : ∀ a : Anc,
        ∑ z : Data, (if z = x then star (ψ₀.vec a) else 0) * (if z = x then ψ₀.vec a else 0) =
        ((‖ψ₀.vec a‖ ^ 2 : ℝ) : ℂ) := fun a => by
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro z _ hz; simp [hz]
      · simp
    simp_rw [apply_ite star, star_zero, hinner, ← Complex.ofReal_sum, ψ₀.normalized', Complex.ofReal_one]
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hzx : z = x
    · subst hzx; simp [hxy]
    · simp [hzx]

lemma ancillaLeftEmbed_mulVec {Anc Data : Type} [Fintype Anc] [Fintype Data] [DecidableEq Data]
    (ψ₀ : Ket Anc) (ψ : Ket Data) :
    ancillaLeftEmbed ψ₀ *ᵥ ψ.vec = (ketProdLeft ψ₀ ψ).vec := by
  funext ⟨a, x⟩
  simp only [Matrix.mulVec, dotProduct, ancillaLeftEmbed, Matrix.of_apply, ketProdLeft]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

private def ancillaLeftIso {Anc Data : Type} [Fintype Anc] [Fintype Data] [DecidableEq Data]
    (U : Matrix (Anc × Data) (Anc × Data) ℂ) (ψ₀ : Ket Anc) : Matrix (Anc × Data) Data ℂ :=
  U * ancillaLeftEmbed (Data := Data) ψ₀

private lemma ancillaLeftIso_mulVec {Anc Data : Type} [Fintype Anc] [Fintype Data] [DecidableEq Data]
    (U : Matrix (Anc × Data) (Anc × Data) ℂ) (ψ₀ : Ket Anc) (ψ : Ket Data) :
    ancillaLeftIso U ψ₀ *ᵥ ψ.vec = U *ᵥ (ketProdLeft ψ₀ ψ).vec := by
  unfold ancillaLeftIso
  rw [← Matrix.mulVec_mulVec, ancillaLeftEmbed_mulVec]

private lemma ancillaLeftIso_isometry {Anc Data : Type} [Fintype Anc] [DecidableEq Anc]
    [Fintype Data] [DecidableEq Data]
    (U : Matrix (Anc × Data) (Anc × Data) ℂ) (hU : U ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (ψ₀ : Ket Anc) :
    (ancillaLeftIso U ψ₀)ᴴ * ancillaLeftIso U ψ₀ = 1 := by
  let K₀ : Matrix (Anc × Data) Data ℂ := ancillaLeftEmbed (Data := Data) ψ₀
  have hK₀ : K₀ᴴ * K₀ = 1 := ancillaLeftEmbed_isometry ψ₀
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  change (U * K₀)ᴴ * (U * K₀) = 1
  calc (U * K₀)ᴴ * (U * K₀)
      = (K₀ᴴ * Uᴴ) * (U * K₀) := by rw [Matrix.conjTranspose_mul]
    _ = K₀ᴴ * (Uᴴ * U) * K₀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hUU, Matrix.mul_one, hK₀]

/-- POVM on `Data` obtained by preparing ancilla `|ψ₀⟩_Anc`, evolving `|ψ₀⟩⟨ψ₀| ⊗ ρ` by
    unitary `U ∈ U(Anc × Data)`, and measuring `Λ : POVM α (Anc × Data)`. -/
def ancillaUnitaryPOVM {α Anc Data : Type} [Fintype α] [Fintype Anc] [DecidableEq Anc]
    [Fintype Data] [DecidableEq Data]
    (U : Matrix (Anc × Data) (Anc × Data) ℂ) (hU : U ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM α (Anc × Data)) : POVM α Data :=
  isoPullbackPOVM (ancillaLeftIso U ψ₀) (ancillaLeftIso_isometry U hU ψ₀) Λ

lemma ancillaUnitaryPOVM_measure_eq {α Anc Data : Type} [Fintype α] [Fintype Anc] [DecidableEq Anc]
    [Fintype Data] [DecidableEq Data]
    (U : Matrix (Anc × Data) (Anc × Data) ℂ) (hU : U ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM α (Anc × Data)) (ρ : MState Data) (a : α) :
    ((ancillaUnitaryPOVM U hU ψ₀ Λ).measure ρ a : ℝ) =
      Complex.re ((Λ.mats a).mat * (U * (MState.pure ψ₀ ⊗ᴹ ρ).m * Uᴴ)).trace := by
  rw [ancillaUnitaryPOVM, isoPullbackPOVM_measure_eq]
  congr 3
  let K₀ : Matrix (Anc × Data) Data ℂ := ancillaLeftEmbed (Data := Data) ψ₀
  have hK : K₀ * ρ.m * K₀ᴴ = (MState.pure ψ₀ ⊗ᴹ ρ).m := by
    ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K₀, ancillaLeftEmbed, Matrix.of_apply]
    rw [Finset.sum_eq_single x₂]
    · rw [Finset.sum_eq_single x₁]
      · simp only [↓reduceIte]
        change (ψ₀.vec a₁ * ρ.m x₁ x₂) * star (ψ₀.vec a₂) =
          (ψ₀.vec a₁ * star (ψ₀.vec a₂)) * ρ.m x₁ x₂
        ring
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  change (U * K₀) * ρ.m * (U * K₀)ᴴ = U * (MState.pure ψ₀ ⊗ᴹ ρ).m * Uᴴ
  rw [Matrix.conjTranspose_mul, ← hK]
  simp only [Matrix.mul_assoc]

/-- **Uniform Born-rule TV bound from vector error on `|ψ₀⟩_Anc ⊗ |ψ⟩_Data` (`≤ η`):**
    If `∀ ψ : Ket Data, ‖(U₁ - U₂) (|ψ₀⟩ ⊗ |ψ⟩)‖₂ ≤ η`, then for EVERY mixed state `ρ : MState Data`,
    `tvDist ((ancillaUnitaryPOVM U₁ hU₁ ψ₀ Λ).measure ρ) ((ancillaUnitaryPOVM U₂ hU₂ ψ₀ Λ).measure ρ) ≤ η`. -/
theorem unitaryPOVM_tvDist_le {α Anc Data : Type} [Fintype α] [Fintype Anc] [DecidableEq Anc]
    [Fintype Data] [DecidableEq Data]
    (U₁ U₂ : Matrix (Anc × Data) (Anc × Data) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM α (Anc × Data)) (η : ℝ)
    (hvec : ∀ ψ : Ket Data,
      ‖WithLp.toLp 2 ((U₁ - U₂) *ᵥ (ketProdLeft ψ₀ ψ).vec)‖ ≤ η)
    (ρ : MState Data) :
    tvDist ((ancillaUnitaryPOVM U₁ hU₁ ψ₀ Λ).measure ρ)
           ((ancillaUnitaryPOVM U₂ hU₂ ψ₀ Λ).measure ρ) ≤ η := by
  refine isoPullbackPOVM_tvDist_le _ _ _ _ Λ η (fun ψ => ?_) ρ
  have heq : WithLp.toLp 2 (ancillaLeftIso U₁ ψ₀ *ᵥ ψ.vec) -
      WithLp.toLp 2 (ancillaLeftIso U₂ ψ₀ *ᵥ ψ.vec) =
      WithLp.toLp 2 ((U₁ - U₂) *ᵥ (ketProdLeft ψ₀ ψ).vec) := by
    rw [ancillaLeftIso_mulVec, ancillaLeftIso_mulVec]
    ext p
    simp [Matrix.sub_mulVec]
  rw [heq]
  exact hvec ψ

/-- Factor-2 corollary matching `TV ≤ 2 * η`. -/
theorem unitaryPOVM_tvDist_le_two {α Anc Data : Type} [Fintype α] [Fintype Anc] [DecidableEq Anc]
    [Fintype Data] [DecidableEq Data]
    (U₁ U₂ : Matrix (Anc × Data) (Anc × Data) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM α (Anc × Data)) (η : ℝ)
    (hη : 0 ≤ η)
    (hvec : ∀ ψ : Ket Data,
      ‖WithLp.toLp 2 ((U₁ - U₂) *ᵥ (ketProdLeft ψ₀ ψ).vec)‖ ≤ η)
    (ρ : MState Data) :
    tvDist ((ancillaUnitaryPOVM U₁ hU₁ ψ₀ Λ).measure ρ)
           ((ancillaUnitaryPOVM U₂ hU₂ ψ₀ Λ).measure ρ) ≤ 2 * η := by
  linarith [unitaryPOVM_tvDist_le U₁ U₂ hU₁ hU₂ ψ₀ Λ η hvec ρ]

open scoped Matrix.Norms.L2Operator in
/-- **Uniform Born-rule TV bound from operator norm up to global phase `φ` (`Anc × Data`):**
    `∀ ρ : MState Data, TV ≤ ‖e^{i φ} U₁ - U₂‖`. -/
theorem unitaryPOVM_tvDist_le_opNorm_phase {α Anc Data : Type} [Fintype α] [Fintype Anc]
    [DecidableEq Anc] [Fintype Data] [DecidableEq Data]
    (U₁ U₂ : Matrix (Anc × Data) (Anc × Data) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM α (Anc × Data)) (φ : ℝ) (ρ : MState Data) :
    tvDist ((ancillaUnitaryPOVM U₁ hU₁ ψ₀ Λ).measure ρ)
           ((ancillaUnitaryPOVM U₂ hU₂ ψ₀ Λ).measure ρ) ≤
      ‖Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂‖ := by
  refine isoPullbackPOVM_tvDist_le_phase _ _ _ _ Λ φ _ (fun ψ => ?_) ρ
  let x : EuclideanSpace ℂ (Anc × Data) := WithLp.toLp 2 (ketProdLeft ψ₀ ψ).vec
  have hx : ‖x‖ = 1 := ket_toLp_norm_one (ketProdLeft ψ₀ ψ)
  have heq : Complex.exp (Complex.I * (φ : ℂ)) • WithLp.toLp 2 (ancillaLeftIso U₁ ψ₀ *ᵥ ψ.vec) -
      WithLp.toLp 2 (ancillaLeftIso U₂ ψ₀ *ᵥ ψ.vec) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂) x := by
    rw [ancillaLeftIso_mulVec, ancillaLeftIso_mulVec]
    ext p
    simp [x]
  rw [heq]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂) x‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂)‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ x
    _ = ‖Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, hx, mul_one]

open scoped Matrix.Norms.L2Operator in
/-- Uniform Born-rule TV bound from operator norm (`≤ ‖U₁ - U₂‖`, `Anc × Data`). -/
theorem unitaryPOVM_tvDist_le_opNorm {α Anc Data : Type} [Fintype α] [Fintype Anc] [DecidableEq Anc]
    [Fintype Data] [DecidableEq Data]
    (U₁ U₂ : Matrix (Anc × Data) (Anc × Data) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM α (Anc × Data)) (ρ : MState Data) :
    tvDist ((ancillaUnitaryPOVM U₁ hU₁ ψ₀ Λ).measure ρ)
           ((ancillaUnitaryPOVM U₂ hU₂ ψ₀ Λ).measure ρ) ≤ ‖U₁ - U₂‖ := by
  simpa using unitaryPOVM_tvDist_le_opNorm_phase U₁ U₂ hU₁ hU₂ ψ₀ Λ 0 ρ

open scoped Matrix.Norms.L2Operator in
/-- Factor-2 operator-norm corollary (`≤ 2 * ‖U₁ - U₂‖`, `Anc × Data`). -/
theorem unitaryPOVM_tvDist_le_opNorm_two {α Anc Data : Type} [Fintype α] [Fintype Anc]
    [DecidableEq Anc] [Fintype Data] [DecidableEq Data]
    (U₁ U₂ : Matrix (Anc × Data) (Anc × Data) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Anc × Data) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM α (Anc × Data)) (ρ : MState Data) :
    tvDist ((ancillaUnitaryPOVM U₁ hU₁ ψ₀ Λ).measure ρ)
           ((ancillaUnitaryPOVM U₂ hU₂ ψ₀ Λ).measure ρ) ≤ 2 * ‖U₁ - U₂‖ := by
  linarith [unitaryPOVM_tvDist_le_opNorm U₁ U₂ hU₁ hU₂ ψ₀ Λ ρ, norm_nonneg (U₁ - U₂)]

/-! ### Right-Ancilla Unitary POVM (`Data × Anc`, `ρ ⊗ |ψ₀⟩_Anc`) -/

/-- Tensor-product ket `|ψ⟩_Data ⊗ |ψ₀⟩_Anc` on `Data × Anc`. -/
def ketProdRight {Data Anc : Type} [Fintype Data] [Fintype Anc]
    (ψ : Ket Data) (ψ₀ : Ket Anc) : Ket (Data × Anc) where
  vec p := ψ.vec p.1 * ψ₀.vec p.2
  normalized' := by
    rw [Fintype.sum_prod_type]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ψ₀.normalized', mul_one]
    exact ψ.normalized'

/-- Right-ancilla preparation isometry `I_Data ⊗ |ψ₀⟩_Anc : Data → Data × Anc`. -/
def ancillaRightEmbed {Data Anc : Type} [DecidableEq Data] [Fintype Anc] (ψ₀ : Ket Anc) :
    Matrix (Data × Anc) Data ℂ :=
  Matrix.of fun p y => if p.1 = y then ψ₀.vec p.2 else 0

lemma ancillaRightEmbed_isometry {Data Anc : Type} [Fintype Data] [DecidableEq Data] [Fintype Anc]
    (ψ₀ : Ket Anc) :
    (ancillaRightEmbed (Data := Data) ψ₀)ᴴ * ancillaRightEmbed (Data := Data) ψ₀ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ancillaRightEmbed, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      have hterm : ∀ a : Anc, star (ψ₀.vec a) * ψ₀.vec a = ((‖ψ₀.vec a‖ ^ 2 : ℝ) : ℂ) := fun a => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum, ψ₀.normalized', Complex.ofReal_one]
    · intro z _ hz; simp [hz]
    · simp
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases hzx : z = x
    · subst hzx; simp [hxy]
    · simp [hzx]

lemma ancillaRightEmbed_mulVec {Data Anc : Type} [Fintype Data] [DecidableEq Data] [Fintype Anc]
    (ψ₀ : Ket Anc) (ψ : Ket Data) :
    ancillaRightEmbed ψ₀ *ᵥ ψ.vec = (ketProdRight ψ ψ₀).vec := by
  funext ⟨x, a⟩
  simp only [Matrix.mulVec, dotProduct, ancillaRightEmbed, Matrix.of_apply, ketProdRight]
  rw [Finset.sum_eq_single x]
  · simp [mul_comm]
  · intro y _ hy; simp [Ne.symm hy]
  · simp

private def ancillaRightIso {Data Anc : Type} [Fintype Data] [DecidableEq Data] [Fintype Anc]
    (U : Matrix (Data × Anc) (Data × Anc) ℂ) (ψ₀ : Ket Anc) : Matrix (Data × Anc) Data ℂ :=
  U * ancillaRightEmbed (Data := Data) ψ₀

private lemma ancillaRightIso_mulVec {Data Anc : Type} [Fintype Data] [DecidableEq Data]
    [Fintype Anc] (U : Matrix (Data × Anc) (Data × Anc) ℂ) (ψ₀ : Ket Anc) (ψ : Ket Data) :
    ancillaRightIso U ψ₀ *ᵥ ψ.vec = U *ᵥ (ketProdRight ψ ψ₀).vec := by
  unfold ancillaRightIso
  rw [← Matrix.mulVec_mulVec, ancillaRightEmbed_mulVec]

private lemma ancillaRightIso_isometry {Data Anc : Type} [Fintype Data]
    [DecidableEq Data] [Fintype Anc] [DecidableEq Anc]
    (U : Matrix (Data × Anc) (Data × Anc) ℂ) (hU : U ∈ Matrix.unitaryGroup (Data × Anc) ℂ)
    (ψ₀ : Ket Anc) :
    (ancillaRightIso U ψ₀)ᴴ * ancillaRightIso U ψ₀ = 1 := by
  let K₀ : Matrix (Data × Anc) Data ℂ := ancillaRightEmbed (Data := Data) ψ₀
  have hK₀ : K₀ᴴ * K₀ = 1 := ancillaRightEmbed_isometry ψ₀
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  change (U * K₀)ᴴ * (U * K₀) = 1
  calc (U * K₀)ᴴ * (U * K₀)
      = (K₀ᴴ * Uᴴ) * (U * K₀) := by rw [Matrix.conjTranspose_mul]
    _ = K₀ᴴ * (Uᴴ * U) * K₀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hUU, Matrix.mul_one, hK₀]

/-- Right-ancilla unitary POVM on `Data` (`ρ ⊗ |ψ₀⟩⟨ψ₀|` evolved by `U ∈ U(Data × Anc)`).
    Matches `WUP.GeneralTomography.ancillaUnitaryPullbackPOVM`. -/
def ancillaRightUnitaryPOVM {α Data Anc : Type} [Fintype α] [Fintype Data] [DecidableEq Data]
    [Fintype Anc] [DecidableEq Anc]
    (U : Matrix (Data × Anc) (Data × Anc) ℂ) (hU : U ∈ Matrix.unitaryGroup (Data × Anc) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM α (Data × Anc)) : POVM α Data :=
  isoPullbackPOVM (ancillaRightIso U ψ₀) (ancillaRightIso_isometry U hU ψ₀) Λ

lemma ancillaRightUnitaryPOVM_measure_eq {α Data Anc : Type} [Fintype α] [Fintype Data]
    [DecidableEq Data] [Fintype Anc] [DecidableEq Anc]
    (U : Matrix (Data × Anc) (Data × Anc) ℂ) (hU : U ∈ Matrix.unitaryGroup (Data × Anc) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM α (Data × Anc)) (ρ : MState Data) (a : α) :
    ((ancillaRightUnitaryPOVM U hU ψ₀ Λ).measure ρ a : ℝ) =
      Complex.re ((Λ.mats a).mat * (U * (ρ ⊗ᴹ MState.pure ψ₀).m * Uᴴ)).trace := by
  rw [ancillaRightUnitaryPOVM, isoPullbackPOVM_measure_eq]
  congr 3
  let K₀ : Matrix (Data × Anc) Data ℂ := ancillaRightEmbed (Data := Data) ψ₀
  have hK : K₀ * ρ.m * K₀ᴴ = (ρ ⊗ᴹ MState.pure ψ₀).m := by
    ext ⟨x₁, a₁⟩ ⟨x₂, a₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K₀, ancillaRightEmbed, Matrix.of_apply]
    rw [Finset.sum_eq_single x₂]
    · rw [Finset.sum_eq_single x₁]
      · simp only [↓reduceIte]
        change (ψ₀.vec a₁ * ρ.m x₁ x₂) * star (ψ₀.vec a₂) =
          ρ.m x₁ x₂ * (ψ₀.vec a₁ * star (ψ₀.vec a₂))
        ring
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  change (U * K₀) * ρ.m * (U * K₀)ᴴ = U * (ρ ⊗ᴹ MState.pure ψ₀).m * Uᴴ
  rw [Matrix.conjTranspose_mul, ← hK]
  simp only [Matrix.mul_assoc]

theorem unitaryRightPOVM_tvDist_le {α Data Anc : Type} [Fintype α] [Fintype Data] [DecidableEq Data]
    [Fintype Anc] [DecidableEq Anc]
    (U₁ U₂ : Matrix (Data × Anc) (Data × Anc) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Data × Anc) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Data × Anc) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM α (Data × Anc)) (η : ℝ)
    (hvec : ∀ ψ : Ket Data,
      ‖WithLp.toLp 2 ((U₁ - U₂) *ᵥ (ketProdRight ψ ψ₀).vec)‖ ≤ η)
    (ρ : MState Data) :
    tvDist ((ancillaRightUnitaryPOVM U₁ hU₁ ψ₀ Λ).measure ρ)
           ((ancillaRightUnitaryPOVM U₂ hU₂ ψ₀ Λ).measure ρ) ≤ η := by
  refine isoPullbackPOVM_tvDist_le _ _ _ _ Λ η (fun ψ => ?_) ρ
  have heq : WithLp.toLp 2 (ancillaRightIso U₁ ψ₀ *ᵥ ψ.vec) -
      WithLp.toLp 2 (ancillaRightIso U₂ ψ₀ *ᵥ ψ.vec) =
      WithLp.toLp 2 ((U₁ - U₂) *ᵥ (ketProdRight ψ ψ₀).vec) := by
    rw [ancillaRightIso_mulVec, ancillaRightIso_mulVec]
    ext p
    simp [Matrix.sub_mulVec]
  rw [heq]
  exact hvec ψ

open scoped Matrix.Norms.L2Operator in
theorem unitaryRightPOVM_tvDist_le_opNorm_phase {α Data Anc : Type} [Fintype α] [Fintype Data]
    [DecidableEq Data] [Fintype Anc] [DecidableEq Anc]
    (U₁ U₂ : Matrix (Data × Anc) (Data × Anc) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Data × Anc) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Data × Anc) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM α (Data × Anc)) (φ : ℝ) (ρ : MState Data) :
    tvDist ((ancillaRightUnitaryPOVM U₁ hU₁ ψ₀ Λ).measure ρ)
           ((ancillaRightUnitaryPOVM U₂ hU₂ ψ₀ Λ).measure ρ) ≤
      ‖Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂‖ := by
  refine isoPullbackPOVM_tvDist_le_phase _ _ _ _ Λ φ _ (fun ψ => ?_) ρ
  let x : EuclideanSpace ℂ (Data × Anc) := WithLp.toLp 2 (ketProdRight ψ ψ₀).vec
  have hx : ‖x‖ = 1 := ket_toLp_norm_one (ketProdRight ψ ψ₀)
  have heq : Complex.exp (Complex.I * (φ : ℂ)) • WithLp.toLp 2 (ancillaRightIso U₁ ψ₀ *ᵥ ψ.vec) -
      WithLp.toLp 2 (ancillaRightIso U₂ ψ₀ *ᵥ ψ.vec) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂) x := by
    rw [ancillaRightIso_mulVec, ancillaRightIso_mulVec]
    ext p
    simp [x]
  rw [heq]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂) x‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂)‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ x
    _ = ‖Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, hx, mul_one]

open scoped Matrix.Norms.L2Operator in
theorem unitaryRightPOVM_tvDist_le_opNorm {α Data Anc : Type} [Fintype α] [Fintype Data]
    [DecidableEq Data] [Fintype Anc] [DecidableEq Anc]
    (U₁ U₂ : Matrix (Data × Anc) (Data × Anc) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Data × Anc) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Data × Anc) ℂ)
    (ψ₀ : Ket Anc) (Λ : POVM α (Data × Anc)) (ρ : MState Data) :
    tvDist ((ancillaRightUnitaryPOVM U₁ hU₁ ψ₀ Λ).measure ρ)
           ((ancillaRightUnitaryPOVM U₂ hU₂ ψ₀ Λ).measure ρ) ≤ ‖U₁ - U₂‖ := by
  simpa using unitaryRightPOVM_tvDist_le_opNorm_phase U₁ U₂ hU₁ hU₂ ψ₀ Λ 0 ρ

/-! ### Direct Unitary POVM (No Ancilla) & Standard Computational Basis -/

/-- Direct unitary-rotated POVM `U† Λ_a U` on `Data`. -/
def directUnitaryPOVM {α Data : Type} [Fintype α] [Fintype Data] [DecidableEq Data]
    (U : Matrix Data Data ℂ) (hU : U ∈ Matrix.unitaryGroup Data ℂ) (Λ : POVM α Data) :
    POVM α Data :=
  isoPullbackPOVM U ((Matrix.mem_unitaryGroup_iff').mp hU) Λ

lemma directUnitaryPOVM_measure_eq {α Data : Type} [Fintype α] [Fintype Data] [DecidableEq Data]
    (U : Matrix Data Data ℂ) (hU : U ∈ Matrix.unitaryGroup Data ℂ) (Λ : POVM α Data)
    (ρ : MState Data) (a : α) :
    ((directUnitaryPOVM U hU Λ).measure ρ a : ℝ) =
      Complex.re ((Λ.mats a).mat * (U * ρ.m * Uᴴ)).trace :=
  isoPullbackPOVM_measure_eq U _ Λ ρ a

theorem directUnitaryPOVM_tvDist_le {α Data : Type} [Fintype α] [Fintype Data] [DecidableEq Data]
    (U₁ U₂ : Matrix Data Data ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup Data ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup Data ℂ)
    (Λ : POVM α Data) (η : ℝ)
    (hvec : ∀ ψ : Ket Data, ‖WithLp.toLp 2 ((U₁ - U₂) *ᵥ ψ.vec)‖ ≤ η) (ρ : MState Data) :
    tvDist ((directUnitaryPOVM U₁ hU₁ Λ).measure ρ)
           ((directUnitaryPOVM U₂ hU₂ Λ).measure ρ) ≤ η := by
  refine isoPullbackPOVM_tvDist_le U₁ U₂ _ _ Λ η (fun ψ => ?_) ρ
  have heq : WithLp.toLp 2 (U₁ *ᵥ ψ.vec) - WithLp.toLp 2 (U₂ *ᵥ ψ.vec) =
      WithLp.toLp 2 ((U₁ - U₂) *ᵥ ψ.vec) := by
    ext p; simp [Matrix.sub_mulVec]
  rw [heq]
  exact hvec ψ

open scoped Matrix.Norms.L2Operator in
theorem directUnitaryPOVM_tvDist_le_opNorm_phase {α Data : Type} [Fintype α] [Fintype Data]
    [DecidableEq Data]
    (U₁ U₂ : Matrix Data Data ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup Data ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup Data ℂ)
    (Λ : POVM α Data) (φ : ℝ) (ρ : MState Data) :
    tvDist ((directUnitaryPOVM U₁ hU₁ Λ).measure ρ)
           ((directUnitaryPOVM U₂ hU₂ Λ).measure ρ) ≤
      ‖Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂‖ := by
  refine isoPullbackPOVM_tvDist_le_phase U₁ U₂ _ _ Λ φ _ (fun ψ => ?_) ρ
  let x : EuclideanSpace ℂ Data := WithLp.toLp 2 ψ.vec
  have hx : ‖x‖ = 1 := ket_toLp_norm_one ψ
  have heq : Complex.exp (Complex.I * (φ : ℂ)) • WithLp.toLp 2 (U₁ *ᵥ ψ.vec) -
      WithLp.toLp 2 (U₂ *ᵥ ψ.vec) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂) x := by
    ext p
    simp [x]
  rw [heq]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂) x‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂)‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ x
    _ = ‖Complex.exp (Complex.I * (φ : ℂ)) • U₁ - U₂‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, hx, mul_one]

open scoped Matrix.Norms.L2Operator in
theorem directUnitaryPOVM_tvDist_le_opNorm {α Data : Type} [Fintype α] [Fintype Data]
    [DecidableEq Data]
    (U₁ U₂ : Matrix Data Data ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup Data ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup Data ℂ)
    (Λ : POVM α Data) (ρ : MState Data) :
    tvDist ((directUnitaryPOVM U₁ hU₁ Λ).measure ρ)
           ((directUnitaryPOVM U₂ hU₂ Λ).measure ρ) ≤ ‖U₁ - U₂‖ := by
  simpa using directUnitaryPOVM_tvDist_le_opNorm_phase U₁ U₂ hU₁ hU₂ Λ 0 ρ

/-- Standard computational-basis ket `|x₀⟩` on `D` (clash-free with `WUP.ADAPTGradients.basisKet`). -/
def stdBasisKet (D : Type) [Fintype D] [DecidableEq D] (x₀ : D) : Ket D where
  vec x := if x = x₀ then 1 else 0
  normalized' := by
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro x _ hx; simp [hx]
    · simp

@[simp]
lemma stdBasisKet_apply (D : Type) [Fintype D] [DecidableEq D] (x₀ x : D) :
    stdBasisKet D x₀ x = if x = x₀ then 1 else 0 := rfl

/-- Standard computational-basis projective POVM `{|x⟩⟨x|}` on `D`
    (clash-free with `WUP.LowerBounds.compBasisPOVM`). -/
def stdBasisPOVM (D : Type) [Fintype D] [DecidableEq D] : POVM D D where
  mats x := (MState.pure (stdBasisKet D x)).M
  nonneg x := (MState.pure (stdBasisKet D x)).nonneg
  normalized := by
    apply Subtype.ext
    change (∑ x : D, (MState.pure (stdBasisKet D x)).M).mat = (1 : HermitianMat D ℂ).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext i j
    simp only [Matrix.sum_apply, MState.mat_M, MState.pure_apply, stdBasisKet_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hix : i = x
      · subst hix; simp [Ne.symm hij]
      · simp [hix]

lemma stdBasisPOVM_measure_pure {D : Type} [Fintype D] [DecidableEq D] (ψ : Ket D) (x : D) :
    ((stdBasisPOVM D).measure (MState.pure ψ) x : ℝ) = ‖ψ.vec x‖ ^ 2 := by
  rw [pure_measure_eq_quadForm]
  simp only [quadForm, stdBasisPOVM, MState.mat_M, Matrix.mulVec, dotProduct,
    MState.pure_apply, stdBasisKet_apply, Pi.star_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, map_one, one_mul]
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    · intro j _ hj; simp [hj]
    · simp
  · intro i _ hi
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    simp [hi]
  · simp

end UnitaryPOVMPerturbation

end WUP.Foundations
