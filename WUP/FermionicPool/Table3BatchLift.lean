import WUP.FermionicPool.Table3Rows12Core

/-! Raising the batch cap only changes the proof attached to each measurement.
The execution tree, classical controller, and all pathwise costs stay fixed. -/
noncomputable section
namespace WUP.FermionicPool
open BigOperators Matrix WUP.Foundations
open scoped Classical ComplexOrder Kronecker HermitianMat RealInnerProductSpace
open CostedBatchProtocol RealizedProtocol
set_option maxHeartbeats 2000000

def liftCostedBatch {d Out : Type} [Fintype d] [DecidableEq d] {B₁ B₂ : ℕ}
    (hle : B₁ ≤ B₂) : CostedBatchProtocol d Out B₁ → CostedBatchProtocol d Out B₂
  | .halt out b q => .halt out b q
  | .step k hk m hm Λ g o b q next =>
      .step k (hk.trans hle) m hm Λ g o b q (fun y => liftCostedBatch hle (next y))

private lemma liftCostedBatch_resources {d Out : Type} [Fintype d] [DecidableEq d] {B₁ B₂ : ℕ}
    (hle : B₁ ≤ B₂) (P : CostedBatchProtocol d Out B₁) (τ : (liftCostedBatch hle P).Transcript) :
    ∃ τ₀ : P.Transcript,
      CostedBatchProtocol.transcriptCopies τ = CostedBatchProtocol.transcriptCopies τ₀ ∧
      CostedBatchProtocol.transcriptPeakQubits τ = CostedBatchProtocol.transcriptPeakQubits τ₀ ∧
      CostedBatchProtocol.transcriptOracleCalls τ = CostedBatchProtocol.transcriptOracleCalls τ₀ ∧
      CostedBatchProtocol.transcriptGates τ = CostedBatchProtocol.transcriptGates τ₀ ∧
      CostedBatchProtocol.transcriptBitOps τ = CostedBatchProtocol.transcriptBitOps τ₀ := by
  induction P with
  | halt out b q =>
      exact ⟨PUnit.unit, rfl, rfl, rfl, rfl, rfl⟩
  | step k hk m hm Λ g o b q next ih =>
      rcases τ with ⟨y, t⟩
      obtain ⟨t₀, hc, hq, ho, hg, hb⟩ := ih y t
      exact ⟨⟨y, t₀⟩, by change k + CostedBatchProtocol.transcriptCopies t = k + CostedBatchProtocol.transcriptCopies t₀; rw [hc],
        congrArg (max q) hq, congrArg (o + ·) ho, congrArg (g + ·) hg, congrArg (b + ·) hb⟩

private lemma liftCostedBatch_probEvent {d Out : Type} [Fintype d] [DecidableEq d] {B₁ B₂ : ℕ}
    (hle : B₁ ≤ B₂) (P : CostedBatchProtocol d Out B₁)
    (ρ : MState d) (E : Out → Prop) [DecidablePred E] :
    probEvent ((liftCostedBatch hle P).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => E (CostedBatchProtocol.transcriptOut τ)) =
    probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => E (CostedBatchProtocol.transcriptOut τ)) := by
  induction P with
  | halt out b q => rfl
  | step k hk m hm Λ g o b q next ih =>
      unfold probEvent
      rw [Finset.sum_filter, Finset.sum_filter]
      change ∑ x : Σ y : Fin m, (liftCostedBatch hle (next y)).Transcript, _ =
        ∑ x : Σ y : Fin m, (next y).Transcript, _
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hstep : ∀ (α : Type) [Fintype α] (w : ℝ) (f : α → ℝ) (p : α → Prop) [DecidablePred p],
          ∑ a : α, (if p a then w * f a else 0) = w * ∑ a : α, (if p a then f a else 0) := by
        intro α _ w f p _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      change ∑ a, (if E (CostedBatchProtocol.transcriptOut a) then
          (Λ.measure (ρ ⊗ᴹ^ k) y : ℝ) *
            ((liftCostedBatch hle (next y)).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ) a : ℝ) else 0) =
        ∑ a, (if E (CostedBatchProtocol.transcriptOut a) then
          (Λ.measure (ρ ⊗ᴹ^ k) y : ℝ) *
            ((next y).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ) a : ℝ) else 0)
      rw [hstep, hstep]
      congr 1
      have hi := ih y
      unfold probEvent at hi
      rwa [Finset.sum_filter, Finset.sum_filter] at hi


variable {n B B' R L W : ℕ} {Out : Type}

private lemma liftEntry (hb : B ≤ B') (b q : ℕ)
    (P : CostedBatchProtocol (QubitVec n) Out B) :
    liftCostedBatch hb (addEntryCost b q P) = addEntryCost b q (liftCostedBatch hb P) := by
  cases P <;> rfl

private lemma liftRoot (hb : B ≤ B') (b : ℕ)
    (P : CostedBatchProtocol (QubitVec n) Out B) :
    liftCostedBatch hb (addRootBitOps b P) = addRootBitOps b (liftCostedBatch hb P) := by
  cases P <;> rfl

private lemma liftBind {α : Type} (hb : B ≤ B') (P : CostedBatchProtocol (QubitVec n) α B)
    (f : α → CostedBatchProtocol (QubitVec n) Out B) :
    liftCostedBatch hb (costedBind P f) =
      costedBind (liftCostedBatch hb P) (fun a => liftCostedBatch hb (f a)) := by
  induction P with
  | halt => exact liftEntry hb _ _ _
  | step k hk m hm Λ g o b q next ih =>
    simp only [costedBind, liftCostedBatch, ih]

private def liftRealizedBatch (hb : B ≤ B') :
    RealizedProtocol n B R L W → RealizedProtocol n B' R L W
  | .halt => .halt
  | .runSRam p c => .runSRam p (liftRealizedBatch hb c)
  | .ifRegNz r t e => .ifRegNz r (liftRealizedBatch hb t) (liftRealizedBatch hb e)
  | .seqLoop m body c => .seqLoop m (liftRealizedBatch hb body) (liftRealizedBatch hb c)
  | .qMeasureStatic s a c =>
    .qMeasureStatic ⟨s.k,s.hk.trans hb,s.q_anc,s.circuit⟩ a (liftRealizedBatch hb c)
  | .qMeasureDynamic k hk qa buf r m a c =>
    .qMeasureDynamic k (hk.trans hb) qa buf r m a (liftRealizedBatch hb c)

private lemma liftStatic (hb : B ≤ B') (P : RealizedProtocol n B R L W) :
    isPureCliffordStatic (liftRealizedBatch hb P) = isPureCliffordStatic P := by
  induction P <;> simp_all only [liftRealizedBatch, isPureCliffordStatic]

private lemma liftDynamic (hb : B ≤ B') (P : RealizedProtocol n B R L W) :
    AllExecutedCircuitsPureCliffordK (liftRealizedBatch hb P) =
      AllExecutedCircuitsPureCliffordK P := by
  induction P <;> funext st post <;>
    simp_all only [liftRealizedBatch, AllExecutedCircuitsPureCliffordK]

private lemma liftCompileK (hb : B ≤ B') (P : RealizedProtocol n B R L W)
    (st : SRamState R L W)
    (f : SRamState R L W → CostedBatchProtocol (QubitVec n) Out B) :
    liftCostedBatch hb (P.toCostedK st f) =
      (liftRealizedBatch hb P).toCostedK st (fun s => liftCostedBatch hb (f s)) := by
  induction P generalizing st f with
  | halt => rfl
  | runSRam p c ih =>
    simp only [liftRealizedBatch, toCostedK]
    split <;> simp only [CostedBatchProtocol.measure, liftCostedBatch, liftRoot, ih]
  | ifRegNz r t e iht ihe =>
    simp only [liftRealizedBatch, toCostedK, liftRoot]
    split <;> simp only [iht, ihe]
  | seqLoop m body c ihb ihc =>
    simp only [liftRealizedBatch, toCostedK]
    induction m generalizing st with
    | zero => exact ihc st f
    | succ m ih =>
      rw [iterK, iterK, ihb]
      exact congrArg (toCostedK (liftRealizedBatch hb body) st) (funext ih)
  | qMeasureStatic s a c ih =>
    simp only [liftRealizedBatch, toCostedK, CostedBatchProtocol.measure, liftCostedBatch, ih]
    rfl
  | qMeasureDynamic k hk qa buf r m a c ih =>
    simp only [liftRealizedBatch, toCostedK, CostedBatchProtocol.measure, liftCostedBatch, ih]
    rfl

private lemma liftCompile (hb : B ≤ B') (P : RealizedProtocol n B R L W)
    (st : SRamState R L W) :
    liftCostedBatch hb (P.toCosted st) = (liftRealizedBatch hb P).toCosted st :=
  liftCompileK hb P st (fun s => .halt s 0 0)

theorem IsPureCliffordRealizedTree.lift {P : CostedBatchProtocol (QubitVec n) Out B}
    (h : IsPureCliffordRealizedTree P) (hb : B ≤ B') :
    IsPureCliffordRealizedTree (liftCostedBatch hb P) := by
  induction h with
  | haltLeaf out b => exact .haltLeaf out b
  | bindRealized P st hs hd next _ ih =>
    rw [liftBind, liftCompile]
    refine .bindRealized _ st ?_ ?_ _ ih
    · rwa [liftStatic]
    · unfold AllExecutedCircuitsPureClifford
      rw [liftDynamic]
      exact hd

theorem Rows12Spec.lift {P : CostedBatchProtocol (QubitVec n) Out B} {C work δ : ℝ}
    {E : MState (QubitVec n) → Out → Prop}
    (h : Rows12Spec P C work δ E) (hb : B ≤ B') :
    Rows12Spec (liftCostedBatch hb P) C work δ E := by
  obtain ⟨hp,hc,hq,ho,hw,hs⟩ := h
  refine ⟨hp.lift hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    obtain ⟨t,he,_⟩ := liftCostedBatch_resources hb P τ
    rw [he]
    exact hc t
  · intro τ
    obtain ⟨t,_,he,_⟩ := liftCostedBatch_resources hb P τ
    rw [he]
    exact (hq t).trans (Nat.mul_le_mul_right n hb)
  · intro τ
    obtain ⟨t,_,_,he,_⟩ := liftCostedBatch_resources hb P τ
    exact he.trans (ho t)
  · intro τ
    obtain ⟨t,_,_,eo,eg,eb⟩ := liftCostedBatch_resources hb P τ
    rw [transcriptWork, eg, eo, eb]
    exact hw t
  · intro ρ
    have he := liftCostedBatch_probEvent hb P ρ (E ρ)
    exact (hs ρ).trans_eq he.symm

end WUP.FermionicPool

