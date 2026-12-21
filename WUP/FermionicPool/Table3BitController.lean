import WUP.FermionicPool.Table3ExecutedController

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical

variable {n B : ℕ} {A Out : Type}

/-- Run a finite computation on the acquired data and charge its actual step count. -/
def appendBitComputation (P : CostedBatchProtocol (QubitVec n) A B)
    (f : A → BitComp Out) : CostedBatchProtocol (QubitVec n) Out B :=
  costedBind P (fun a => .halt (f a).val (f a).steps 0)

theorem appendBitComputation_resources (P : CostedBatchProtocol (QubitVec n) A B) (f : A → BitComp Out)
    (τ : (appendBitComputation P f).Transcript) :
    ∃ t : P.Transcript,
      transcriptOut τ = (f (transcriptOut t)).val ∧
      transcriptCopies τ = transcriptCopies t ∧
      transcriptGates τ = transcriptGates t ∧
      transcriptOracleCalls τ = transcriptOracleCalls t ∧
      transcriptPeakQubits τ = transcriptPeakQubits t ∧
      transcriptBitOps τ = transcriptBitOps t + (f (transcriptOut t)).steps ∧
      transcriptWork τ = transcriptWork t + (f (transcriptOut t)).steps := by
  let K : A → CostedBatchProtocol (QubitVec n) Out B := fun a =>
    .halt (f a).val (f a).steps 0
  refine ⟨(costedBindTranscriptEquiv P K τ).1, costedBind_transcriptOut P K τ, ?_, ?_, ?_, ?_,
    costedBind_transcriptBitOps P K τ, ?_⟩
  · exact costedBind_transcriptCopies P K τ
  · exact costedBind_transcriptGates P K τ
  · exact costedBind_transcriptOracleCalls P K τ
  · exact (costedBind_transcriptPeakQubits P K τ).trans (max_eq_left (Nat.zero_le _))
  · exact (costedBind_transcriptWork P K τ).trans (by simp [transcriptWork, K, transcriptGates,
      transcriptOracleCalls, transcriptBitOps])

theorem appendBitComputation_event (P : CostedBatchProtocol (QubitVec n) A B) (f : A → BitComp Out)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) B) (E : Out → Prop) [DecidablePred E] :
    probEvent ((appendBitComputation P f).transcriptLaw sup) (fun τ => E (transcriptOut τ)) =
    probEvent (P.transcriptLaw sup) (fun t =>
      E ((f (transcriptOut t)).val)) := by
  rw [appendBitComputation, probEvent_eq_expect,
    costedBind_probExpect_out (g := fun y => if E y then (1 : ℝ) else 0), probEvent_eq_expect]
  refine congrArg (probExpect _) (funext fun t => ?_)
  exact probExpect_const (ProbDistribution.constant (PUnit.unit : PUnit)) _

theorem Rows12Spec.compute {P : CostedBatchProtocol (QubitVec n) A B}
    {C work δ : ℝ} {E : MState (QubitVec n) → A → Prop}
    (h : Rows12Spec P C work δ E) (f : A → BitComp Out)
    {b : ℝ} (hb : ∀ a, ((f a).steps : ℝ) ≤ b) {F : MState (QubitVec n) → Out → Prop}
    (hf : ∀ ρ a, E ρ a → F ρ (f a).val) :
    Rows12Spec (appendBitComputation P f) C (work + b) δ F := by
  obtain ⟨ht,hc,hq,ho,hw,hs⟩ := h
  have hh := appendBitComputation_resources P f
  refine ⟨terminal_pure ht (fun a => (f a).val) (fun a => (f a).steps),?_,?_,?_,?_,?_⟩
  · intro τ; obtain ⟨t,_,he,_⟩ := hh τ; rw [he]; exact hc t
  · intro τ; obtain ⟨t,_,_,_,_,he,_⟩ := hh τ; rw [he]; exact hq t
  · intro τ; obtain ⟨t,_,_,_,he,_⟩ := hh τ; rw [he]; exact ho t
  · intro τ; obtain ⟨t,_,_,_,_,_,_,he⟩ := hh τ
    rw [he, Nat.cast_add]
    exact add_le_add (hw t) (hb _)
  · intro ρ
    rw [appendBitComputation_event P f (AdaptiveBatchProtocol.iidSupply ρ) (F ρ)]
    exact (hs ρ).trans (probEvent_mono _ (fun t => hf ρ (transcriptOut t)))

end WUP.FermionicPool
