import WUP.FermionicPool.Table3ExecutedController

/-! # Per-transcript decomposition of a generated group measurement -/
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol

variable {n B k : ℕ} {Out : Type}

/-- The exact bit cost includes the computed initial image once, the actual
sampling and parity program, and the chosen continuation. -/
theorem generatedShot_transcript (H : FermionicObjective n) (i : Fin (2*n))
    (hi : 0 < H.commonWeight i) (G : Fin k → Finset (Fin (2*n))) (p : ℕ)
    (Q : RealizedProtocol n B 24 (grpMemSize n (Fintype.card H.ι) k)
      (shotW n (Fintype.card H.ι) k p))
    (next : SRamState 24 (grpMemSize n (Fintype.card H.ι) k)
      (shotW n (Fintype.card H.ι) k p) → CostedBatchProtocol (QubitVec n) Out B)
    (τ : (generatedShot H i hi G p Q next).Transcript) :
    ∃ t : (Q.toCosted (groupInit H i hi G p).val).Transcript,
    ∃ u : (next (transcriptOut t)).Transcript,
      transcriptOut τ = transcriptOut u ∧
      transcriptBitOps τ = (groupInit H i hi G p).steps + (transcriptBitOps t + transcriptBitOps u) ∧
      transcriptWork τ = (groupInit H i hi G p).steps + (transcriptWork t + transcriptWork u) ∧
      transcriptCopies τ = transcriptCopies t + transcriptCopies u ∧
      transcriptPeakQubits τ = max (transcriptPeakQubits t) (transcriptPeakQubits u) := by
  let c := groupInit H i hi G p
  let P := Q.toCosted c.val
  let a := addEntryCostTranscriptEquiv c.steps 0 (costedBind P next) τ
  let b := costedBindTranscriptEquiv P next a
  refine ⟨b.1,b.2,?_,?_,?_,?_,?_⟩
  · exact (addEntryCost_transcriptOut c.steps 0 (costedBind P next) τ).trans
      (costedBind_transcriptOut P next a)
  · exact (addEntryCost_transcriptBitOps c.steps 0 (costedBind P next) τ).trans
      (congrArg (c.steps + ·) (costedBind_transcriptBitOps P next a))
  · exact (addEntryCost_transcriptWork c.steps 0 (costedBind P next) τ).trans
      (congrArg (c.steps + ·) (costedBind_transcriptWork P next a))
  · exact (addEntryCost_transcriptCopies c.steps 0 (costedBind P next) τ).trans
      (costedBind_transcriptCopies P next a)
  · exact (addEntryCost_transcriptPeakQubits c.steps 0 (costedBind P next) τ).trans
      ((Nat.zero_max _).trans (costedBind_transcriptPeakQubits P next a))

end WUP.FermionicPool
