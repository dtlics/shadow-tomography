import WUP.PauliTomography.StructuralResetBind

namespace WUP.Foundations.ResetTreeCert
open WUP.PauliTomography AdaptiveBatchProtocol
variable {n B C G Q D C' G' D' : ℕ} {α β : Type}
  {P : AdaptiveBatchProtocol (QubitVec n) α B}
  {f : α → AdaptiveBatchProtocol (QubitVec n) β B}

/-- Compile a continuation only on outputs reached by some transcript.
    A constant leaf suffices on the remaining branches. -/
theorem bindDep (b : β) (h : ResetTreeCert P C G Q D)
    (hf : ∀ τ : Transcript P, ResetTreeCert (f (transcriptOut τ)) C' G' Q D') :
    ResetTreeCert (protoBind P f) (C+C') (G+G') Q (D+D') := by
  classical
  let K : α → AdaptiveBatchProtocol (QubitVec n) β B := fun a =>
    if ∃ τ : Transcript P, transcriptOut τ = a then f a else .halt b
  have hk : ∀ a, ResetTreeCert (K a) C' G' Q D' := by
    intro a
    unfold K
    split
    · rename_i hex
      obtain ⟨τ, rfl⟩ := hex
      exact hf τ
    · exact halt _
  obtain ⟨T, hc, he⟩ := h.bind hk
  refine ⟨T, hc, fun ρ g => ?_⟩
  rw [he, protoBind_probExpect_out (g := g), protoBind_probExpect_out (g := g)]
  refine congrArg _ (funext fun τ => ?_)
  have eq : K (transcriptOut τ) = f (transcriptOut τ) := if_pos ⟨τ, rfl⟩
  rw [eq]

end WUP.Foundations.ResetTreeCert
