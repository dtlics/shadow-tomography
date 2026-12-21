import WUP.FermionicPool.Table3AdaptiveTrace

/-! Resource constraints hold on every compositional execution.
    This includes all continuations whose measurement outcomes have
    probability zero under a particular input state. -/
namespace WUP.FermionicPool.Table3Controller
open WUP.Foundations CostedBatchProtocol

variable {n B : ℕ} {X : Type} {P : Table3Controller n B X}
    {x : X} {c g r o q : ℕ}

theorem Run.toTranscript (h : P.Run x c g r o q) :
    ∃ τ : P.erase.Transcript, transcriptOut τ = x ∧ transcriptCopies τ = c ∧
      transcriptGates τ = g ∧ transcriptBitOps τ = r ∧ transcriptOracleCalls τ = o ∧
      transcriptPeakQubits τ = q := by
  induction h with
  | raw h τ => exact ⟨τ,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | bits => exact ⟨PUnit.unit,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | ram p hp s =>
    obtain ⟨_,_,_,_,_,_,he⟩ := realizedDetRAM_spec n B p hp
    simp only [erase]
    rw [he s]
    exact ⟨PUnit.unit,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | @bind A Y T K a y c₁ g₁ r₁ o₁ q₁ c₂ g₂ r₂ o₂ q₂ _ _ ih ik =>
    obtain ⟨t,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ih
    obtain ⟨u,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ik
    let L := fun a => (K a).erase
    let e := costedBindTranscriptEquiv T.erase L
    simp only [erase]
    refine ⟨e.symm ⟨t,u⟩, ?_⟩
    rw [costedBind_transcriptOut, costedBind_transcriptCopies, costedBind_transcriptGates,
      costedBind_transcriptBitOps, costedBind_transcriptOracleCalls, costedBind_transcriptPeakQubits, Equiv.apply_symm_apply]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Run.resources {copies work δ : ℝ} {E : MState (QubitVec n) → X → Prop}
    (h : P.Run x c g r o q) (hs : Rows12Spec P.erase copies work δ E) :
    (c : ℝ) ≤ copies ∧ q ≤ B*n ∧ o = 0 ∧ (g : ℝ) + o + r ≤ work := by
  obtain ⟨τ,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h.toTranscript
  exact ⟨hs.2.1 τ, hs.2.2.1 τ, hs.2.2.2.1 τ,
    by simpa only [transcriptWork, Nat.cast_add] using hs.2.2.2.2.1 τ⟩

end WUP.FermionicPool.Table3Controller
