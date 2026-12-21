import WUP.FermionicPool.Table3TournamentStage
import WUP.FermionicPool.Table3AdaptivePure

/-! # Sequencing the class tournaments with a marginal guarantee -/

namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical
noncomputable section

variable {n B k : ℕ} {A X : Type}

theorem Rows12Spec.halt (a : A) {E : MState (QubitVec n) → A → Prop}
    (he : ∀ ρ, E ρ a) :
    Rows12Spec (.halt a 0 0 : CostedBatchProtocol (QubitVec n) A B) 0 0 0 E := by
  refine ⟨.haltLeaf a 0, fun _ => (Nat.cast_zero (R := ℝ)).le,
    fun _ => Nat.zero_le _, fun _ => rfl, ?_, fun ρ => tournamentSure le_rfl (fun _ => he ρ)⟩
  intro t
  simp [transcriptWork, transcriptGates, transcriptBitOps, transcriptOracleCalls]

theorem Rows12Spec.decode {P : CostedBatchProtocol (QubitVec n) A B}
    {c w δ : ℝ} {E : MState (QubitVec n) → A → Prop}
    (h : Rows12Spec P c w δ E) (g : A → X)
    {F : MState (QubitVec n) → X → Prop} (hf : ∀ ρ a, E ρ a → F ρ (g a)) :
    Rows12Spec (costedMap g 0 0 P) c w δ F := by
  have hk : ∀ a, Rows12Spec (.halt (g a) 0 0 : CostedBatchProtocol (QubitVec n) X B)
      0 0 0 (fun ρ x => E ρ a → F ρ x) := fun a => .halt _ (fun ρ => hf ρ a)
  simpa only [costedMap, add_zero] using h.bindStep (K := fun a => .halt (g a) 0 0) (F := F) hk le_rfl
    (h.1.bindCosted _ (fun a => (hk a).1))

theorem Rows12Spec.seqAll {P : Fin k → CostedBatchProtocol (QubitVec n) A B}
    {c w δ : Fin k → ℝ} {E : Fin k → MState (QubitVec n) → A → Prop}
    (h : ∀ i, Rows12Spec (P i) (c i) (w i) (δ i) (E i)) (hd : ∀ i, 0 ≤ δ i) :
    Rows12Spec (costedSeq k P) (∑ i, c i) (∑ i, w i) (∑ i, δ i)
      (fun ρ xs => ∀ i, E i ρ (xs i)) := by
  induction k with
  | zero =>
    simp only [costedSeq, Finset.univ_eq_empty, Finset.sum_empty]
    exact .halt _ (fun _ i => Fin.elim0 i)
  | succ k ih =>
    have hp := ih (fun i => h i.castSucc) (fun i => hd i.castSucc)
    let K := fun pref : Fin k → A =>
      costedMap (fun last => Fin.snoc (α := fun _ => A) pref last) 0 0 (P (Fin.last k))
    have hk : ∀ pref, Rows12Spec (K pref) (c (Fin.last k)) (w (Fin.last k)) (δ (Fin.last k))
        (fun ρ xs => (∀ i : Fin k, E i.castSucc ρ (pref i)) → ∀ i, E i ρ (xs i)) := by
      intro pref
      apply (h (Fin.last k)).decode (fun last => Fin.snoc (α := fun _ => A) pref last)
      intro ρ last hl hp i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hl
      · simpa only [Fin.snoc_castSucc] using hp j
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, costedSeq]
    exact hp.bindStep hk (hd _) (hp.1.bindCosted K (fun pref => (hk pref).1))

/-- The optimal candidate's class is fixed before the measurements for each state.
Only its success event is needed, so no factor for the number of classes is charged. -/
theorem Rows12Spec.seqMarginal {P : Fin k → CostedBatchProtocol (QubitVec n) A B}
    {c w : Fin k → ℝ} {δ : ℝ} {E : Fin k → MState (QubitVec n) → A → Prop}
    (h : ∀ i, Rows12Spec (P i) (c i) (w i) δ (E i)) (hd : 0 ≤ δ) (j : Fin k) :
    Rows12Spec (costedSeq k P) (∑ i, c i) (∑ i, w i) δ
      (fun ρ xs => E j ρ (xs j)) := by
  have hs : ∀ i, Rows12Spec (P i) (c i) (w i) (if i = j then δ else 0)
      (fun ρ a => i = j → E i ρ a) := by
    intro i
    split_ifs with hi
    · exact (h i).weaken le_rfl le_rfl le_rfl (fun _ _ h _ => h)
    · obtain ⟨ht,hc,hq,ho,hw,_⟩ := h i
      exact ⟨ht,hc,hq,ho,hw,fun _ => tournamentSure le_rfl (fun _ e => (hi e).elim)⟩
  exact (Rows12Spec.seqAll hs (fun _ => by split <;> first | exact hd | exact le_rfl)).weaken
    le_rfl le_rfl (by simp) (fun _ _ hx => hx j rfl)

end
end WUP.FermionicPool

