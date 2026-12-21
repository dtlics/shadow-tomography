import WUP.FermionicPool.Table3PairCapController
import WUP.FermionicPool.Table3ExecutedController

/-! Executed, coin-free guards before adaptive pruning. The guard incurs real
bit cost and uses no additional copies, gates or oracle calls. -/
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol Table3Schedule

variable {n B D p N M post b R K W : ℕ} {Out : Type}
  {I : AdaptiveBatchProtocol (QubitVec n) Out B}

private lemma guard_addEntry {P : CostedBatchProtocol (QubitVec n) Out B} {c : ℕ}
    (hc : c ≤ b) (h : ShotTreeSound D p N M post P I)
    (he : IsExecutedShotTree (addEntryCost c 0 P)) :
    ShotTreeSound D p N M (b + post) (addEntryCost c 0 P) I := by
  obtain ⟨_, hcops, hpeak, ho, hw, htv⟩ := h
  refine ⟨he.pure, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [addEntryCost_transcriptCopies]
    exact hcops _
  · intro t
    rw [addEntryCost_transcriptPeakQubits, Nat.zero_max]
    exact hpeak _
  · intro t
    rw [addEntryCost_transcriptOracleCalls]
    exact ho _
  · intro t
    rw [addEntryCost_transcriptWork]
    exact (Nat.add_le_add hc (hw _)).trans_eq (by omega)
  · intro ρ E inst
    cases P <;> exact htv ρ E

theorem decision_guard_sound
    (q : SRamProg R K W) (hq : sramMaxCoins q = 0) (hb : sramWorstBitOps q ≤ b)
    (s : SRamState R K W) (next : SRamState R K W → CostedBatchProtocol (QubitVec n) Out B)
    (hexec : ∀ t, IsExecutedShotTree (next t))
    (hnext : ShotTreeSound D p N M post (next (sramFinalState q (fun _ => false) s)) I) :
    ShotTreeSound D p N M (b + post) (runDecision n B q s next) I ∧
      IsExecutedShotTree (runDecision n B q s next) := by
  obtain ⟨hs,hd,_⟩ := realizedDetRAM_spec n B q hq
  have he : IsExecutedShotTree (runDecision n B q s next) :=
    .bind _ _ hs (hd s) next hexec
  refine ⟨?_, he⟩
  rw [runDecision_exact n B q hq] at he ⊢
  exact guard_addEntry ((sramBitOps_le_worst q _ s).trans hb) hnext he

/-- A guard legal on all active subsets. The measured branch is entered
exactly when the final counter register is zero. -/
theorem realizedPruneStep_withPairCap (H : FermionicObjective n) (i : Fin (2*n))
    (hi : 0 < H.commonWeight i) (S : Finset (Finset (Fin (2*n)))) (Δ shots : ℕ)
    (hs : 0 < shots) (η : ℝ) (p post : ℕ) (hS : S ⊆ triplesAt n i)
    (hactive : pairCapOk S Δ → ∃ P,
      ShotTreeSound (Fintype.card H.ι) p (4*n*Δ*shots) ((2*n)^3+1) post
        P (pruneStepProtocol H i hi S Δ shots hs η) ∧ IsExecutedShotTree P) :
    ∃ P, ShotTreeSound (Fintype.card H.ι) p (4*n*Δ*shots) ((2*n)^3+1)
      (pairCapWork n + post) P (pruneStepProtocol H i hi S Δ shots hs η) ∧
      IsExecutedShotTree P := by
  let abort : CostedBatchProtocol (QubitVec n) (Finset (Finset (Fin (2*n))) × Bool) 1 :=
    .halt (∅, true) 0 0
  have habort : IsExecutedShotTree abort := .halt _
  have hcont : ∃ P, IsExecutedShotTree P ∧ (pairCapOk S Δ →
      ShotTreeSound (Fintype.card H.ι) p (4*n*Δ*shots) ((2*n)^3+1) post
        P (pruneStepProtocol H i hi S Δ shots hs η)) := by
    by_cases h : pairCapOk S Δ
    · obtain ⟨P,hP,he⟩ := hactive h
      exact ⟨P,he,fun _ => hP⟩
    · exact ⟨abort,habort,fun hc => (h hc).elim⟩
  obtain ⟨active,ha,hsound⟩ := hcont
  obtain ⟨r,w,q,init,read,hq,hb,hspec⟩ := pairCapController n i
  let next := fun t => if read t then active else abort
  refine ⟨_, decision_guard_sound q hq hb (init S Δ) next ?_ ?_⟩
  · intro t
    unfold next
    split <;> assumption
  · unfold next
    split
    · rename_i h
      exact hsound ((hspec S Δ hS _).mp h)
    · rename_i h
      have hbad : ¬ (S ⊆ triplesAt n i ∧ pairCapOk S Δ) :=
        fun hgood => h ((hspec S Δ hS _).mpr hgood.2)
      rw [pruneStepProtocol, dite_eq_right hbad]
      exact shotTreeSound_halt _ (Nat.zero_le _)

end WUP.FermionicPool
