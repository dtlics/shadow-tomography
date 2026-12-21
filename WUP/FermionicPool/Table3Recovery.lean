import WUP.FermionicPool.Table3MarkedMask
import WUP.FermionicPool.Table3PairCapController
import WUP.FermionicPool.Table3AdaptiveController

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations Table3Schedule
set_option maxHeartbeats 1500000

def recoveryGuardWork (n : ℕ) := pairCapWork n + 10000*(2*n+2)^16 + 10000*(2*n+2)^16

/-- Run both recovery checks on the survivor mask before selecting the
continuation. Failure of either check produces the empty output. -/
theorem realizedRecoveryGuardWithMask {n B : ℕ} {A : Type} {H : FermionicObjective n}
    (i : Fin (2*n)) (S : Finset (Finset (Fin (2*n)))) (m : ℕ)
    {p N L post : ℕ} (hS : S ⊆ triplesAt n i)
    (U : Finset (Finset (Fin (2*n))) → Table3Schedule H A B) (z : A)
    (hactive : pairCapOk S m ∧ (recoveryVertices S m).card ≤ 3*m → ∀ W, (U W).Executed p N L post)
    (hfail : ¬ (pairCapOk S m ∧ (recoveryVertices S m).card ≤ 3*m) → ∀ W, U W = .halt z 0) :
    (U ((triplesAt n i).filter (fun e => (e ∩ recoveryVertices S m).Nonempty))).Executed p N L (recoveryGuardWork n + post) := by
  obtain ⟨R,W,q,init,read,hq,hb,hs⟩ := pairCapController n i
  obtain ⟨R',q',hq',hb',hs'⟩ := RecoveryRAM.heavyController i m
  obtain ⟨q'',hq'',hb'',hs''⟩ := RecoveryRAM.markedController i m
  let blank : Table3Schedule H A B := .halt z 0
  let actual := (triplesAt n i).filter (fun e => (e ∩ recoveryVertices S m).Nonempty)
  have hu : (U actual).Executed p N L (10000*(2*n+2)^16 + post) := by
    refine Executed.prependRAM (U actual) q'' hq'' (RecoveryRAM.loadMask i S)
      (RecoveryRAM.readMask i) U ?_ hb'' ?_
    · rw [hs'' S hS (fun _ => false)]
    intro W
    by_cases h : pairCapOk S m ∧ (recoveryVertices S m).card ≤ 3*m
    · exact hactive h W
    · rw [hfail h W]
      exact .halt _ _
  let step := fun b : Bool => if b then U actual else blank
  let finish := fun b b' : Bool => if b && b' then U actual else blank
  unfold recoveryGuardWork
  rw [Nat.add_assoc, Nat.add_assoc]
  refine Executed.prependRAM (U actual) q hq (init S m) read step ?_ hb ?_
  · unfold step
    split
    · rfl
    · rename_i h
      exact (hfail (fun hh => h ((hs S m hS (fun _ => false)).mpr hh.1)) actual).symm
  intro b
  refine Executed.prependRAM (step b) q' hq' (RecoveryRAM.start i S R')
    (fun st => decide ((st.readMemNat 0).val = 1)) (finish b) ?_ hb' ?_
  · cases b
    · rfl
    · simp only [finish, step, Bool.true_and, decide_eq_true_eq, hs' S hS (fun _ => false),
        ↓reduceIte]
      split
      · rfl
      · rename_i h
        exact (hfail (fun hh => h hh.2) actual).symm
  intro b'
  unfold finish
  split
  · exact hu
  · exact .halt _ _

-- For an already specialized recovery schedule.
theorem realizedRecoveryGuard {n B : ℕ} {A : Type} {H : FermionicObjective n}
    (i : Fin (2*n)) (S : Finset (Finset (Fin (2*n)))) (m : ℕ)
    {p N L post : ℕ} (hS : S ⊆ triplesAt n i)
    (U : Table3Schedule H A B) (z : A)
    (hactive : pairCapOk S m ∧ (recoveryVertices S m).card ≤ 3*m → U.Executed p N L post)
    (hfail : ¬ (pairCapOk S m ∧ (recoveryVertices S m).card ≤ 3*m) → U = .halt z 0) :
    U.Executed p N L (recoveryGuardWork n + post) := by
  exact realizedRecoveryGuardWithMask i S m hS (fun _ => U) z
    (fun h _ => hactive h) (fun h _ => hfail h)

end WUP.FermionicPool
