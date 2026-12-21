import WUP.FermionicPool.Table3ScoreFusion

namespace WUP.FermionicPool.Table3Schedule
variable {n : ℕ} {H : FermionicObjective n} {A B : Type} {b d : ℕ}
private lemma liftExtra (h : b ≤ d) (p : ℕ) :
    ∀ (S : Table3Schedule H A b),
    schedLiftBatch h (schedBind.addFirstPost p S) = schedBind.addFirstPost p (schedLiftBatch h S)
  | .halt _ _ => rfl
  | .groupStep _ _ _ _ _ next => by
      simp only [schedLiftBatch, schedBind.addFirstPost]
      congr 1; funext y; exact liftExtra h p (next y)
  | .bellStep _ _ _ _ next => by
      simp only [schedLiftBatch, schedBind.addFirstPost]
      congr 1; funext y; exact liftExtra h p (next y)
  | .matchStep _ _ next => by
      simp only [schedLiftBatch, schedBind.addFirstPost]
      congr 1; funext y; exact liftExtra h p (next y)

private lemma liftHalt (x : A) (p : ℕ) (K : A → Table3Schedule H B b) :
    schedBind (.halt x p) K = schedBind.addFirstPost p (K x) := by
  rw [schedBind]
  cases K x <;> rfl

lemma liftBind (h : b ≤ d) :
    ∀ (S : Table3Schedule H A b) (K : A → Table3Schedule H B b),
    schedLiftBatch h (schedBind S K) =
      schedBind (schedLiftBatch h S) (fun a => schedLiftBatch h (K a))
  | .halt x p, K => by rw [liftHalt, liftExtra, schedLiftBatch, liftHalt]
  | .groupStep _ _ _ _ _ next, K => by
      simp only [schedLiftBatch, schedBind]
      congr 1; funext y; exact liftBind h (next y) K
  | .bellStep _ _ _ _ next, K => by
      simp only [schedLiftBatch, schedBind]
      congr 1; funext y; exact liftBind h (next y) K
  | .matchStep _ _ next, K => by
      simp only [schedLiftBatch, schedBind]
      congr 1; funext y; exact liftBind h (next y) K

lemma liftMap (h : b ≤ d) (f : A → B) (p : ℕ) (S : Table3Schedule H A b) :
    schedLiftBatch h (schedMap f p S) = schedMap f p (schedLiftBatch h S) := by
  simp only [schedMap, liftBind, schedLiftBatch]

lemma liftSeq (h : b ≤ d) : ∀ {r : ℕ} (S : Fin r → Table3Schedule H A b),
    schedLiftBatch h (schedSeqFin S) = schedSeqFin (fun j => schedLiftBatch h (S j))
  | 0, _ => rfl
  | r + 1, S => by
    rw [schedSeqFin, liftBind, schedSeqFin]
    congr 1
    funext x
    rw [liftMap, liftSeq h (fun j : Fin r => S j.succ)]
end WUP.FermionicPool.Table3Schedule
