import WUP.FermionicPool.Table3CliffordCore

namespace WUP.FermionicPool.Table3Schedule
variable {n : ℕ} {H : FermionicObjective n} {A B C : Type} {b d : ℕ}

private lemma scoreMap_extra (f : A → B) (p : ℕ) :
    ∀ (S : Table3Schedule H A b),
      schedMap f 0 (schedBind.addFirstPost p S) = schedBind.addFirstPost p (schedMap f 0 S)
  | .halt _ _ => rfl
  | .groupStep _ _ _ _ _ next => by
      simp only [schedMap, schedBind, schedBind.addFirstPost]
      congr 1; funext y; exact scoreMap_extra f p (next y)
  | .bellStep _ _ _ _ next => by
      simp only [schedMap, schedBind, schedBind.addFirstPost]
      congr 1; funext y; exact scoreMap_extra f p (next y)
  | .matchStep _ _ next => by
      simp only [schedMap, schedBind, schedBind.addFirstPost]
      congr 1; funext y; exact scoreMap_extra f p (next y)

private lemma scoreBind_halt (x : A) (p : ℕ) (K : A → Table3Schedule H B b) :
    schedBind (.halt x p) K = schedBind.addFirstPost p (K x) := by
  rw [schedBind]
  cases K x <;> rfl

lemma scoreMap_bind (f : B → C) :
    ∀ (S : Table3Schedule H A b) (K : A → Table3Schedule H B b),
      schedMap f 0 (schedBind S K) = schedBind S (fun a => schedMap f 0 (K a))
  | .halt x p, K => by rw [scoreBind_halt, scoreMap_extra, scoreBind_halt]
  | .groupStep _ _ _ _ _ next, K => by
      simp only [schedMap, schedBind]
      congr 1; funext y; exact scoreMap_bind f (next y) K
  | .bellStep _ _ _ _ next, K => by
      simp only [schedMap, schedBind]
      congr 1; funext y; exact scoreMap_bind f (next y) K
  | .matchStep _ _ next, K => by
      simp only [schedMap, schedBind]
      congr 1; funext y; exact scoreMap_bind f (next y) K

lemma scoreBind_map (f : A → B) :
    ∀ (S : Table3Schedule H A b) (K : B → Table3Schedule H C b),
      schedBind (schedMap f 0 S) K = schedBind S (fun a => K (f a))
  | .halt x p, K => by
      change schedBind (.halt (f x) p) K = _
      rw [scoreBind_halt, scoreBind_halt]
  | .groupStep _ _ _ _ _ next, K => by
      simp only [schedMap, schedBind]
      congr 1; funext y; exact scoreBind_map f (next y) K
  | .bellStep _ _ _ _ next, K => by
      simp only [schedMap, schedBind]
      congr 1; funext y; exact scoreBind_map f (next y) K
  | .matchStep _ _ next, K => by
      simp only [schedMap, schedBind]
      congr 1; funext y; exact scoreBind_map f (next y) K

lemma scoreMap_map (f : B → C) (g : A → B) (p : ℕ) (S : Table3Schedule H A b) :
    schedMap f 0 (schedMap g p S) = schedMap (fun a => f (g a)) p S :=
  scoreMap_bind f S (fun a => .halt (g a) p)

lemma scoreMap_lift (f : A → B) (h : b ≤ d) :
    ∀ (S : Table3Schedule H A b), schedMap f 0 (schedLiftBatch h S) = schedLiftBatch h (schedMap f 0 S)
  | .halt _ _ => rfl
  | .groupStep _ _ _ _ _ next => by
      simp only [schedMap, schedBind, schedLiftBatch]
      congr 1; funext y; exact scoreMap_lift f h (next y)
  | .bellStep _ _ _ _ next => by
      simp only [schedMap, schedBind, schedLiftBatch]
      congr 1; funext y; exact scoreMap_lift f h (next y)
  | .matchStep _ _ next => by
      simp only [schedMap, schedBind, schedLiftBatch]
      congr 1; funext y; exact scoreMap_lift f h (next y)

lemma scoreMap_seqFin (f : A → B) :
    ∀ {r : ℕ} (S : Fin r → Table3Schedule H A b),
      schedMap (fun x j => f (x j)) 0 (schedSeqFin S) = schedSeqFin (fun j => schedMap f 0 (S j))
  | 0, _ => by
      simp only [schedSeqFin, schedMap, schedBind]
      congr 1; funext j; exact Fin.elim0 j
  | r+1, S => by
      rw [schedSeqFin, schedSeqFin, scoreMap_bind, scoreBind_map]
      congr 1
      funext a
      rw [scoreMap_map, ← scoreMap_seqFin f (fun j : Fin r => S j.succ), scoreMap_map]
      congr 1
      funext x j
      cases j using Fin.cases <;> simp

lemma scoreMap_bounded_iff (f : A → B) :
    ∀ (S : Table3Schedule H A b) {N M P : ℕ},
      (schedMap f 0 S).Bounded N M P ↔ S.Bounded N M P
  | .halt _ _, _, _, _ => Iff.rfl
  | .groupStep _ _ _ _ _ next, _, _, _ => by
      simp only [schedMap, schedBind, Bounded]
      exact and_congr_right' (and_congr_right' (forall_congr' fun y => scoreMap_bounded_iff f (next y)))
  | .bellStep _ _ _ _ next, _, _, _ => by
      simp only [schedMap, schedBind, Bounded]
      exact and_congr_right' (and_congr_right' (forall_congr' fun y => scoreMap_bounded_iff f (next y)))
  | .matchStep _ _ next, _, _, _ => by
      simp only [schedMap, schedBind, Bounded]
      exact and_congr_right' (and_congr_right' (forall_congr' fun y => scoreMap_bounded_iff f (next y)))

end WUP.FermionicPool.Table3Schedule
