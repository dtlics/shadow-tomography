import WUP.FermionicPool.Table3PartitionMasks
import WUP.FermionicPool.Table3LinkController

namespace WUP.FermionicPool.LinkTable
open WUP.PauliTomography NatProgram

variable {n : ℕ}

def linkSet (S : Finset (Edge n)) (assign : Edge n → Fin (2*n)) (v : Fin (2*n)) :=
  (S.filter (fun e => assign e = v)).image (fun e => e.erase v)

private def rows (fn : Fin (2*n) → NatProgram) : List (Fin (2*n)) → NatProgram
  | [] => []
  | v :: l => rows fn l ++ fn v

def buildLinks (T U : Finset (Edge n)) (src : Edge n → ℕ)
    (mark : Fin (2*n) → NatExpr) (addr : Fin (2*n) → Edge n → ℕ) (Δ : ℕ) : NatProgram :=
  rows (fun v => fillLinks T U v src mark (addr v) ++ linkColor (addr v) Δ U) (List.finRange (2*n))

theorem buildLinks_cost (T U : Finset (Edge n)) (src : Edge n → ℕ)
    (mark : Fin (2*n) → NatExpr) (addr : Fin (2*n) → Edge n → ℕ) (Δ : ℕ)
    (hs : ∀ w, (mark w).size ≤ 1) :
    cost (buildLinks T U src mark addr Δ) ≤
      2*n * (U.card * (6*n+10) + U.card * (5 + 2*Δ * (3 + 5*U.card))) := by
  let fn := fun v => fillLinks T U v src mark (addr v) ++ linkColor (addr v) Δ U
  have h (l : List (Fin (2*n))) : cost (rows fn l) ≤
      l.length * (U.card * (6*n+10) + U.card * (5 + 2*Δ * (3 + 5*U.card))) := by
    induction l with
    | nil => simp [rows, cost]
    | cons v l ih =>
      rw [rows, cost_append, List.length_cons, Nat.add_mul, one_mul]
      refine Nat.add_le_add ih ?_
      unfold fn
      rw [cost_append]
      exact Nat.add_le_add (fillLinks_cost _ _ _ _ _ _ hs) (linkColor_cost _ _ _)
  simpa only [buildLinks,fn,List.length_finRange] using h (List.finRange (2*n))

theorem buildLinks_spec (T U S : Finset (Edge n)) (M : Edge n)
    (src : Edge n → ℕ) (mark : Fin (2*n) → NatExpr) (addr : Fin (2*n) → Edge n → ℕ)
    (Δ : ℕ) (assign : Edge n → Fin (2*n)) (m : ℕ → ℕ) {N H out : ℕ}
    (hS : S ⊆ T)
    (hassign : ∀ e ∈ S, assign e ∈ e ∩ M ∧ ∀ w ∈ e ∩ M, assign e ≤ w)
    (hsrc : ∀ e ∈ T, src e < out ∧ m (src e) = if e ∈ S then 1 else 0)
    (hm : MarkInput M mark m out) (hout : out ≤ N) (hH : 2*Δ+1 ≤ H)
    (hinj : ∀ v w p q, p ∈ U → q ∈ U → addr v p = addr w q → v=w ∧ p=q)
    (ha : ∀ v p, p ∈ U → out ≤ addr v p ∧ addr v p < N)
    (hE : ∀ v, linkSet S assign v ⊆ U) :
    let q := buildLinks T U src mark addr Δ
    Fits N H q m ∧
      (∀ j, (∀ v p, p ∈ U → addr v p ≠ j) → run q m j = m j) ∧
      ∀ v p, p ∈ U → run q m (addr v p) =
        if p ∈ linkSet S assign v then color (linkSet S assign v) Δ p + 1 else 0 := by
  let fn := fun v => fillLinks T U v src mark (addr v) ++ linkColor (addr v) Δ U
  have aux (l : List (Fin (2*n))) : Fits N H (rows fn l) m ∧
      (∀ j, (∀ v p, p ∈ U → addr v p ≠ j) → run (rows fn l) m j = m j) ∧
      ∀ v ∈ l, ∀ p ∈ U, run (rows fn l) m (addr v p) =
        if p ∈ linkSet S assign v then color (linkSet S assign v) Δ p + 1 else 0 := by
    induction l with
    | nil => simp [rows, Fits, run]
    | cons v l ih =>
      let s := run (rows fn l) m
      have hs (j) (hj : j < out) : s j = m j :=
        ih.2.1 j (fun w p hp => ne_of_gt (lt_of_lt_of_le hj (ha w p hp).1))
      have hi : Set.InjOn (addr v) ↑U := fun p hp q hq he => (hinj v v p q hp hq he).2
      obtain ⟨hf,hu,hv⟩ := fillLinks_spec T U S M v src mark (addr v) assign s
        (N := N) (H := H) (out := out) hS hassign
        (fun e he => ⟨(hsrc e he).1, (hs _ (hsrc e he).1).trans (hsrc e he).2⟩)
        (fun w t ht => hm w t (fun j hj => (ht j hj).trans (hs j hj)))
        hout (by omega) hi (ha v)
      obtain ⟨hf',hu',hv'⟩ := linkColor_spec (addr v) Δ U (linkSet S assign v)
        (run (fillLinks T U v src mark (addr v)) s) (hE v) (fun p hp => (ha v p hp).2) hi hH hv
      rw [rows, fits_append, run_append]
      refine ⟨⟨ih.1, (fits_append ..).mpr ⟨hf,hf'⟩⟩, ?_, ?_⟩
      · intro j hj
        rw [show fn v = fillLinks T U v src mark (addr v) ++ linkColor (addr v) Δ U from rfl, run_append]
        exact (hu' j (hj v)).trans ((hu j (hj v)).trans (ih.2.1 j hj))
      · intro w hw p hp
        rw [show fn v = fillLinks T U v src mark (addr v) ++ linkColor (addr v) Δ U from rfl, run_append]
        by_cases h : v = w
        · subst w
          exact hv' p hp
        have hj : ∀ q ∈ U, addr v q ≠ addr w p :=
          fun q hq he => h (hinj v w q p hq hp he).1
        exact (hu' _ hj).trans ((hu _ hj).trans
          (ih.2.2 w ((List.mem_cons.mp hw).resolve_left (Ne.symm h)) p hp))
  obtain ⟨hf,hu,hv⟩ := aux (List.finRange (2*n))
  exact ⟨hf,hu,fun v => hv v (by simp)⟩

end WUP.FermionicPool.LinkTable
