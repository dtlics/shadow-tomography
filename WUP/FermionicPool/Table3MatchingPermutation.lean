import WUP.FermionicPool.Table3GroupRouting

/-! Recover the one-hot permutation matrix from stored Fisher–Yates digits.
The candidate swap uses a charged binary selector. Its candidate matrices
are fixed wirings of the matrix of the suffix. -/
namespace WUP.FermionicPool.MatchPack
open WUP.Foundations GroupRouting
variable {m : ℕ}

def suffix (u : FisherYatesTuple (m+1)) : FisherYatesTuple m :=
  fun i => ⟨(u i.succ).val, by have := (u i.succ).isLt; dsimp at this; omega⟩

def extend (x : Fin m → BitWord m) (d i j : Fin (m+1)) : Bool :=
  Fin.cases (decide (d = j)) (fun k =>
    Fin.cases false (fun a => x k a) (Equiv.swap 0 d j)) i

lemma extend_spec (π : Equiv.Perm (Fin m)) (d i j : Fin (m+1)) :
    extend (fun k a => decide (π k = a)) d i j =
      decide (Equiv.Perm.decomposeFin.symm (d,π) i = j) := by
  cases i using Fin.cases with
  | zero => simp [extend,Equiv.Perm.decomposeFin_symm_apply_zero]
  | succ k =>
    simp only [extend,Fin.cases_succ, Equiv.Perm.decomposeFin_symm_apply_succ]
    have h : Equiv.swap 0 d (π k).succ = j ↔ (π k).succ = Equiv.swap 0 d j :=
      (Equiv.swap 0 d).apply_eq_iff_eq_symm_apply
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,h]
    cases Equiv.swap 0 d j using Fin.cases <;> simp

def fromDigits : (m : ℕ) → FisherYatesTuple m → BitComp (Fin m → BitWord m)
  | 0, _ => BitComp.pure Fin.elim0
  | m+1, u =>
    (fromDigits m (suffix u)).bind fun x =>
      BitComp.mapFin (m+1) fun i =>
        select (fun d j => extend x d i j) (natToWord (m+1) (u 0).val)

lemma fromDigits_val (u : FisherYatesTuple m) :
    (fromDigits m u).val = fun i j => decide (fisherYatesEquiv m u i = j) := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    funext i j
    rw [fromDigits, BitComp.bind_val, ih, BitComp.mapFin_val]
    let d : Fin (m+1) := u 0
    have h := select_spec (fun a b => extend (fun k t => decide (fisherYatesEquiv m (suffix u) k = t)) a i b) d
    exact (congrFun h j).trans (extend_spec _ _ _ _)

lemma fromDigits_steps (u : FisherYatesTuple m) :
    (fromDigits m u).steps ≤ 5*m^5 := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [fromDigits,BitComp.bind_steps]
    refine le_trans (Nat.add_le_add (ih _) (BitComp.mapFin_steps_le _ _ _
      (fun _ => select_steps _ _))) ?_
    ring_nf
    omega

end WUP.FermionicPool.MatchPack
