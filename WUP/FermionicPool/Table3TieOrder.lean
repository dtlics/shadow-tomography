import WUP.FermionicPool.Table3TopK

namespace WUP.FermionicPool

/-- Equal keys retain their original order, even at the boundary of the shortlist. -/
def Table3TieOrder {K : ℕ} (m : Fin K → ℕ) (π : Equiv.Perm (Fin K)) : Prop :=
  ∀ i j : Fin K, i < j → m (π i) = m (π j) → π i < π j

theorem Table3TieOrder.swap {K : ℕ} {m : Fin K → ℕ} {π : Equiv.Perm (Fin K)}
    (h : Table3TieOrder m π) (a b : Fin K) (hab : b.val = a.val + 1)
    (hne : m (π a) ≠ m (π b)) :
    Table3TieOrder m ((Equiv.swap a b).trans π) := by
  intro i j hij he
  change m (π (Equiv.swap a b i)) = m (π (Equiv.swap a b j)) at he
  apply h _ _ _ he
  by_cases ia : i = a
  · subst i
    by_cases jb : j = b
    · subst j
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at he
      exact (hne he.symm).elim
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hij) jb]
      omega
  by_cases ib : i = b
  · subst i
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (show j ≠ a by omega) (ne_of_gt hij)]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne ia ib]
  by_cases ja : j = a
  · subst j
    rw [Equiv.swap_apply_left]
    omega
  by_cases jb : j = b
  · subst j
    rw [Equiv.swap_apply_right]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne ja jb]
  exact hij

theorem Table3TieOrder.mergeSort {K : ℕ} {m : Fin K → ℕ} {π : Equiv.Perm (Fin K)}
    (h : Table3TieOrder m π)
    (hs : ∀ i j : Fin K, i ≤ j → m (π j) ≤ m (π i)) :
    List.ofFn π = (List.finRange K).mergeSort (fun i j => decide (m j ≤ m i)) := by
  let cmp := fun i j => decide (m j ≤ m i)
  let tie := fun i j => m i = m j → i < j
  have ht : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    simp only [cmp, decide_eq_true_eq]
    exact fun _ _ _ h1 h2 => h2.trans h1
  have hall : ∀ a b, (cmp a b || cmp b a) = true := by
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have hstable : ∀ l : List (Fin K), l.Pairwise tie → (l.mergeSort cmp).Pairwise tie := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hp
      obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hp
      obtain ⟨u,v,huv,hrest,hlt⟩ := List.mergeSort_cons ht hall a l
      have hh := ih hl
      rw [hrest, List.pairwise_append] at hh
      rw [huv, List.pairwise_append, List.pairwise_cons]
      refine ⟨hh.1, ⟨?_, hh.2.1⟩, ?_⟩
      · intro b hb
        apply ha
        apply (List.mergeSort_perm l cmp).mem_iff.mp
        rw [hrest]
        exact List.mem_append_right _ hb
      · intro b hb c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · have hlt' := hlt b hb
          simp only [cmp, Bool.not_eq_true', decide_eq_false_iff_not] at hlt'
          intro he
          exact (hlt' he.le).elim
        · exact hh.2.2 b hb c hc
  have hperm : (List.ofFn π).Perm (List.finRange K) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr π.injective) (List.nodup_finRange K)).mpr
    exact fun x => ⟨fun _ => List.mem_finRange x, fun _ => List.mem_ofFn.mpr (π.surjective x)⟩
  have hf : (List.finRange K).Pairwise tie := by
    rw [← List.ofFn_id, List.pairwise_ofFn]
    exact fun _ _ hij _ => hij
  have hout := (List.pairwise_mergeSort ht hall (List.finRange K)).and (hstable _ hf)
  refine List.Perm.eq_of_pairwise ?_ ?_ hout (hperm.trans (List.mergeSort_perm _ _).symm)
  · intro a b _ _ hab hba
    have h1 : m b ≤ m a := of_decide_eq_true hab.1
    have h2 : m a ≤ m b := of_decide_eq_true hba.1
    exact (lt_asymm (hab.2 (le_antisymm h2 h1)) (hba.2 (le_antisymm h1 h2))).elim
  · rw [List.pairwise_ofFn]
    exact fun i j hij => ⟨decide_eq_true (hs i j hij.le), h i j hij⟩

end WUP.FermionicPool
