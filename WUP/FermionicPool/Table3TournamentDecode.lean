import WUP.FermionicPool.Table3TournamentDecodeCore

/-! Static banks for singleton triples and flattened vertex/color labels.
The latter compare the incoming color word to the one-based label, reserving
zero for absent pairs. In both banks the active rows are ranked by Decode. -/
noncomputable section
namespace WUP.FermionicPool.Tournament
open WUP.Foundations LinkTable Finset Freq
variable {n : ℕ}

private lemma enum_lt {α : Type} [LinearOrder α] (S : Finset α) (j k : Fin S.card) :
    (enumerate S j).val < (enumerate S k).val ↔ j < k :=
  (S.orderIsoOfFin rfl).lt_iff_lt

theorem singleDecode (hn : 1 ≤ n) (i : Fin (2*n)) (S : Finset (Edge n))
    (hs : S ⊆ triplesAt n i) (_h : S.card < n) :
    ∃ P : BitComp (GroupData n), P.steps ≤ singleDecodeWork n ∧ P.val = singletonData hn S := by
  let E := @enumerate _ (edgeOrder n) S
  let v (a : Edge n) : Fin (2*n) := if h : a.Nonempty then a.min' h else ⟨0,by omega⟩
  let lt (a b : Edge n) := a.sort (· ≤ ·) < b.sort (· ≤ ·)
  refine Decode.decode (triplesAt n i) (fun a => a ∈ S) lt i (card_triplesAt_le n i)
    (fun a => fixed _) (fun j => (E j).val) ?_ ?_ v (fun a => {a}) ?_ (fun a e => fixed _)
  · intro a
    constructor
    · intro ha
      exact ⟨E.symm ⟨a,ha.2⟩,congrArg Subtype.val (E.apply_symm_apply _)⟩
    · rintro ⟨j,rfl⟩
      exact ⟨hs (E j).property,(E j).property⟩
  · exact @enum_lt _ (edgeOrder n) S
  · intro j
    exact singleton_subset_iff.mpr (hs (E j).property)

private lemma flat_lt (d : Fin (2*n) → ℕ) (j k : Fin (∑ v, 2*d v)) :
    [(flatEnum d j).1.val,(flatEnum d j).2.val] <
      [(flatEnum d k).1.val,(flatEnum d k).2.val] ↔ j < k := by
  let Idx := Σ v, Fin (2*d v)
  let _ : LinearOrder Idx := LinearOrder.lift' (fun t => [t.1.val, t.2.val]) (by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simp only [List.cons.injEq, and_true] at h
    have : i = k := Fin.ext h.1
    subst k
    exact congrArg (Sigma.mk i) (Fin.ext h.2))
  let U : Finset Idx := Finset.univ
  have h : (∑ v, 2 * d v) = U.card := by simp [U, Idx, Fintype.card_sigma]
  exact enum_lt U (finCongr h j) (finCongr h k)

private def colorTest (i : Fin (2*n)) (S : Finset (Edge n)) (m : ColorWords n)
    (hs : S ⊆ triplesAt n i) (hm : ∀ v p, p.card = 2 → m v p ≤ 2*(2*n+2)^4)
    (v : Fin (2*n)) (k : Fin (2*(2*n+2)^4)) (e : Edge n) :
    Test (e ∈ readGroup S m v k.val) (0+(3*(2*(2*n+2)^4)+1)) := by
  by_cases he : e ∈ triplesAt n i ∧ v ∈ e
  · have hc : (e.erase v).card = 2 := by
      rw [card_erase_of_mem he.2,(triplesAt_mem_iff.mp he.1).1]
    have eq : Test (m v (e.erase v) = k.val + 1) (3*(2*(2*n+2)^4)) := by
      simpa only [zero_add] using
        Decode.equal (constNat _) (hm _ _ hc) (show k.val+1 ≤ _ from k.isLt)
    exact ((fixed (e ∈ S)).both eq).iff (by simp [readGroup,he.2])
  · refine ⟨.pure false,Nat.zero_le _,?_⟩
    have h : e ∉ readGroup S m v k.val := fun h =>
      he ⟨hs (mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    simp [h]

theorem groupDecode (i : Fin (2*n)) (S : Finset (Edge n)) (d : Fin (2*n) → ℕ)
    (m : ColorWords n) (hs : S ⊆ triplesAt n i) (hd : ∀ v, d v ≤ (2*n+2)^4)
    (hm : ∀ v p, p.card = 2 → m v p ≤ 2*(2*n+2)^4) :
    ∃ P : BitComp (GroupData n), P.steps ≤ groupDecodeWork n ∧ P.val = readGroups S d m := by
  let W := 2*(2*n+2)^4
  let X := Fin (2*n) × Fin W
  let U : Finset X := univ
  have hu : U.card ≤ 2*n*W := by simp [U,X]
  have hd' (v) : 2*d v ≤ W := Nat.mul_le_mul_left _ (hd v)
  let E (j : Fin (∑ v, 2*d v)) : X :=
    ((flatEnum d j).1,(flatEnum d j).2.castLE (hd' _))
  let lt (a b : X) := [a.1.val,a.2.val] < [b.1.val,b.2.val]
  refine Decode.decode U (fun a => a.2.val < 2*d a.1) lt i hu
    (fun a => Freq.Plan.lt (constNat _) (constNat _) a.2.isLt.le (hd' a.1))
    E ?_ (flat_lt d) Prod.fst (fun a => readGroup S m a.1 a.2.val)
    (fun j => (filter_subset _ _).trans hs)
    (fun a => colorTest i S m hs hm a.1 a.2)
  rintro ⟨v,k⟩
  constructor
  · rintro ⟨_,hk⟩
    refine ⟨(flatEnum d).symm ⟨v,⟨k.val,hk⟩⟩,?_⟩
    unfold E
    rw [Equiv.apply_symm_apply]
    rfl
  · rintro ⟨j,h⟩
    have h₁ : (flatEnum d j).1 = v := congrArg Prod.fst h
    have h₂ : (flatEnum d j).2.val = k.val := congrArg (fun a : X => a.2.val) h
    exact ⟨mem_univ _,show k.val < 2*d v by rw [← h₂,← h₁]; exact (flatEnum d j).2.isLt⟩

end WUP.FermionicPool.Tournament
