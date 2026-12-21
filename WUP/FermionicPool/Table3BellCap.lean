import WUP.FermionicPool.Table3BellRouting

/-! Exact cap and abort logic for row two. Every admitted triple needs enough
matching slots. Counts use bounded-width ripple addition, comparisons use
a statically clipped cutoff, and no decision inspects a real-valued score. -/
namespace WUP.FermionicPool
open WUP.Foundations
noncomputable section

namespace BellRouting
variable {N n : ℕ}

def low (k : ℕ) (b : BitWord N) : BitComp Bool :=
  let w := N+2
  (accum fun j => wordMux w (b j) (natToWord w 1) (natToWord w 0)).bind fun z =>
    bitLt w z (natToWord w (min (N+1) k))

def lowCost (N : ℕ) := N * ((N+2)+5*(N+2)) + 8*(N+2)

lemma low_steps (k : ℕ) (b : BitWord N) : (low k b).steps ≤ lowCost N := by
  simp only [low, BitComp.bind_steps]
  exact Nat.add_le_add (accum_steps _ _ fun t => (wordMux_steps _ _ _ _).le) (bitLt_steps_le _ _ _)

lemma low_spec (k : ℕ) (b : BitWord N) :
    (low k b).val = true ↔ (Finset.univ.filter (fun j => b j)).card < k := by
  let w := N+2
  let f := fun j => wordMux w (b j) (natToWord w 1) (natToWord w 0)
  have hpow : N+2 < 2^w := Nat.lt_two_pow_self
  have hs : ∑ j, wordToNat (f j).val = (Finset.univ.filter (fun j => b j)).card := by
    have hv (j) : wordToNat (f j).val = if b j then 1 else 0 := by
      unfold f
      rw [wordMux_val]
      split <;> exact wordToNat_natToWord_of_lt (by omega)
    simp [hv]
  have hc : (Finset.univ.filter (fun j => b j)).card ≤ N := by
    simpa using Finset.card_le_univ (Finset.univ.filter (fun j => b j))
  change (bitLt w (accum f).val (natToWord w (min (N+1) k))).val = true ↔ _
  rw [bitLt_val, decide_eq_true_eq, wordToNat_natToWord_of_lt (by omega : min (N+1) k < 2^w),
    accum_val f (by omega), hs]
  omega

def wires {α : Type} (U : Finset α) (b : ↥U → Bool) : BitWord (Fintype.card ↥U) :=
  fun j => b ((Fintype.equivFin ↥U).symm j)

lemma wires_card {α : Type} (U : Finset α) (b : ↥U → Bool)
    (S : Finset α) (hs : S ⊆ U) (hb : ∀ x, b x = true ↔ x.val ∈ S) :
    (Finset.univ.filter (fun j => wires U b j)).card = S.card := by
  classical
  let e := Fintype.equivFin ↥U
  refine Finset.card_bij (fun j _ => (e.symm j).val) ?_ ?_ ?_
  · intro j hj
    exact (hb _).mp (Finset.mem_filter.mp hj).2
  · intro a _ b _ h
    exact e.symm.injective (Subtype.ext h)
  · intro y hy
    let x : ↥U := ⟨y,hs hy⟩
    refine ⟨e x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · change b (e.symm (e x)) = true
      rw [Equiv.symm_apply_apply]
      exact (hb x).mpr hy
    · rw [Equiv.symm_apply_apply]

end BellRouting

open BellRouting GroupRouting
variable {n : ℕ}

def bellCap (i : Fin (2*n)) (singCap sShots Tcap : ℕ)
    (sing : ↥(singletonsAt n i) → Bool) (trip : ↥(triplesAt n i) → Bool)
    (grp : Fin Tcap → ↥(triplesAt n i) → Bool) : BitComp Bool :=
  let e := Fintype.equivFin ↥(triplesAt n i)
  let reject := fun j => (low sShots (fun t => grp t (e.symm j))).bind (bAnd (trip (e.symm j)))
  (low (singCap+1) (wires _ sing)).bind fun ok =>
    (anyGate _ reject).bind fun bad => (bNot bad).bind (bAnd ok)

def bellCapSteps (n Tcap : ℕ) :=
  lowCost (2*n) + ((2*n)^3 * (lowCost Tcap + 1 + 1) + (1 + 1))

lemma bellCapSteps_mono {n t t' : ℕ} (h : t ≤ t') :
    bellCapSteps n t ≤ bellCapSteps n t' := by
  unfold bellCapSteps lowCost
  gcongr

theorem bellCap_steps (i : Fin (2*n)) (singCap sShots Tcap : ℕ)
    (sing : ↥(singletonsAt n i) → Bool) (trip : ↥(triplesAt n i) → Bool)
    (grp : Fin Tcap → ↥(triplesAt n i) → Bool) :
    (bellCap i singCap sShots Tcap sing trip grp).steps ≤ bellCapSteps n Tcap := by
  let e := Fintype.equivFin ↥(triplesAt n i)
  let reject := fun j => (low sShots (fun t => grp t (e.symm j))).bind (bAnd (trip (e.symm j)))
  have hs : Fintype.card ↥(singletonsAt n i) ≤ 2*n := by simpa using card_singletonsAt_le n i
  have ht : Fintype.card ↥(triplesAt n i) ≤ (2*n)^3 := by simpa using card_triplesAt_le n i
  have hb := anyGate_steps reject (lowCost Tcap + 1)
    (fun j => Nat.add_le_add_right (low_steps sShots (fun t => grp t (e.symm j))) 1)
  refine Nat.add_le_add ((low_steps _ _).trans ?_) (Nat.add_le_add (hb.trans ?_) le_rfl)
  · unfold lowCost
    gcongr
  · exact Nat.mul_le_mul_right _ ht

theorem bellCap_spec (i : Fin (2*n)) (singCap sShots Tcap : ℕ)
    (sing : ↥(singletonsAt n i) → Bool) (trip : ↥(triplesAt n i) → Bool)
    (grp : Fin Tcap → ↥(triplesAt n i) → Bool)
    (Ssing Strip : Finset (Finset (Fin (2*n)))) (G : Fin Tcap → Finset (Finset (Fin (2*n))))
    (hs : Ssing ⊆ singletonsAt n i) (ht : Strip ⊆ triplesAt n i)
    (hsing : ∀ x, sing x = true ↔ x.val ∈ Ssing)
    (htrip : ∀ x, trip x = true ↔ x.val ∈ Strip)
    (hgrp : ∀ s e, grp s e = true ↔ e.val ∈ G s) :
    (bellCap i singCap sShots Tcap sing trip grp).val = true ↔
      Ssing.card ≤ singCap ∧
      ∀ e ∈ Strip, sShots ≤ (Finset.univ.filter (fun s : Fin Tcap => e ∈ G s)).card := by
  let e := Fintype.equivFin ↥(triplesAt n i)
  let reject := fun j => (low sShots (fun t => grp t (e.symm j))).bind (bAnd (trip (e.symm j)))
  have bad (j) : (reject j).val = true ↔
      (e.symm j).val ∈ Strip ∧ (Finset.univ.filter (fun s => (e.symm j).val ∈ G s)).card < sShots := by
    simp only [reject,BitComp.bind_val,bAnd,Bool.and_eq_true,htrip,low_spec,hgrp]
  have hbad : (anyGate _ reject).val ≠ true ↔
      ∀ a ∈ Strip, sShots ≤ (Finset.univ.filter (fun s => a ∈ G s)).card := by
    simp only [Ne,anyGate_spec,bad,not_exists,not_and,not_lt]
    constructor
    · intro h a ha
      let x : ↥(triplesAt n i) := ⟨a,ht ha⟩
      have hh := h (e x)
      rw [Equiv.symm_apply_apply] at hh
      exact hh ha
    · intro h j
      exact h _
  unfold Ne at hbad
  change ((low (singCap+1) (wires _ sing)).val && !(anyGate _ reject).val) = true ↔ _
  rw [Bool.and_eq_true,low_spec,wires_card _ _ Ssing hs hsing,Nat.lt_succ_iff,
    Bool.not_eq_true', ← Bool.not_eq_true, hbad]

end
end WUP.FermionicPool

