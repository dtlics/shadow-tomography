import WUP.FermionicPool.Table3TournamentFreqCore
import WUP.FermionicPool.Table3TournamentDecompDefs

/-! Decoding a table in increasing order. Static row labels supply the
comparison matrix. Each active row gets a population-count rank. The output
is a bank of triple membership bits and a vertex word for each rank. -/
noncomputable section
namespace WUP.FermionicPool.Tournament
open WUP.Foundations LinkTable Finset

def decodeWork (n N C D : ℕ) :=
  let test := fun d => 0+(N*((C+((N*(C+(0+1))+3*N+3*N)+1))+(d+1))+3*N+8*N)+1+1
  (N*C+3*N)+N*((2*n)^3 * test D + (2*n*test 0+3*(2*n)))

def singleDecodeWork (n : ℕ) := decodeWork n ((2*n)^3) 0 0
def groupDecodeWork (n : ℕ) := decodeWork n (2*n*(2*(2*n+2)^4))
  (0+(0+8*(2*(2*n+2)^4))) (0+(3*(2*(2*n+2)^4)+1))

namespace Decode
open Freq
variable {α : Type} {n N C D L x y : ℕ}

def equal (p : Freq.Plan x C) (hx : x ≤ N) (hy : y ≤ N) :
    Test (x = y) (C+3*N) := by
  refine ⟨p.run.bind (fun z => wordEq N (natToWord N z) (natToWord N y)),
    Nat.add_le_add p.work (wordEq_steps_le _ _ _),?_⟩
  rw [BitComp.bind_val,p.spec,wordEq_val,decide_eq_true_iff]
  refine ⟨fun h => ?_,congrArg _⟩
  simpa only [wordToNat_natToWord_of_lt (hx.trans_lt Nat.lt_two_pow_self),
    wordToNat_natToWord_of_lt (hy.trans_lt Nat.lt_two_pow_self)] using congrArg wordToNat h

def anyOf (U : Finset α) (hU : U.card ≤ N) (P : α → Prop) [DecidablePred P]
    (b : ∀ a, Test (P a) C) :
    Test (∃ a ∈ U, P a) (0+(N*C+3*N+8*N)+1+1) :=
  (noneOf U hU P b).neg.iff (by simp)

variable (U : Finset α) (A : α → Prop) [DecidablePred A]
  (lt : α → α → Prop) [DecidableRel lt]

def before (a : α) := (U.filter fun b => A b ∧ lt b a).card

lemma ordered (E : Fin L → α)
    (hE : ∀ a, a ∈ U ∧ A a ↔ ∃ j, E j = a)
    (ho : ∀ j k, lt (E j) (E k) ↔ j < k) :
    (U.filter A).card = L ∧ ∀ j : Fin L, before U A lt (E j) = j.val := by
  have inj : Function.Injective E := by
    intro j k h
    apply le_antisymm
    · apply le_of_not_gt
      intro h'
      have t := (ho _ _).mpr h'
      rw [h] at t
      exact lt_irrefl _ ((ho _ _).mp t)
    · apply le_of_not_gt
      intro h'
      have t := (ho _ _).mpr h'
      rw [h] at t
      exact lt_irrefl _ ((ho _ _).mp t)
  have hm (j : Fin L) := (hE (E j)).mpr ⟨j,rfl⟩
  constructor
  · have hh : (univ : Finset (Fin L)).card = (U.filter A).card := by
      refine Finset.card_bij (fun j _ => E j) (fun j _ => mem_filter.mpr (hm j))
        (fun _ _ _ _ h => inj h) ?_
      intro a ha
      obtain ⟨j,hj⟩ := (hE a).mp (mem_filter.mp ha)
      exact ⟨j,mem_univ _,hj⟩
    simpa using hh.symm
  intro j
  have hh : (univ : Finset (Fin j.val)).card = before U A lt (E j) := by
    unfold before
    refine Finset.card_bij (fun k _ => E (k.castLE j.isLt.le)) ?_ ?_ ?_
    · intro k _
      exact mem_filter.mpr ⟨(hm _).1,(hm _).2,(ho _ _).mpr k.isLt⟩
    · intro a _ b _ h
      exact Fin.ext (congrArg (@Fin.val L) (inj h))
    · intro a ha
      obtain ⟨hu,ha,hl⟩ := mem_filter.mp ha
      obtain ⟨k,rfl⟩ := (hE a).mp ⟨hu,ha⟩
      exact ⟨⟨k.val,(ho _ _).mp hl⟩,mem_univ _,rfl⟩
  simpa using hh.symm

def pick (j : ℕ) (a : α) := A a ∧ before U A lt a = min j N

def pickTest (hU : U.card ≤ N) (b : ∀ a, Test (A a) C) (j : ℕ) (a : α) :
    Test (pick (N := N) U A lt j a) (C+((N*(C+(0+1))+3*N+3*N)+1)) :=
  (b a).both (equal (tally U hU (fun z => A z ∧ lt z a)
    (fun z => (b z).both (fixed (lt z a))))
    ((card_le_card (filter_subset _ _)).trans hU) (min_le_right _ _))

lemma pick_iff (hU : U.card ≤ N) (E : Fin L → α)
    (hE : ∀ a, a ∈ U ∧ A a ↔ ∃ j, E j = a)
    (ho : ∀ j k, lt (E j) (E k) ↔ j < k) (j : Fin L) (P : α → Prop) :
    (∃ a ∈ U, pick (N := N) U A lt j.val a ∧ P a) ↔ P (E j) := by
  obtain ⟨hc,hr⟩ := ordered U A lt E hE ho
  have hL : L ≤ N := hc ▸ (card_le_card (filter_subset _ _)).trans hU
  unfold pick
  rw [min_eq_left (j.isLt.le.trans hL)]
  constructor
  · rintro ⟨a,hu,⟨ha,hj⟩,hp⟩
    obtain ⟨k,rfl⟩ := (hE a).mp ⟨hu,ha⟩
    rw [hr] at hj
    exact (Fin.ext hj : k = j) ▸ hp
  intro hp
  obtain ⟨hu,ha⟩ := (hE _).mpr ⟨j,rfl⟩
  exact ⟨E j,hu,⟨ha,hr j⟩,hp⟩



def run (i : Fin (2*n)) (c : BitComp ℕ) (p : ℕ → BitComp (Finset (Edge n) × ℕ)) :
    BitComp (GroupData n) :=
  c.bind fun l => (BitComp.mapFin l fun j => p j.val).map fun g =>
    ⟨l,fun j => (g j).1,fun j => if h : (g j).2 < 2*n then ⟨_,h⟩ else i⟩

lemma decode (i : Fin (2*n)) (hU : U.card ≤ N) (b : ∀ a, Test (A a) C)
    (E : Fin L → α) (hE : ∀ a, a ∈ U ∧ A a ↔ ∃ j, E j = a)
    (ho : ∀ j k, lt (E j) (E k) ↔ j < k)
    (v : α → Fin (2*n)) (G : α → Finset (Edge n))
    (hg : ∀ j, G (E j) ⊆ triplesAt n i)
    (r : ∀ a e, Test (e ∈ G a) D) :
    ∃ p : BitComp (GroupData n), p.steps ≤ decodeWork n N C D ∧
      p.val = ⟨L,fun j => G (E j),fun j => v (E j)⟩ := by
  classical
  let T := triplesAt n i
  let M (j : ℕ) := T.filter fun e => ∃ a ∈ U, pick (N := N) U A lt j a ∧ e ∈ G a
  let V (j : ℕ) := ((range (2*n)).filter fun t =>
    ∃ a ∈ U, pick (N := N) U A lt j a ∧ t < (v a).val).card
  let k := fun d => 0+(N*((C+((N*(C+(0+1))+3*N+3*N)+1))+(d+1))+3*N+8*N)+1+1
  let row (j : ℕ) : Freq.Plan (M j,V j) ((2*n)^3*k D + (2*n*k 0+3*(2*n))) :=
    (subsetMask T (card_triplesAt_le n i) (M j) (filter_subset _ _)
      (fun e => if h : e ∈ T then
        (anyOf U hU (fun a => pick (N := N) U A lt j a ∧ e ∈ G a)
          fun a => (pickTest U A lt hU b j a).both (r a e)).iff
          (by simp only [M,mem_filter,h,true_and])
        else ⟨.pure false,Nat.zero_le _,by simp [M,h]⟩)).pair
     (tally (range (2*n)) (card_range _).le _
       (fun t => anyOf U hU (fun a => pick (N := N) U A lt j a ∧ t < (v a).val)
         fun a => (pickTest U A lt hU b j a).both (fixed _)))
  have hc := (ordered U A lt E hE ho).1
  have hl : L ≤ N := hc ▸ (card_le_card (filter_subset _ _)).trans hU
  let c := (tally U hU A b).eq hc
  refine ⟨run i c.run (fun j => (row j).run),?_,?_⟩
  · rw [run,BitComp.bind_steps,c.spec,BitComp.map_steps]
    exact Nat.add_le_add c.work ((BitComp.mapFin_steps_le _ _ _ (fun _ => (row _).work)).trans
      (Nat.mul_le_mul_right _ hl))
  rw [run,BitComp.bind_val,c.spec,BitComp.map_val]
  congr 1
  · funext j
    rw [BitComp.mapFin_val,(row _).spec]
    change M j.val = _
    ext e
    rw [mem_filter,pick_iff U A lt hU E hE ho j (fun a => e ∈ G a)]
    exact and_iff_right_of_imp (fun h => hg j h)
  · funext j
    have hV : V j.val = (v (E j)).val := by
      have hh : ((range (2*n)).filter fun t =>
          ∃ a ∈ U, pick (N := N) U A lt j.val a ∧ t < (v a).val) = range (v (E j)).val := by
        ext t
        rw [mem_filter,pick_iff U A lt hU E hE ho j (fun a => t < (v a).val),
          mem_range,mem_range]
        exact and_iff_right_of_imp (fun h => h.trans (v _).isLt)
      unfold V
      rw [hh,card_range]
    simp only [BitComp.mapFin_val,(row _).spec,hV,dite_eq_left (v (E j)).isLt]

end Decode
end WUP.FermionicPool.Tournament
