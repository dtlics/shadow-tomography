import WUP.PauliTomography.UniformPairInvariantCore
import WUP.PauliTomography.UniformPairRetryCore
import WUP.PauliTomography.UniformRetryCost
import WUP.PauliTomography.UniformPairPolyBase

/-! Assignment lanes of the paired retry controller. Saved groups are immutable.
A descriptor is a group number and a within-group position. The group table
is copied by reference, so no field arithmetic is performed on a merge. -/
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations UniformRetry
noncomputable section
set_option maxHeartbeats 1200000
variable {U n m : ℕ}

namespace Move

def width (s : DetPairRetryState n m) :=
  Finset.univ.sup fun g : Fin s.groups.length => (s.groups.get g).1

def extent (s : DetPairRetryState n m) := 8 + n + m + s.groups.length + width s

lemma extent_le {s : DetPairRetryState n m} (hn : n ≤ U) (hm : m ≤ U)
    (hs : Sized U U s) : extent s ≤ 8+4*U := by
  have hw : width s ≤ U := Finset.sup_le fun i _ => (hs.1.2 i).1
  have hg := hs.2
  unfold extent
  omega

def cell (s : DetPairRetryState n m) (i : Fin m) (grp : Bool) : ℕ :=
  if h : i ∈ s.active then
    if grp then (s.assign i h).1.val else (s.assign i h).2.val
  else 0

lemma cell_bound (s : DetPairRetryState n m) (i : Fin m) (b : Bool) :
    cell s i b ≤ extent s := by
  unfold cell extent
  split
  next h =>
    have hg := (s.assign i h).1.isLt
    have hp := (s.assign i h).2.isLt
    have hw : (s.groups.get (s.assign i h).1).1 ≤ width s :=
      Finset.le_sup (f := fun g => (s.groups.get g).1) (Finset.mem_univ _)
    split <;> omega
  next => omega

def lanes (c x y a : ℕ) : ℕ → ℕ
  | 0 => c
  | 1 => x
  | 2 => y
  | 3 => a
  | _ => 0

def pick : NatExpr := .mux (.load 0) (.load 1) (.add (.load 2) (.load 3))

def route (k c x y a : ℕ) := runRoute k k (lanes c x y a) pick

lemma pick_size {k : ℕ} (_hk : 8 ≤ k) : pick.size ≤ routeRegs k := by
  simp only [pick,NatExpr.size,routeRegs,gateBudget]
  omega

lemma route_spec {k c x y a : ℕ} (hk : 8 ≤ k)
    (hc : c ≤ k) (hx : x ≤ k) (hy : y ≤ k) (ha : a ≤ k) :
    route k c x y a = if c ≠ 0 then x else y+a := by
  have hp : 2*k ≤ k*(k+1)+1 := by nlinarith
  have hm : ∀ j, lanes c x y a j ≤ k+1 := by
    intro j
    unfold lanes
    split <;> omega
  unfold route
  rw [runRoute_eq (e:=pick) hm ⟨pick_size hk,?_,?_⟩]
  · rfl
  · simp only [pick,NatExpr.peak,NatExpr.eval,lanes]
    split_ifs <;> omega
  · simp only [pick,NatExpr.span]; omega

def rank (s : DetPairRetryState n m) (i : Fin m) :=
  runRoute (extent s) (extent s) (packet s.active (fun _ : Fin m => false))
    (before (left (M:=m)) i.val)

lemma rank_size (s : DetPairRetryState n m) (i : Fin m) :
    (before (left (M:=m)) i.val).size ≤ routeRegs (extent s) := by
  have hb := before_bounds (N:=m) (fun j => j.isLt)
    (packet_left s.active (fun _ : Fin m => false)) i.val
  have hm : m ≤ extent s := by unfold extent; omega
  have ha : m*2 ≤ extent s*(1+extent s*2+6) := by gcongr; omega
  refine hb.2.1.trans ?_
  unfold routeRegs gateBudget
  omega

lemma rank_spec (s : DetPairRetryState n m) (i : Fin m) (hi : i ∈ s.active) :
    rank s i = (s.active.pauliActiveOrder ⟨i,hi⟩).val := by
  have hm : m ≤ extent s := by unfold extent; omega
  have hf := packet_left s.active (fun _ : Fin m => false)
  have hb := before_bounds (N:=m) (fun j => j.isLt) hf i.val
  unfold rank
  have hmem : ∀ j, packet s.active (fun _ : Fin m => false) j ≤ extent s + 1 :=
    fun j => (packet_le _ _ _).trans (by omega)
  have hpeak := hb.2.2.trans (show m ≤ extent s * (extent s+1) + 1 by nlinarith)
  rw [runRoute_eq (M:=extent s) (e:=before (left (M:=m)) i.val) hmem ⟨rank_size s i,hpeak,hb.1.trans hm⟩]
  exact before_rank hf i hi

def price (k : ℕ) (e : NatExpr) :=
  NatExpr.syntaxNodes (routeMachine k k e) + sramWorstBitOps (routeMachine k k e) +
    (k + routeRegs k + 1)*routeWidth k k

lemma price_le {k p : ℕ} {e : NatExpr} (h : k ≤ p) (he : e.size ≤ routeRegs k) :
    price k e ≤ gatePrice p := route_price h (by omega) he

end Move

open Move

/-- Copy the group directory, route two assignment lanes, activity and the
tally source for each row, and emit the surviving indices. Inclusion itself
is already charged by the activity controller. -/
def restrictWork (st : DetPairRetryState n m) (S : Finset (Fin m)) :=
  (st.groups.length + 4*m + S.card) * price (extent st) pick

def mergeWork (s t : DetPairRetryState n m) :=
  (s.groups.length + t.groups.length + 4*m) * price (extent s + extent t) pick

/-- At a leaf a rank scan locates each active row in the compact bundle.
Allow two assignment lanes, two tally references, a label reference, a pilot
reference, the activity and vote destinations, plus the saved directory. -/
def baseWork (st : DetPairRetryState n m) :=
  (st.groups.length + 8*m) * price (extent st) pick +
    ∑ i : Fin m, price (extent st) (before (left (M:=m)) i.val)

/-- Persistent pointers have two words, the creation frame and a local slot.
A quarter copies at most three group directories and two sets of tally
references. Eight double-word rows per position cover these and leaf routing. -/
def pointerExtent (U : ℕ) := 8 + 3*U^3 + U

def pointerWork (U : ℕ) := 16*U * gatePrice (pointerExtent U)

def moveBudget (U : ℕ) := (12*U) * gatePrice (2*(8+4*U)) + pointerWork U

lemma pointer_copy {R : ℕ} (h : 2^R ≤ U) (frame slot : ℕ) (hf : frame ≤ 3*8^R)
    (hs : slot ≤ U) :
    let k := pointerExtent U
    route k 1 frame 0 0 = frame ∧ route k 1 slot 0 0 = slot ∧
      (8*U)*(price k pick + price k pick) ≤ pointerWork U := by
  intro k
  have hk : 8 ≤ k := by unfold k pointerExtent; omega
  have hb : 8^R ≤ U^3 := by
    rw [show (8:ℕ) = 2^3 by decide, ← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h 3
  have h1 : frame ≤ k := by unfold k pointerExtent; omega
  have h2 : slot ≤ k := by unfold k pointerExtent; omega
  have hh := price_le (le_refl k) (pick_size hk)
  rw [route_spec (c:=1) (y:=0) (a:=0) hk (by omega) h1 (by omega) (by omega),
      route_spec (c:=1) (y:=0) (a:=0) hk (by omega) h2 (by omega) (by omega)]
  refine ⟨ite_eq_left (by decide),ite_eq_left (by decide),?_⟩
  rw [← two_mul,← mul_assoc,show (8:ℕ)*U*2 = 16*U by omega]
  exact Nat.mul_le_mul_left _ hh

lemma moveBudget_poly : Poly moveBudget := by
  have hp : Poly gatePrice := by
    have hr : Poly routeRegs := by unfold routeRegs gateBudget; pair_poly
    have hw : Poly (fun k => routeWidth k (3*k+4)) := by unfold routeWidth; pair_poly
    have x := Poly.id
    have c := Poly.const
    have t := ((c 3).mul x).add (c 4)
    exact (((c 7).mul hr).add (hr.mul ((c 40).mul (((t.add hw).add (c 2)).pow 2)))).add
      (((t.add hr).add (c 1)).mul hw)
  have p1 : Poly (fun u => 2*(8+4*u)) := by pair_poly
  have p2 : Poly pointerExtent := by unfold pointerExtent; pair_poly
  exact (((Poly.const 12).mul Poly.id).mul (hp.comp p1)).add
    (((Poly.const 16).mul Poly.id).mul (hp.comp p2))

lemma baseWork_room {st : DetPairRetryState n m} (hn : n ≤ U) (hm : m ≤ U)
    (hs : Sized U U st) : baseWork st + pointerWork U ≤ moveBudget U := by
  unfold moveBudget
  apply Nat.add_le_add_right
  have hk := extent_le hn hm hs
  have hp : extent st ≤ 2*(8+4*U) := by omega
  have h := hs.2
  have h1 := price_le hp (pick_size (by unfold extent; omega))
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => price_le hp (rank_size st i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

lemma quarterWork_room {st s t : DetPairRetryState n m} (hn : n ≤ U) (hm : m ≤ U)
    (hst : Sized U U st) (hs : Sized U U s) (ht : Sized U U t) (S : Finset (Fin m)) :
    restrictWork st S + mergeWork s t + pointerWork U ≤ moveBudget U := by
  unfold moveBudget
  apply Nat.add_le_add_right
  have hk := extent_le hn hm hst
  have hs' := extent_le hn hm hs
  have ht' := extent_le hn hm ht
  have hp : extent st ≤ 2*(8+4*U) := by omega
  have hq : extent s + extent t ≤ 2*(8+4*U) := by omega
  have h1 := price_le hp (pick_size (by unfold extent; omega))
  have h2 := price_le hq (pick_size (by unfold extent; omega))
  have hm' : S.card ≤ m := S.card_le_univ.trans_eq (Fintype.card_fin _)
  have hg₀ := hst.2
  have hg₁ := hs.2
  have hg₂ := ht.2
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

lemma baseWork_le {st : DetPairRetryState n m} (hn : n ≤ U) (hm : m ≤ U)
    (hs : Sized U U st) : baseWork st ≤ moveBudget U := by
  exact (Nat.le_add_right _ _).trans (baseWork_room hn hm hs)

lemma quarterWork_le {st s t : DetPairRetryState n m} (hn : n ≤ U) (hm : m ≤ U)
    (hst : Sized U U st) (hs : Sized U U s) (ht : Sized U U t) (S : Finset (Fin m)) :
    restrictWork st S + mergeWork s t ≤ moveBudget U := by
  exact (Nat.le_add_right _ _).trans (quarterWork_room hn hm hst hs ht S)

end
end WUP.PauliTomography.UniformPair
