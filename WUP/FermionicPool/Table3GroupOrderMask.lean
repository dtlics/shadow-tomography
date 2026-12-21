import WUP.FermionicPool.Table3GroupOrder
import WUP.FermionicPool.Table3TournamentDecodeCore
import WUP.FermionicPool.Table3GroupRouting

/-! Packing a masked bank of supports for the adaptive groups of Table 3.
The ambient set T and its order are fixed before any outcomes. The only
adaptive input is a bank of membership bits indexed by T. Comparisons of
static labels are wiring. Prefix population counts and equality tests
select the rows and route the measured bits back to the static bank. -/
noncomputable section
namespace WUP.FermionicPool.GroupOrder
open WUP.Foundations LinkTable Tournament Tournament.Freq Finset

set_option maxHeartbeats 1100000
variable {n N k : ℕ} (i : Fin (2*n)) (S : Finset (Edge n))

def traversal := @enumerate _ (edgeOrder n) S
def book := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
def slots := (traversal S).trans (book S).symm
def physical (r : Fin S.card) := insert i (traversal S r).val
def logical (r : Fin S.card) := insert i (book S r).val

theorem physical_eq : physical i S = logical i S ∘ slots S := by
  funext r
  simp [physical,logical,slots]

theorem slot_inverse (e : ↥S) :
    (slots S).symm ((book S).symm e) = (traversal S).symm e := by
  simp [slots]

private def earlier (x y : Edge n) := x.sort (· ≤ ·) < y.sort (· ≤ ·)
private instance : DecidableRel (@earlier n) := fun a b => by unfold earlier; infer_instance

private lemma enum_lt {α : Type} [LinearOrder α] (U : Finset α) (j k : Fin U.card) :
    (enumerate U j).val < (enumerate U k).val ↔ j < k :=
  (U.orderIsoOfFin rfl).lt_iff_lt

private lemma ordered (a b : Fin S.card) :
    earlier (traversal S a).val (traversal S b).val ↔ a < b :=
  @enum_lt _ (edgeOrder n) S a b

variable (T : Finset (Edge n)) (signal : ↥T → Bool)

def active (e : Edge n) : Prop := (if h : e ∈ T then signal ⟨e,h⟩ else false) = true
instance : DecidablePred (active T signal) := fun e => by unfold active; infer_instance

def status (e : Edge n) : Test (active T signal e) 0 :=
  ⟨.pure (if h : e ∈ T then signal ⟨e,h⟩ else false),le_rfl,Iff.rfl⟩

def pickCost (N : ℕ) := 0 + ((N*(0+(0+1))+3*N+3*N)+1)
def bitCost (N : ℕ) := 0 + (N*(pickCost N + (0+1)) + 3*N + 8*N) + 1 + 1
def packCost (n N : ℕ) := (N*0+3*N) + N*(2*n*bitCost N)
def readCost (N : ℕ) := N*(N*(pickCost N + 1 + 1))

variable (hT : T.card ≤ N)

open scoped Classical

def present (j : ℕ) (x : Fin (2*n)) : Prop :=
  ∃ e ∈ T, Decode.pick (N := N) T (active T signal) earlier j e ∧ x ∈ insert i e

def row (bound : T.card ≤ N) (j : ℕ) :
    Plan (Finset.univ.filter (fun x => present (N:=N) i T signal j x)) (2*n*bitCost N) :=
  subsetMask Finset.univ (by simp) _ (filter_subset _ _)
    (fun x => (Decode.anyOf T bound _ fun e =>
      (Decode.pickTest T (active T signal) earlier bound (status T signal) j e).both
        (fixed (x ∈ insert i e))).iff (by simp [present]))

structure Bank (n : ℕ) where
  size : ℕ
  groups : Fin size → Edge n

def pack (bound : T.card ≤ N) : BitComp (Bank n) :=
  (tally T bound (active T signal) (status T signal)).run.bind fun l =>
    (BitComp.mapFin l fun j => (row i T signal bound j.val).run).map fun g => ⟨l,g⟩

theorem pack_steps (bound : T.card ≤ N) :
    (pack i T signal bound).steps ≤ packCost n N := by
  let c := tally T bound (active T signal) (status T signal)
  have hl : c.run.val ≤ N := c.spec.le.trans ((card_filter_le _ _).trans bound)
  exact Nat.add_le_add c.work ((BitComp.mapFin_steps_le _ _ _ (fun j =>
    (row i T signal bound j.val).work)).trans (Nat.mul_le_mul_right _ hl))

variable (hs : S ⊆ T) (he : ∀ e : ↥T, signal e = true ↔ e.val ∈ S)
include hs he

private theorem cover (e : Edge n) :
    e ∈ T ∧ active T signal e ↔ ∃ j, (traversal S j).val = e := by
  constructor
  · rintro ⟨hm,hb⟩
    have ha : signal ⟨e,hm⟩ = true := by simpa [active,hm] using hb
    exact ⟨(traversal S).symm ⟨e,(he _).mp ha⟩,
      congrArg Subtype.val ((traversal S).apply_symm_apply _)⟩
  · rintro ⟨j,rfl⟩
    have hm := hs (traversal S j).property
    exact ⟨hm,by simp [active,hm,he]⟩

theorem pack_val (bound : T.card ≤ N) :
    (pack i T signal bound).val = ⟨S.card,physical i S⟩ := by
  have hc := (Decode.ordered T (active T signal) earlier _ (cover S T signal hs he)
    (ordered S)).1
  rw [pack, BitComp.bind_val,Plan.spec,hc,BitComp.map_val]
  congr 1
  funext j
  rw [BitComp.mapFin_val,Plan.spec]
  ext x
  rw [mem_filter, and_iff_right (mem_univ _)]
  exact Decode.pick_iff T (active T signal) earlier bound _ (cover S T signal hs he)
    (ordered S) j (fun e => x ∈ insert i e)

omit hs he in
def read (bound : T.card ≤ N) (y : BitWord k) (e : Edge n) : BitComp Bool :=
  GroupRouting.anyGate k fun j =>
    (Decode.pickTest T (active T signal) earlier bound (status T signal) j.val e).run.bind
      fun hit => bAnd hit (y j)

omit hs he in
theorem read_steps (bound : T.card ≤ N) (y : BitWord k) (e : Edge n) :
    (read T signal bound y e).steps ≤ k*(pickCost N+1+1) :=
  GroupRouting.anyGate_steps _ _ fun j =>
    Nat.add_le_add (Decode.pickTest T (active T signal) earlier bound (status T signal)
      j.val e).work le_rfl

theorem read_val (bound : T.card ≤ N) (y : BitWord S.card) (e : ↥S) :
    (read T signal bound y e.val).val = y ((traversal S).symm e) := by
  have hr := (Decode.ordered T (active T signal) earlier _ (cover S T signal hs he)
    (ordered S)).2 ((traversal S).symm e)
  rw [Equiv.apply_symm_apply] at hr
  have ha := ((cover S T signal hs he e.val).mpr
    ⟨(traversal S).symm e,congrArg Subtype.val ((traversal S).apply_symm_apply _)⟩).2
  apply Bool.eq_iff_iff.mpr
  rw [read,GroupRouting.anyGate_spec]
  have hle (j : Fin S.card) : j.val ≤ N :=
    j.isLt.le.trans ((card_le_card hs).trans bound)
  simp only [BitComp.bind_val,bAnd,Bool.and_eq_true,Test.spec,Decode.pick,ha,true_and,
    hr,min_eq_left (hle _),← Fin.ext_iff]
  simp

end WUP.FermionicPool.GroupOrder
end
