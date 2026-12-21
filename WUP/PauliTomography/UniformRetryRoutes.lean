import WUP.PauliTomography.UniformVoteRoute
import WUP.PauliTomography.UniformRoute
import WUP.PauliTomography.UniformRetryMachine
import WUP.PauliTomography.UniformVote

/-! # Contiguous memory layouts and machine execution of optional-vote routing -/
namespace WUP.PauliTomography.UniformRetry
open WUP.Foundations
variable {M N : ℕ}

def unpack (x : Bool → ℕ) : Option Bool :=
  if x true = 0 then none else some (decide (x false ≠ 0))

lemma unpack_eq {x : Bool → ℕ} {v : Option Bool} (h : ∀ b, x b = voteCode b v) :
    unpack x = v := by
  cases v with
  | none => simp [unpack,h,voteCode]
  | some b => cases b <;> simp [unpack,h,voteCode]

def runRoute (M N : ℕ) (mem : ℕ → ℕ) (e : NatExpr) :=
  let st := sramInitState (routeRegs M+1) N (routeWidth M N)
    (fun i => sramWrap (routeWidth M N) (mem i.val))
  ((sramFinalState (routeMachine M N e) (fun _ => false) st).regs (NatExpr.slot (routeRegs M) 0)).val

theorem runRoute_eq {mem : ℕ → ℕ} {e : NatExpr}
    (hm : ∀ j, mem j ≤ N + 1)
    (he : e.size ≤ routeRegs M ∧ e.peak mem ≤ M*(M+1)+1 ∧ e.span ≤ N) :
    runRoute M N mem e = e.eval mem := by
  let st := sramInitState (routeRegs M+1) N (routeWidth M N)
    (fun i => sramWrap (routeWidth M N) (mem i.val))
  refine (routeMachine_spec st (fun _ => false) ?_ he.1 he.2.1 he.2.2).2.2.1
  intro j hj
  have hh : routeWidth M N < 2^routeWidth M N := Nat.lt_two_pow_self
  have hw : mem j < 2^routeWidth M N := by unfold routeWidth at *; have := hm j; omega
  simp [st,sramInitState,SRamState.readMemNat,show 0 < N by omega,Nat.mod_eq_of_lt hj,
    Nat.mod_eq_of_lt hw]

def firstMem {t : ℕ} (r : Fin M → ℕ) (out : Fin t → Bool) (j : ℕ) :=
  if h : j < M then r ⟨j,h⟩ else if g : j-M < t then (out ⟨j-M,g⟩).toNat else 0

def addr (M : ℕ) {m : ℕ} (i : Fin m) := M+i.val

def runFirst {t : ℕ} (r : Fin M → ℕ) (out : Fin t → Option Bool) (i : Fin M) :=
  unpack fun b =>
    runRoute (2*M) (3*M) (firstMem r (fun q => decide (voteCode b (out q) ≠ 0)))
      (firstBit left (addr M) i)

theorem runFirst_eq {t : ℕ} {r : Fin M → ℕ}
    (h : Fintype.card (Σ i, Fin (r i)) = t) (ht : t ≤ 2*M)
    (out : Fin t → Option Bool) (i : Fin M) :
    runFirst r out i =
      if hi : 0 < r i then out (Fintype.pauliRowsOfCardEq h ⟨i,⟨0,hi⟩⟩) else none := by
  apply unpack_eq
  intro b
  let data := fun q => decide (voteCode b (out q) ≠ 0)
  let mem := firstMem r data
  have hsum : ∑ i, r i ≤ 2*M := by simpa [← h,Fintype.card_sigma] using ht
  have hr : ∀ j, mem (left j) = r j := by intro j; simp [mem,firstMem,left]
  have hb : Compact mem (addr M (m:=2*M)) data := by
    constructor
    · intro j
      simp only [mem,firstMem,addr]
      split_ifs <;> first | omega | exact Bool.toNat_le _
    · intro j hj
      simp [mem,firstMem,addr,hj]
  have hm : ∀ j, mem j ≤ 3*M + 1 := by
    intro j
    unfold mem firstMem
    split
    next h =>
      have := (Finset.single_le_sum (f:=r) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨j,h⟩ : Fin M))).trans hsum
      omega
    next => split <;> first | omega | exact (Bool.toNat_le _).trans (by omega)
  obtain ⟨ha,hs,hp⟩ := firstBit_bounds hsum left (addr M) hr (N:=3*M)
    (by intro j; unfold left; omega) (by intro j; unfold addr; omega) hb.1 i
  rw [runRoute_eq hm ⟨by unfold routeRegs; omega,hp,ha⟩,firstBit_spec h ht _ _ hr data hb]
  split
  next h =>
    unfold data
    generalize out _ = v
    cases b <;> cases v with
    | none => rfl
    | some v => cases v <;> rfl
  next => cases b <;> rfl

def mergeMem (v w : Option Bool) (j : ℕ) :=
  voteCode (j % 2 == 1) (if j < 2 then v else w)

def runMerge (v w : Option Bool) :=
  unpack fun p => runRoute 0 4 (mergeMem v w)
    (voteMerge Bool.toNat (fun b => 2+b.toNat) p)

theorem runMerge_eq (v w : Option Bool) :
    runMerge v w = match v with | some b => some b | none => w := by
  apply unpack_eq
  intro p
  have ha : ∀ b : Bool, mergeMem v w b.toNat = voteCode b v := by intro b; cases b <;> rfl
  have hb : ∀ b : Bool, mergeMem v w (2+b.toNat) = voteCode b w := by intro b; cases b <;> rfl
  have hm : ∀ j, mergeMem v w j ≤ 4+1 := fun j => (voteCode_le _ _).trans (by decide)
  rw [runRoute_eq hm (voteMerge_bounds ha hb (by decide) (by decide) p 0),voteMerge_spec ha hb]
  cases v <;> rfl

def scatterMem (S : Finset (Fin M)) (f g : Fin S.card → Bool) (j : ℕ) :=
  if _h : j < 2*M then packet S f j
  else if k : j-2*M < S.card then (g ⟨j-2*M,k⟩).toNat else 0

def runScatter (S : Finset (Fin M)) (f g : Fin S.card → Bool) (i : Fin M) :=
  unpack fun b => runRoute M (3*M) (scatterMem S f g) (voteRoute left right (addr (2*M)) i b)

theorem runScatter_eq (S : Finset (Fin M)) (f g : Fin S.card → Bool) :
    runScatter S f g = routed (S:=S) f g := by
  funext i
  apply unpack_eq
  intro b
  have ha : Mask (scatterMem S f g) left S := by
    intro j
    rw [scatterMem,dite_eq_left (show left j < 2*M by unfold left; omega)]
    exact packet_left S f j
  have hb : Compact (scatterMem S f g) (right (M:=M)) f := by
    have hh : ∀ j : Fin M, scatterMem S f g (right j) = packet S f (right j) := by
      intro j
      rw [scatterMem,dite_eq_left (show right j < 2*M by unfold right; omega)]
    exact ⟨fun j => (hh j).le.trans (packet_le _ _ _),fun j h => (hh j).trans ((packet_right S f).2 j h)⟩
  have hm : ∀ j, scatterMem S f g j ≤ 1 := by
    intro j
    unfold scatterMem
    split
    · exact packet_le _ _ _
    · split <;> first | omega | exact Bool.toNat_le _
  have hc : Compact (scatterMem S f g) (addr (2*M) (m:=M)) g := by
    exact ⟨fun j => hm _,fun j h => by simp [scatterMem,addr,h]⟩
  rw [runRoute_eq (fun j => (hm j).trans (Nat.le_add_left _ (3*M)))
    (voteRoute_bounds ha hb hc (by intro j; unfold left; omega)
      (by intro j; unfold right; omega) (by intro j; unfold addr; omega) i b),
    voteRoute_spec ha hb hc]

theorem alloc_bound {L : ℕ} (ν : ℕ) (active : Fin L → Bool) (v : Fin (max 2 L) → ℕ) :
    ∑ i, alloc ν active v i ≤ 2*max 2 L := by
  let w := fun j => ((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (v j)
  have hw : ∀ j, 0 ≤ w j := by intro; unfold w; positivity
  have hp : 0 < ∑ j, w j := by
    exact lt_of_lt_of_le (by unfold w; positivity)
      (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ ⟨0,by omega⟩))
  refine le_trans ?_ (pauliPositionCount_spec (show 1 ≤ max 2 L by omega) w hw hp).2
  apply Finset.sum_le_sum
  intro i _
  unfold alloc
  split_ifs
  · exact (pauliPosCountInt_eq_pauliPositionCount (by omega) v
      (fun j => Finset.le_sup (f:=v) (Finset.mem_univ j)) i).le
  all_goals exact Nat.zero_le _

def combine (i : Fin M) : NatExpr :=
  .mux (.load (left i)) (.const 1) (.load (right i))

lemma combine_size (i : Fin M) : (combine i).size ≤ gateBudget M := by
  simp only [gateBudget,combine,NatExpr.size]
  omega

def runUnion (A B : Finset (Fin M)) : Finset (Fin M) :=
  Finset.univ.filter fun i =>
    execute M (packet A (fun j : Fin M => decide (j ∈ B))) (combine i) = 1

lemma runUnion_eq (A B : Finset (Fin M)) : runUnion A B = A ∪ B := by
  ext i
  let mem := packet A (fun j : Fin M => decide (j ∈ B))
  have ha := packet_left A (fun j : Fin M => decide (j ∈ B)) i
  have hb := (packet_right A (fun j : Fin M => decide (j ∈ B))).2 i i.isLt
  have hp : (combine i).peak mem ≤ M*(M+1)+1 := by
    simp only [combine,mem,NatExpr.peak,NatExpr.eval,ha,hb]
    have := Bool.toNat_le (decide (i ∈ B))
    split_ifs <;> simp <;> omega
  have hs : (combine i).span ≤ 2*M := by
    simp only [combine,left,right,NatExpr.span]
    omega
  rw [runUnion,Finset.mem_filter,execute_eq (packet_le _ _) hs (combine_size i) hp]
  by_cases hi : i ∈ A <;> by_cases hj : i ∈ B <;>
    simp [combine,NatExpr.eval,ha,hb,hi,hj]

end WUP.PauliTomography.UniformRetry
