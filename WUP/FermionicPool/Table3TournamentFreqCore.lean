import WUP.FermionicPool.Table3MatchingCompact

/-! Static banks of counted bits for tournament partitioning. -/
noncomputable section
namespace WUP.FermionicPool.Tournament.Freq
open WUP.Foundations Finset

structure Plan {α : Type} (x : α) (C : ℕ) where
  run : BitComp α
  work : run.steps ≤ C
  spec : run.val = x

structure Test (p : Prop) (C : ℕ) where
  run : BitComp Bool
  work : run.steps ≤ C
  spec : run.val = true ↔ p

variable {α β : Type} {C D N x y : ℕ} {p q : Prop}

def Test.iff (t : Test p C) (h : p ↔ q) : Test q C :=
  ⟨t.run,t.work,t.spec.trans h⟩

def fixed (p : Prop) [Decidable p] : Test p 0 :=
  ⟨.pure (decide p), le_rfl, decide_eq_true_iff⟩

def Test.neg (a : Test p C) : Test (¬p) (C+1) :=
  ⟨a.run.bind bNot, Nat.add_le_add a.work le_rfl, by
    simp only [BitComp.bind_val,bNot,← a.spec]; cases a.run.val <;> decide⟩

def Test.both (a : Test p C) (b : Test q D) : Test (p ∧ q) (C+(D+1)) :=
  ⟨a.run.bind fun i => b.run.bind (bAnd i), Nat.add_le_add a.work (Nat.add_le_add b.work le_rfl),
    by simp only [BitComp.bind_val,bAnd,Bool.and_eq_true,a.spec,b.spec]⟩

def Plan.lt (a : Plan x C) (b : Plan y D) (hx : x ≤ N) (hy : y ≤ N) :
    Test (x < y) (C+(D+8*N)) :=
  ⟨a.run.bind fun i => b.run.bind fun j => bitLt N (natToWord N i) (natToWord N j),
    Nat.add_le_add a.work (Nat.add_le_add b.work (bitLt_steps_le _ _ _)), by
      simp only [BitComp.bind_val,a.spec,b.spec,bitLt_val,
        wordToNat_natToWord_of_lt (hx.trans_lt Nat.lt_two_pow_self),
        wordToNat_natToWord_of_lt (hy.trans_lt Nat.lt_two_pow_self),decide_eq_true_iff]⟩

def constNat (x : ℕ) : Plan x 0 := ⟨.pure x,le_rfl,rfl⟩

def bank (U : Finset α) (hU : U.card ≤ N) (f : α → β) (b : ∀ i, Plan (f i) C) :
    Plan (fun i : ↥U => f i.val) (N*C) := by
  let e := Fintype.equivFin ↥U
  refine ⟨(BitComp.mapFin _ fun j => (b (e.symm j).val).run).map (fun g i => g (e i)), ?_, ?_⟩
  · exact (BitComp.mapFin_steps_le _ _ C (fun _ => Plan.work _)).trans
      (Nat.mul_le_mul_right _ (by simpa using hU))
  · funext i
    simp [BitComp.mapFin_val,Plan.spec]

def bits (U : Finset α) (hU : U.card ≤ N) (P : α → Prop) [DecidablePred P]
    (b : ∀ i, Test (P i) C) : Plan (fun i : ↥U => decide (P i.val)) (N*C) :=
  bank U hU (fun i => decide (P i)) fun i =>
    ⟨(b i).run,(b i).work,by apply Bool.eq_iff_iff.mpr; simp [(b i).spec]⟩

def tally (U : Finset α) (hU : U.card ≤ N) (P : α → Prop) [DecidablePred P]
    (b : ∀ i, Test (P i) C) : Plan (U.filter P).card (N*C+3*N) := by
  let e := (Fintype.equivFin ↥U).symm
  let a := bits U hU P b
  refine ⟨a.run.bind (fun g => MatchPack.count (g ∘ e)),
    Nat.add_le_add a.work ((bitPopcount_steps_le _ _).trans (Nat.mul_le_mul_left 3
      (by simpa using hU))), ?_⟩
  rw [BitComp.bind_val, a.spec, MatchPack.count_eq, card_filter, card_filter,
    ← sum_coe_sort U (fun i => if P i then 1 else 0)]
  simpa only [Function.comp_apply, decide_eq_true_eq] using
    e.sum_comp (fun i : ↥U => if P i.val then (1 : ℕ) else 0)

def noneOf (U : Finset α) (hU : U.card ≤ N) (P : α → Prop) [DecidablePred P]
    (b : ∀ i, Test (P i) C) :
    Test (∀ i ∈ U, ¬ P i) (0 + (N*C+3*N+8*N)+1) :=
  ((Plan.lt (constNat 0) (tally U hU P b) (Nat.zero_le N)
    ((card_le_card (filter_subset _ _)).trans hU)).neg).iff (by
      simp [card_pos,Finset.Nonempty])

end WUP.FermionicPool.Tournament.Freq

namespace WUP.FermionicPool.Tournament.Freq
open WUP.Foundations Finset
variable {α β : Type} {C D N x y : ℕ}

def Plan.eq {a b : α} (p : Plan a C) (h : a = b) : Plan b C :=
  ⟨p.run,p.work,p.spec.trans h⟩

def Plan.pair {a : α} {b : β} (p : Plan a C) (q : Plan b D) : Plan (a,b) (C+D) :=
  ⟨p.run.bind fun u => q.run.map (u, ·),Nat.add_le_add p.work q.work,by simp [p.spec,q.spec]⟩

def unary (hx : x ≤ N) (b : ∀ i : ℕ, Test (min i N < x) C) :
    Plan x (N*C+3*N) := by
  refine (tally (range N) (card_range N).le _ b).eq (congrArg card
    (show (range N).filter (fun i => min i N < x) = range x from ?_) |>.trans (card_range x))
  ext i
  simp only [mem_filter,mem_range]
  omega

def whole [Fintype α] (h : Fintype.card α ≤ N) (f : α → β) (b : ∀ i, Plan (f i) C) :
    Plan f (N*C) := by
  let a := bank univ (by simpa using h : (univ : Finset α).card ≤ N) f b
  exact ⟨a.run.map (fun g i => g ⟨i,mem_univ _⟩),a.work,by rw [BitComp.map_val,a.spec]⟩

def sparse [DecidableEq α] (U : Finset α) (hU : U.card ≤ N) (f : α → β) (d : β)
    (hd : ∀ i ∉ U, f i = d) (b : ∀ i, Plan (f i) C) : Plan f (N*C) := by
  let a := bank U hU f b
  refine ⟨a.run.map (fun g i => if h : i ∈ U then g ⟨i,h⟩ else d), a.work, ?_⟩
  rw [BitComp.map_val,a.spec]
  funext i
  split
  · rfl
  · exact (hd _ ‹_›).symm

def subsetMask [DecidableEq α] (U : Finset α) (hU : U.card ≤ N) (A : Finset α)
    (hA : A ⊆ U) (b : ∀ i, Test (i ∈ A) C) : Plan A (N*C) := by
  let a := bits U hU _ b
  refine ⟨a.run.map (fun g => U.filter fun i => if h : i ∈ U then g ⟨i,h⟩ else false),a.work,?_⟩
  rw [BitComp.map_val,a.spec]
  ext i
  by_cases h : i ∈ U
  · simp [h]
  · simp [h,show i ∉ A from fun hi => h (hA hi)]

end WUP.FermionicPool.Tournament.Freq
