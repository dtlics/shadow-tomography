import WUP.FermionicPool.Table3TournamentFreqCore
import WUP.FermionicPool.Table3TournamentDecompDefs

noncomputable section
namespace WUP.FermionicPool.Tournament.Freq
open WUP.Foundations Finset LinkTable

variable {n : ℕ}

def pool (n k : ℕ) : Finset (Edge n) := univ.powersetCard k
lemma pool_mem {e : Edge n} {k : ℕ} : e ∈ pool n k ↔ e.card = k := by
  simp [pool,mem_powersetCard]

lemma cap (n k : ℕ) : (pool n k).card ≤ (2*n)^k := by
  rw [pool,card_powersetCard,card_univ,Fintype.card_fin]
  exact Nat.choose_le_pow _ _

variable (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3)
include h3 in
lemma sub : S ⊆ pool n 3 := fun _ h => pool_mem.mpr (h3 _ h)

lemma subF : tourFreq S ⊆ pool n 2 := by
  intro p hp
  obtain ⟨e,_,he⟩ := mem_biUnion.mp (mem_filter.mp hp).1
  exact pool_mem.mpr (mem_powersetCard.mp he).2

def tallyCost (N C : ℕ) := N*C+3*N
def noneCost (N C : ℕ) := 0 + (tallyCost N C + 8*N)+1
def M (n : ℕ) := (2*n)^3+1
def W (n : ℕ) := M n * M n * n + M n
def tCost (n : ℕ) := tallyCost (M n) (tallyCost ((2*n)^3) 0 + (0+8*W n)+1)

include h3 in
lemma size : S.card ≤ M n :=
  ((card_le_card (sub S h3)).trans (cap n 3)).trans (Nat.le_succ _)

include h3 in
lemma sizeT : tourT S ≤ M n :=
  Nat.succ_le_succ (((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)).trans
    ((card_le_card (sub S h3)).trans (cap n 3)))

/-- Membership is the input wire of the dense triple mask. -/
def input (e : Edge n) : Test (e ∈ S) 0 := fixed _

def threshold (h3 : ∀ e ∈ S, e.card = 3) (hn : 1 ≤ n) : Plan (tourT S) (tCost n) := by
  let m := (tally _ (cap n 3) _ (input S)).eq
    (congrArg card (show (pool n 3).filter (· ∈ S) = S by
      ext e; exact mem_filter.trans ⟨And.right, fun h => ⟨sub S h3 h,h⟩⟩))
  apply unary (sizeT S h3)
  intro i
  let j := min i (M n)
  have hj : j ≤ M n := min_le_right _ _
  have hW : j*j*n ≤ W n := (Nat.mul_le_mul_right n (Nat.mul_le_mul hj hj)).trans (Nat.le_add_right _ _)
  exact (m.lt (constNat _) ((size S h3).trans (Nat.le_add_left _ _)) hW).neg.iff
    (by rw [not_lt,tourT,Nat.lt_succ_iff,Nat.le_sqrt,Nat.le_div_iff_mul_le hn])

def pairCost (n : ℕ) := 0+(tCost n+(tallyCost ((2*n)^3) (0+(0+1))+8*M n)+1)

def pairTest (h3 : ∀ e ∈ S, e.card = 3) (hn : 1 ≤ n) (p : Edge n) : Test (p ∈ tourFreq S) (pairCost n) := by
  let a := (tally _ (cap n 3) _ fun e => (input S e).both (fixed (p ⊆ e))).eq
    (congrArg card (show (pool n 3).filter (fun e => e ∈ S ∧ p ⊆ e) =
        S.filter (fun e => p ⊆ e) by
      ext e; rw [mem_filter,mem_filter]; exact ⟨And.right, fun h => ⟨sub S h3 h.1,h⟩⟩))
  refine ((fixed (p.card = 2)).both ((threshold S h3 hn).lt a (sizeT S h3)
    ((card_le_card (filter_subset _ _)).trans (size S h3)))).iff ?_
  rw [tourFreq,mem_filter]
  constructor
  · rintro ⟨hp,ht⟩
    obtain ⟨e,he⟩ := card_pos.mp (Nat.zero_lt_of_lt ht)
    exact ⟨mem_biUnion.mpr ⟨e,(mem_filter.mp he).1,mem_powersetCard.mpr
      ⟨(mem_filter.mp he).2,hp⟩⟩,ht⟩
  · intro h
    exact ⟨pool_mem.mp (subF S (mem_filter.mpr h)),h.2⟩

def fCost (n : ℕ) := tallyCost ((2*n)^2) (pairCost n+(0+1))

def countF (h3 : ∀ e ∈ S, e.card = 3) (hn : 1 ≤ n) (P : Edge n → Prop) [DecidablePred P] :
    Plan ((tourFreq S).filter P).card (fCost n) := by
  refine (tally _ (cap n 2) _ fun p => (pairTest S h3 hn p).both (fixed (P p))).eq
    (congrArg card ?_)
  ext p
  rw [mem_filter,mem_filter]
  exact ⟨And.right, fun h => ⟨subF S h.1,h⟩⟩

end WUP.FermionicPool.Tournament.Freq
