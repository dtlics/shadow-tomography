import WUP.FermionicPool.Table3TournamentFreqTests

noncomputable section
namespace WUP.FermionicPool.Tournament.Freq
open WUP.Foundations Finset LinkTable

variable {n C : ℕ}

def minCost (N C : ℕ) := tallyCost N (noneCost N C + 1 + (noneCost N (C+(0+1))+1))

def pick (hn : 0 < 2*n) (A : Edge n) :=
  if h : A.Nonempty then A.min' h else (⟨0,hn⟩ : Fin (2*n))

lemma vCap (n : ℕ) : (univ : Finset (Fin (2*n))).card ≤ 2*n := by simp

def minimum (hn : 0 < 2*n) (A : Edge n) (b : ∀ v, Test (v ∈ A) C) :
    Plan (pick hn A) (minCost (2*n) C) := by
  let x := pick hn A
  let nz := (noneOf _ (vCap n) _ b).neg
  have a : Plan x.val (minCost (2*n) C) := by
    apply unary x.isLt.le
    intro i
    let j := min i (2*n)
    let above := noneOf _ (vCap n) _ (fun v => (b v).both (fixed (v.val ≤ j)))
    refine (nz.both above).iff ?_
    simp only [mem_univ,true_implies,not_forall,not_not]
    change (A.Nonempty ∧ _) ↔ j < (pick hn A).val
    unfold pick
    split
    · rename_i ha
      constructor
      · intro h
        exact lt_of_not_ge fun he => h.2 _ ⟨A.min'_mem ha,he⟩
      · intro h
        exact ⟨ha,fun v hv => (not_le_of_gt (h.trans_le (show (A.min' ha).val ≤ v.val from
          A.min'_le v hv.1))) hv.2⟩
    · rename_i ha
      simp [ha]
  refine ⟨a.run.map (fun i => ⟨i % (2*n), Nat.mod_lt _ hn⟩),a.work,?_⟩
  apply Fin.ext
  rw [BitComp.map_val,a.spec]
  exact Nat.mod_eq_of_lt x.isLt

def assignCost (n C : ℕ) := (2*n)^3 * minCost (2*n) C

def assignments (hn : 0 < 2*n) (A : Edge n → Edge n)
    (b : ∀ e v, Test (v ∈ A e) C) :
    Plan (fun e => if h : (A e).Nonempty ∧ e.card = 3 then
      (A e).min' h.1 else (⟨0,hn⟩ : Fin (2*n))) (assignCost n C) := by
  refine sparse _ (cap n 3) _ ⟨0,hn⟩ ?_ ?_
  · intro e he
    simp [mt pool_mem.mpr he]
  · intro e
    by_cases h : e.card = 3
    · exact (minimum hn (A e) (b e)).eq (by simp [pick,h])
    · exact ⟨.pure ⟨0,hn⟩,Nat.zero_le _,by simp [h]⟩

variable (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3) (hn : 1 ≤ n)

def lowCost (n : ℕ) := 0+(noneCost ((2*n)^2) (pairCost n+(0+1))+1)
def highCost (n : ℕ) := 0+(noneCost (2*n) (0+(pairCost n+1+1))+1)

def lowElig (h3 : ∀ e ∈ S, e.card = 3) (hn : 1 ≤ n) (e : Edge n) (v : Fin (2*n)) :
    Test (v ∈ tourEligLow S e) (lowCost n) := by
  refine ((fixed (v ∈ e)).both (noneOf _ (cap n 2) _ (fun p =>
    (pairTest S h3 hn p).both (fixed (p ⊆ e ∧ v ∈ p))))).iff ?_
  rw [tourEligLow, mem_filter]
  exact and_congr_right fun _ => ⟨fun h p hp he hv => h p (subF S hp) ⟨hp,he,hv⟩,
    fun h p _ hp => h p hp.1 hp.2.1 hp.2.2⟩

def highElig (h3 : ∀ e ∈ S, e.card = 3) (hn : 1 ≤ n) (e : Edge n) (v : Fin (2*n)) :
    Test (v ∈ tourEligHigh S e) (highCost n) := by
  refine ((fixed (v ∈ e)).both (noneOf _ (vCap n) _ (fun u =>
    (fixed (u ∈ e.erase v)).both (pairTest S h3 hn {v,u}).neg))).iff ?_
  rw [tourEligHigh,mem_filter]
  simp

end WUP.FermionicPool.Tournament.Freq
