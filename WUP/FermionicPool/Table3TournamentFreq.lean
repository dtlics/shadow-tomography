import WUP.FermionicPool.Table3TournamentFreqAssign

/-! The two partitions of the input triple mask, with least eligible vertices
and degree budgets. All banks use static indices. The branch mask, vertex
choices and degree words are computed from bits of the input. -/
noncomputable section
namespace WUP.FermionicPool.Tournament
open WUP.Foundations Finset LinkTable
namespace Freq
variable {n : ℕ}

def splitCost (n : ℕ) := 0+(0+(fCost n+8*((2*n)^2+1))+1+1)

def many (hn : 1 ≤ n) (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3) (e : Edge n) :
    Test (1 < ((tourFreq S).filter (fun p => p ⊆ e)).card)
      (0+(fCost n+8*((2*n)^2+1))) :=
  (constNat 1).lt (countF S h3 hn (fun p => p ⊆ e)) (Nat.le_add_left 1 _) <|
    ((card_le_card ((filter_subset _ _).trans (subF S))).trans (cap n 2)).trans (Nat.le_succ _)

def leftMask (hn : 1 ≤ n) (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3) :
    Plan (tourLow S) ((2*n)^3 * splitCost n) :=
  subsetMask _ (cap n 3) _ ((filter_subset _ _).trans (sub S h3)) fun e =>
    ((input S e).both (many hn S h3 e).neg).iff (by rw [tourLow,mem_filter,not_lt])

def rightMask (hn : 1 ≤ n) (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3) :
    Plan (tourHigh S) ((2*n)^3 * splitCost n) :=
  subsetMask _ (cap n 3) _ ((filter_subset _ _).trans (sub S h3)) fun e =>
    let a := (input S e).both (many hn S h3 e)
    ⟨a.run, a.work.trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.le_succ _)) 0),
      a.spec.trans (by rw [tourHigh,mem_filter]; rfl)⟩

end Freq

open Freq
variable {n : ℕ}

def freqWork (n : ℕ) :=
  ((2*n)^3 * splitCost n + (2*n)^3 * splitCost n) +
  (assignCost n (lowCost n) + assignCost n (highCost n)) +
  (tCost n + 2*n * fCost n)

def freqCircuit (hn : 1 ≤ n) (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3) :
    Plan (splitData hn S) (freqWork n) := by
  have h : 0 < 2*n := by omega
  let m := (leftMask hn S h3).pair (rightMask hn S h3)
  let a := (assignments h _ (lowElig S h3 hn)).pair (assignments h _ (highElig S h3 hn))
  let d := (threshold S h3 hn).pair (whole (by simp : Fintype.card (Fin (2*n)) ≤ 2*n)
    (tourDeg S) (fun v => countF S h3 hn (fun p => v ∈ p)))
  let z := (m.pair a).pair d
  exact ⟨z.run.map fun b =>
    ⟨b.1.1.1,b.1.1.2,b.1.2.1,b.1.2.2,fun _ => b.2.1,b.2.2⟩,
    z.work,by rw [BitComp.map_val,z.spec]; rfl⟩

theorem freqPlan (hn : 1 ≤ n) (S : Finset (Edge n)) (h3 : ∀ e ∈ S, e.card = 3)
    (_h : n ≤ S.card) :
    ∃ P : BitComp (SplitData n), P.steps ≤ freqWork n ∧ P.val = splitData hn S :=
  ⟨(freqCircuit hn S h3).run,(freqCircuit hn S h3).work,(freqCircuit hn S h3).spec⟩

end WUP.FermionicPool.Tournament
