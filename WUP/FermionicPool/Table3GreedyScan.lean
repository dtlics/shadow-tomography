import WUP.FermionicPool.Table3GreedyExplicit
import WUP.Foundations.BitCost

/-! Boolean circuits for the weighted link tournament. List indexing refers
only to the fixed input wiring. All updates selected by a runtime bit use muxes. -/
noncomputable section
namespace WUP.FermionicPool.GreedyScan
open WUP.Foundations

variable {α β ι : Type} [DecidableEq α] {W : ℕ}

def tabulate (z : β) (f : α → BitComp β) : List α → BitComp (α → β)
  | [] => .pure (fun _ => z)
  | a :: l => (f a).bind fun x =>
      (tabulate z f l).map (fun y i => if i = a then x else y i)

lemma tabulate_val (z : β) (f : α → BitComp β) (l : List α) (i : α) (hi : i ∈ l) :
    (tabulate z f l).val i = (f i).val := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    simp only [tabulate, BitComp.bind_val, BitComp.map_val]
    split
    · subst i; rfl
    · exact ih ((List.mem_cons.mp hi).resolve_left (by assumption))

lemma tabulate_steps (z : β) (f : α → BitComp β) (l : List α) (P : ℕ) (hp : ∀ i, (f i).steps ≤ P) :
    (tabulate z f l).steps ≤ l.length * P := by
  induction l with
  | nil => simp [tabulate]
  | cons a l ih =>
    rw [tabulate, BitComp.bind_steps, BitComp.map_steps, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (hp a)

abbrev Record (α : Type) (W : ℕ) := BitWord W × (α → Bool)

def compareRecords (F : Finset α) (a b : Record α W) : BitComp (Record α W) :=
  (bitLt W b.1 a.1).bind fun sel =>
    (wordMux W sel a.1 b.1).bind fun scoreBits =>
      (tabulate false (fun i => bMux sel (a.2 i) (b.2 i)) F.toList).map fun h => (scoreBits,h)

lemma compareRecords_steps (F : Finset α) (a b : Record α W) :
    (compareRecords F a b).steps ≤ 9 * W + F.card := by
  have ht := tabulate_steps false
    (fun i => bMux (bitLt W b.1 a.1).val (a.2 i) (b.2 i)) F.toList 1 (fun _ => le_rfl)
  rw [Finset.length_toList, Nat.mul_one] at ht
  simp only [compareRecords, BitComp.bind_steps, BitComp.map_steps, wordMux_steps]
  have := bitLt_steps_le W b.1 a.1
  omega

def run (F : Finset α) (calcV : ι → BitComp (Record α W)) (z : ι) :
    List ι → BitComp (Record α W)
  | [] => calcV z
  | a :: l => (calcV a).bind fun x =>
      (run F calcV z l).bind fun y => compareRecords F x y

lemma run_steps (F : Finset α) (calcV : ι → BitComp (Record α W)) (z : ι)
    (l : List ι) (P : ℕ) (hp : ∀ i, (calcV i).steps ≤ P) :
    (run F calcV z l).steps ≤ (l.length+1) * (P + (9*W + F.card)) := by
  induction l with
  | nil => simpa [run] using (hp z).trans (Nat.le_add_right P (9*W + F.card))
  | cons a l ih =>
    rw [run, BitComp.bind_steps, BitComp.bind_steps, List.length_cons, Nat.succ_mul]
    have ht := compareRecords_steps F (calcV a).val (run F calcV z l).val
    have := hp a
    omega

lemma run_val (F : Finset α) (calcV : ι → BitComp (Record α W)) (z : ι)
    (l : List ι) (sc : ι → ℝ) (D : ℝ) (hD : 0 < D)
    (hv : ∀ i, (wordToNat (calcV i).val.1 : ℝ) = D * sc i) :
    let i := winner sc z l
    (run F calcV z l).val.1 = (calcV i).val.1 ∧
    ∀ x ∈ F, (run F calcV z l).val.2 x = (calcV i).val.2 x := by
  induction l with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons a l ih =>
    have hlt : wordToNat (run F calcV z l).val.1 < wordToNat (calcV a).val.1 ↔
        sc (winner sc z l) < sc a := by
      rw [ih.1, ← Nat.cast_lt (α := ℝ), hv, hv, mul_lt_mul_iff_right₀ hD]
    simp only [run, BitComp.bind_val, winner, compareRecords, BitComp.map_val, wordMux_val]
    constructor
    · simp only [bitLt_val, decide_eq_true_eq, hlt]
      split <;> first | rfl | exact ih.1
    · intro x hx
      rw [tabulate_val _ _ _ _ (Finset.mem_toList.mpr hx)]
      simp only [bMux, bitLt_val, decide_eq_true_eq, hlt]
      split <;> first | rfl | exact ih.2 x hx

end WUP.FermionicPool.GreedyScan

