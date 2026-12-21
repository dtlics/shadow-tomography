import WUP.FermionicPool.Table3CliffordCore
import WUP.ADAPTGradients.StructuralPathWord

/-! Jordan–Wigner conversion from a characteristic bit vector.
The schedule scans all 2n fixed slots. Each slot has hardwired Pauli
letters, determined solely by the two wire indices. -/

namespace WUP.FermionicPool
open WUP.Foundations WUP.ADAPTGradients
namespace TableauMaj
open PathWord
set_option maxHeartbeats 800000

def count (r : ℕ) := (decide (r % 2 = 1), decide ((r * (r-1) / 2) % 2 = 1))

def bump (a : Bool × Bool) : BitComp (Bool × Bool) :=
  (bNot a.1).bind fun x => (bXor a.1 a.2).map fun y => (x,y)

lemma bump_val (r : ℕ) : (bump (count r)).val = count (r+1) := by
  have h : (r+1) * (r+1-1) = r*(r-1) + 2*r := by
    cases r <;> simp
    ring
  simp only [bump, count, bNot, bXor, BitComp.bind_val, BitComp.map_val, h]
  apply Prod.ext <;> simp only <;> grind

structure Acc (n : ℕ) where
  digits : Bool × Bool
  phaseBits : Bool × Bool
  word : PauliString n

variable {n : ℕ}

def push (i : Fin (2*n)) (a : Acc n) : BitComp (Acc n) :=
  (bump a.digits).bind fun d =>
  (phase (majoranaPauli n i) a.word).bind fun p =>
  (combine a.phaseBits p).bind fun s =>
  (times (majoranaPauli n i) a.word).map fun w => ⟨d,s,w⟩

def scan (S : Finset (Fin (2*n))) : List (Fin (2*n)) → BitComp (Acc n)
  | [] => BitComp.pure ⟨(false,false), (false,false), fun _ => .I⟩
  | i :: l => (scan S l).bind fun a =>
      (bAnd (decide (i ∈ S)) true).bind fun test =>
        if test then push i a else BitComp.pure a

lemma scan_steps (S : Finset (Fin (2*n))) (l : List (Fin (2*n))) :
    (scan S l).steps ≤ l.length * (44*n+7) := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    have hp := phase_steps (majoranaPauli n i) (scan S l).val.word
    have ht := times_steps (majoranaPauli n i) (scan S l).val.word
    simp only [scan, BitComp.bind_steps, bAnd, List.length_cons, add_mul, one_mul]
    split <;> simp only [push, BitComp.bind_steps, BitComp.map_steps, combine,
      bump, bNot, bAnd, bXor, BitComp.pure_steps] <;> omega

private lemma identity_word : pauliMat (fun _ : Fin n => Pauli1.I) = 1 := by
  ext x y
  rw [pauliMat_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte]
    exact Finset.prod_eq_one fun i _ => by simp [pauli1Mat]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pauli1Mat, hi])

lemma scan_spec (S : Finset (Fin (2*n))) (l : List (Fin (2*n))) :
    let a := (scan S l).val
    let L := l.filter (fun i => decide (i ∈ S))
    a.digits = count L.length ∧
      majoranaListProd n L = decode a.phaseBits • pauliMat a.word := by
  induction l with
  | nil => simp [scan, count, majoranaListProd, decode, identity_word]
  | cons i l ih =>
    dsimp only at ih ⊢
    by_cases hi : i ∈ S
    · simp only [scan, BitComp.bind_val, bAnd, hi, decide_true, Bool.and_self,
        ↓reduceIte, push, BitComp.map_val, List.filter_cons, List.length_cons,
        majoranaListProd, ih.1, bump_val, combine_val, phase_val, times_val]
      rw [ih.2, majoranaMat, Matrix.mul_smul, pauliMat_mul_eq, smul_smul]
      exact ⟨trivial,rfl⟩
    · simpa [scan, bAnd, hi] using ih

def run (S : Finset (Fin (2*n))) : BitComp ((Bool × Bool) × PauliString n) :=
  (scan S (Finset.univ.sort (· ≤ ·))).bind fun a =>
    (combine (false,a.digits.2) a.phaseBits).map fun c => (c,a.word)

lemma run_spec (S : Finset (Fin (2*n))) :
    majoranaWord n S = decode (run S).val.1 • pauliMat (run S).val.2 := by
  have h := scan_spec S (Finset.univ.sort (· ≤ ·))
  have hs : ((Finset.univ : Finset (Fin (2*n))).sort (· ≤ ·)).filter
      (fun i => decide (i ∈ S)) = S.sort (· ≤ ·) := by
    apply List.SortedLT.eq_of_mem_iff _ (Finset.sortedLT_sort S)
    · intro i; simp
    · rw [List.sortedLT_iff_pairwise]
      exact (Finset.sortedLT_sort Finset.univ).pairwise.filter _
  dsimp only at h
  rw [hs, Finset.length_sort] at h
  simp only [majoranaWord, run, BitComp.bind_val, BitComp.map_val, combine_val, h.1, h.2,
    smul_smul]
  have he : decode (false,(count S.card).2) = majoranaPhase S.card := by
    simp [decode, count, majoranaPhase]
  rw [he]

end TableauMaj
open TableauMaj

noncomputable def table3MajComp (n : ℕ) (S : Finset (Fin (2*n))) : BitComp (ℝ × PauliString n) :=
  (run S).map fun a => (if a.1.1 then -1 else 1, a.2)

lemma table3MajComp_steps (n : ℕ) (S : Finset (Fin (2*n))) :
    (table3MajComp n S).steps ≤ 1000000*(n+1)^5 := by
  have h := scan_steps S (Finset.univ.sort (· ≤ ·))
  rw [Finset.length_sort, Finset.card_univ, Fintype.card_fin] at h
  simp only [table3MajComp, run, BitComp.map_steps, BitComp.bind_steps, PathWord.combine,
    bAnd, bXor]
  apply (Nat.add_le_add_right h _).trans
  ring_nf
  nlinarith [Nat.zero_le (n^5), Nat.zero_le (n^4), Nat.zero_le (n^3)]

lemma table3MajComp_val (n : ℕ) (S : Finset (Fin (2*n))) :
    (table3MajComp n S).val = (majoranaWordSign n S, majoranaWordPauli n S) := by
  have h := (majoranaWord_eq_sign_pauli n S).symm.trans (run_spec S)
  simp only [table3MajComp, BitComp.map_val]
  generalize (run S).val = a at *
  obtain ⟨⟨s,b⟩,P⟩ := a
  have ht := congrArg (fun M => Matrix.trace (M * pauliMat (majoranaWordPauli n S))) h
  simp only [Matrix.smul_mul, Matrix.trace_smul, WUP.PauliTomography.pauliMat_trace_mul,
    ite_true, smul_eq_mul] at ht
  have hn : ((↑(2^n : ℕ)) : ℂ) ≠ 0 := by norm_cast; positivity
  by_cases he : P = majoranaWordPauli n S
  · rw [ite_eq_left he] at ht
    have hc := mul_right_cancel₀ hn ht
    subst P
    have hs := majoranaWordSign_cases n S
    rcases hs with hs | hs <;> cases s <;> cases b <;>
      simp only [hs, PathWord.decode, Complex.ext_iff] at hc ⊢ <;> norm_num at *
  · rw [ite_eq_right he, mul_zero] at ht
    have hs := (mul_eq_zero.mp ht).resolve_right hn
    rcases majoranaWordSign_cases n S with H | H <;> norm_num [H] at hs


def table3MajCompBit (n : ℕ) (S : Finset (Fin (2*n))) : BitComp (Bool × PauliString n) :=
  (run S).map fun a => (a.1.1,a.2)

lemma table3MajCompBit_steps (n : ℕ) (S : Finset (Fin (2*n))) :
    (table3MajCompBit n S).steps ≤ 1000000*(n+1)^5 := table3MajComp_steps n S

lemma table3MajCompBit_val (n : ℕ) (S : Finset (Fin (2*n))) :
    majoranaWord n S = ((if (table3MajCompBit n S).val.1 then -1 else 1 : ℝ) : ℂ) •
      pauliMat (table3MajCompBit n S).val.2 := by
  change majoranaWord n S = ((table3MajComp n S).val.1 : ℂ) • pauliMat (table3MajComp n S).val.2
  rw [table3MajComp_val]
  exact majoranaWord_eq_sign_pauli n S

end WUP.FermionicPool

