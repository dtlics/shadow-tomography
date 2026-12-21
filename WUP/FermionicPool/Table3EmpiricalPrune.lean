import WUP.FermionicPool.Table3ScoreBits

/-! Strict threshold filter on the empirical signs. Public parameters enter
via a finite threshold table, one unsigned integer per possible count.
The same circuit covers empty streams, ties, and padded scores. -/
namespace WUP.FermionicPool
open WUP.Foundations
namespace EmpiricalPrune
open ScoreCircuit
variable {N K : ℕ}

abbrev Cuts (N : ℕ) := Fin (N+1) → BitWord (N+6)

noncomputable def cuts (N : ℕ) (η : ℝ) : Cuts N :=
  fun i => natToWord _ ⌊η/2 * (i.val : ℝ)⌋₊

/-- Scan the public cuts in increasing order. The selected index is the
largest one no greater than the supplied stream length. -/
def selectCut (T : Cuts N) (count : BitWord (N+6)) : ℕ → BitComp (BitWord (N+6))
  | 0 => .pure (T 0)
  | m+1 =>
    (selectCut T count m).bind fun prev =>
    (bitCmp _ (natToWord _ (m+1)) count).bind fun use =>
    wordMux _ use (T ⟨min (m+1) N, by omega⟩) prev

lemma selectCut_val (T : Cuts N) (c : ℕ) (hc : c ≤ N) (m : ℕ) (hm : m ≤ N) :
    (selectCut T (natToWord _ c) m).val = T ⟨min m c,by omega⟩ := by
  induction m with
  | zero => simp [selectCut]
  | succ m ih =>
    have h := Nat.lt_two_pow_self (n := N+6)
    rw [selectCut, BitComp.bind_val, BitComp.bind_val, wordMux_val, bitCmp_val,
      wordToNat_natToWord_of_lt (show m+1 < 2^(N+6) by omega),
      wordToNat_natToWord_of_lt (show c < 2^(N+6) by omega),
      ih (by omega)]
    simp only [decide_eq_true_eq]
    split <;> apply congrArg T <;> apply Fin.ext <;> dsimp <;> omega

lemma selectCut_steps (T : Cuts N) (c : BitWord (N+6)) (m : ℕ) :
    (selectCut T c m).steps ≤ m*(9*(N+6)) := by
  induction m with
  | zero => simp [selectCut]
  | succ m ih =>
    rw [selectCut,BitComp.bind_steps,BitComp.bind_steps,wordMux_steps,Nat.succ_mul]
    have := bitCmp_steps_le (N+6) (natToWord _ (m+1)) c
    omega

def tally (x : EmpiricalScore N) : BitComp (BitWord (N+6)) :=
  (BitComp.mapFin N fun i => signWord 0 (paddedSign x i)).bind fun signs =>
    (bitSignedDotAux 3 N (fun _ => intToWord 3 1) signs).map fun y i =>
      y ⟨i.val,by omega⟩

lemma tally_val (x : EmpiricalScore N) :
    intWordToInt (tally x).val = ∑ i : Fin x.count, if x.pos i then (1:ℤ) else -1 := by
  rw [tally, BitComp.bind_val, BitComp.map_val, intWordToInt_cast (show 2*3+N = N+6 by omega),
    bitSignedDotAux_spec]
  have h1 : intWordToInt (intToWord 3 1) = 1 :=
    intWordToInt_intToWord (w := 2) (by norm_num) (by norm_num)
  simp only [BitComp.mapFin_val,signWord_val,h1]
  rw [sum_padded]
  simp

lemma tally_steps (x : EmpiricalScore N) :
    (tally x).steps ≤ N*6 + 32*N*(3+N+1)^2 := by
  rw [tally, BitComp.bind_steps, BitComp.map_steps]
  exact Nat.add_le_add (BitComp.mapFin_steps_le _ _ _ (fun i => (signWord_steps 0 _).le))
    (bitSignedDotAux_steps_le _ _ _ _)

def test (T : Cuts N) (x : EmpiricalScore N) : BitComp Bool :=
  (selectCut T (natToWord _ x.count) N).bind fun cut =>
    (tally x).bind fun z =>
    (intAbsWord (N+5) z).bind fun mag => bitLt _ cut mag

def testWork (N : ℕ) :=
  N*(9*(N+6)) + ((N*6 + 32*N*(3+N+1)^2) + (7*(N+6) + 8*(N+6)))

lemma test_steps (T : Cuts N) (x : EmpiricalScore N) : (test T x).steps ≤ testWork N := by
  rw [test,BitComp.bind_steps,BitComp.bind_steps,BitComp.bind_steps,intAbsWord_steps]
  exact Nat.add_le_add (selectCut_steps _ _ _) (Nat.add_le_add (tally_steps _)
    (Nat.add_le_add le_rfl (bitLt_steps_le _ _ _)))


lemma test_val (η : ℝ) (x : EmpiricalScore N) (he : 0 < η) (he' : η < 1) :
    (test (cuts N η) x).val = true ↔ η/2 < |x.mean| := by
  have hx := x.le
  have hcut : ⌊η/2 * (x.count : ℝ)⌋₊ < 2^(N+6) := by
    have h : ⌊η/2 * (x.count : ℝ)⌋₊ ≤ x.count := by
      apply (Nat.cast_le (α := ℝ)).mp
      exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) (by linarith))
    exact lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  rw [test,BitComp.bind_val,BitComp.bind_val,BitComp.bind_val,bitLt_val,
    selectCut_val _ _ hx _ le_rfl, decide_eq_true_eq]
  simp only [cuts,min_eq_right hx,wordToNat_natToWord_of_lt hcut]
  have habs := wordToNat_intAbsWord (N+5) (tally x).val
  rw [← Int.natCast_natAbs,tally_val] at habs
  rw [Int.ofNat_inj.mp habs]
  by_cases hc : x.count = 0
  · have hv : ∀ i : Fin x.count, False := fun i => by have := i.isLt; omega
    rw [Finset.sum_eq_zero (by intro i _; exact (hv i).elim)]
    simp [EmpiricalScore.mean,hc]
    positivity
  have hp : (0:ℝ) < x.count := by exact_mod_cast Nat.pos_of_ne_zero hc
  rw [Nat.floor_lt (by positivity),EmpiricalScore.mean,abs_mul,abs_of_pos (inv_pos.mpr hp),
    ← div_eq_inv_mul,lt_div_iff₀ hp]
  have hz (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_abs,Int.abs_eq_natAbs]; simp
  rw [hz]
  push_cast
  rfl

/-- Finite gate computation of the output mask in input order. -/
def mask (T : Cuts N) (x : Fin K → EmpiricalScore N) : BitComp (Fin K → Bool) :=
  BitComp.mapFin K (fun i => test T (x i))

end EmpiricalPrune


open EmpiricalPrune
variable {n : ℕ}

def empiricalPruneWork (n shots : ℕ) : ℕ := (2*n)^3 * testWork (2*shots)

theorem empiricalPruneWork_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    empiricalPruneWork n a ≤ empiricalPruneWork n b := by
  unfold empiricalPruneWork testWork
  gcongr

/-- The finite set is the standard mask interpretation on the active input
list. Only the static table of cuts depends on the public real parameter. -/
noncomputable def empiricalPrune (S : Finset (Finset (Fin (2*n)))) (shots : ℕ)
    (η : ℝ) (x : Finset (Fin (2*n)) → EmpiricalScore (2*shots)) :
    BitComp (Finset (Finset (Fin (2*n))) × Bool) :=
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  (mask (cuts (2*shots) η) (fun i => x (e i).val)).map fun flags =>
    (S.filter (fun a => if h : a ∈ S then flags (e.symm ⟨a,h⟩) else false), false)

theorem empiricalPrune_val (S : Finset (Finset (Fin (2*n)))) (shots : ℕ)
    (η : ℝ) (x : Finset (Fin (2*n)) → EmpiricalScore (2*shots))
    (_hs : 0 < shots) (he : 0 < η) (he' : η < 1) :
    (empiricalPrune S shots η x).val =
      (S.filter (fun a => η/2 < |(x a).mean|), false) := by
  unfold empiricalPrune
  dsimp only [BitComp.map_val]
  refine Prod.ext ?_ rfl
  apply Finset.filter_congr
  intro a ha
  simp only [dite_eq_left ha,mask,BitComp.mapFin_val,Equiv.apply_symm_apply]
  exact test_val η (x a) he he'

theorem empiricalPrune_steps (S : Finset (Finset (Fin (2*n)))) (shots : ℕ)
    (η : ℝ) (x : Finset (Fin (2*n)) → EmpiricalScore (2*shots))
    (hS : S.card ≤ (2*n)^3) :
    (empiricalPrune S shots η x).steps ≤ empiricalPruneWork n shots := by
  unfold empiricalPrune empiricalPruneWork
  dsimp only [BitComp.map_steps,mask]
  exact (BitComp.mapFin_steps_le _ _ _ (fun i => test_steps _ _)).trans
    (Nat.mul_le_mul_right _ hS)

end WUP.FermionicPool
