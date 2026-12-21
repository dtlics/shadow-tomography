import WUP.GeneralTomography.StructuralRetainedBankCore
import WUP.GeneralTomography.StructuralRetainedFlag

/-! Removing one marked bit by a suffix of controlled swaps with a zero sentinel. -/
noncomputable section
namespace WUP.GeneralTomography.RetainedBank
open WUP.Foundations WUP.BlockEncoding
variable {X : Type} {L N q d : ℕ}

private theorem bankSwap (A B : X → Reg L N q d) (j : Fin L)
    (hb : ∀ x, (B x).bank j = if (A x).mask j = 1 then (A x).tmp else (A x).bank j)
    (ht : ∀ x, (B x).tmp = if (A x).mask j = 1 then (A x).bank j else (A x).tmp)
    (ho : ∀ x i, i ≠ .bank j → i ≠ .tmp → (B x).get i = (A x).get i) :
    Go A B 17 := by
  intro Q e
  have hc := e.injective.ne (show Wire.mask j ≠ .bank j by simp)
  have hd := e.injective.ne (show Wire.mask j ≠ .tmp by simp)
  have he := e.injective.ne (show Wire.bank j ≠ .tmp by simp)
  refine ⟨_, _, (cswapWord_length _ _ _ hc hd he).le, evalCliffordTWord_cswap _ _ _ hc hd he, ?_⟩
  intro x z hz
  change ∀ i, z (e i) = (A x).get i at hz
  constructor
  · intro i
    simp only [cswapEquiv, Equiv.coe_fn_mk, hz, Function.comp_apply, e.injective.eq_iff]
    by_cases hi : i = .bank j
    · subst i
      simp [Reg.get, hb]
    by_cases hi' : i = .tmp
    · subst i
      simp [Reg.get, ht]
    simp [hi, hi', ho x i hi hi']
  · intro i hi
    have hb' : i ≠ e (.bank j) := fun h => hi ⟨_,h.symm⟩
    have ht' : i ≠ e .tmp := fun h => hi ⟨_,h.symm⟩
    simp [cswapEquiv, hb', ht']

private def readBit (b : BitWord L) (k : ℕ) : Qubit :=
  if h : k < L then retainedBitEquiv (b ⟨k,h⟩) else 0

/-- The processed suffix starts at k. The temporary wire holds the first marked
bit of that suffix, or the zero sentinel if the suffix is empty. -/
private def stage (R : Reg L N q d) (b : BitWord L) (s : Fin L) (k : ℕ) : Reg L N q d :=
  {R with bank := fun i => if i.val < k then R.bank i
                            else retainedBitEquiv (shiftOutBitAt L s.val b i)
          tmp := readBit b (max k s.val)}

private theorem stepShift (R : X → Reg L N q d) (b : X → BitWord L) (s : X → Fin L)
    (hB : ∀ x j, (R x).bank j = retainedBitEquiv (b x j))
    (hM : ∀ x (j : Fin L), (R x).mask j = bit ((s x).val ≤ j.val))
    (j : Fin L) :
    Go (fun x => stage (R x) (b x) (s x) (j.val+1))
       (fun x => stage (R x) (b x) (s x) j.val) 17 := by
  apply bankSwap _ _ j
  · intro x
    by_cases h : (s x).val ≤ j.val
    · simp only [stage, hM, bit_eq_one, ite_eq_left h, ite_eq_right (lt_irrefl j.val), shiftOutBitAt, ite_eq_right (not_lt.mpr h), max_eq_left (show (s x).val ≤ j.val+1 by omega), readBit]
      split <;> rfl
    · simp only [stage, hM, bit_eq_one, ite_eq_right h, ite_eq_right (lt_irrefl j.val), shiftOutBitAt, ite_eq_left (Nat.lt_of_not_ge h), ite_eq_left (Nat.lt_succ_self j.val), hB]
  · intro x
    by_cases h : (s x).val ≤ j.val
    · simp [stage, hM, h, hB, readBit]
    · simp [stage, hM, h, max_eq_right (show j.val ≤ (s x).val by omega),
        max_eq_right (show j.val+1 ≤ (s x).val by omega)]
  · intro x i hi hi'
    cases i with
    | bank l =>
      have h : l ≠ j := fun h => hi (by rw [h])
      simp only [Reg.get, stage, show l.val < j.val+1 ↔ l.val < j.val by omega]
    | tmp => contradiction
    | _ => rfl

/-- A reverse sweep moves the removed one into the temporary wire. Its known
value permits an unconditional X gate to restore the clean workspace. -/
theorem Go.shift (R : X → Reg L N q d) (b : X → BitWord L) (s : X → Fin L)
    (hB : ∀ x j, (R x).bank j = retainedBitEquiv (b x j))
    (hM : ∀ x (j : Fin L), (R x).mask j = bit ((s x).val ≤ j.val))
    (hs : ∀ x, b x (s x) = true) (ht : ∀ x, (R x).tmp = 0) :
    Go R (fun x => {R x with bank := fun j => retainedBitEquiv (shiftOutBitAt L (s x).val (b x) j)}) (L*100+6) := by
  let A := fun k x => stage (R x) (b x) (s x) k
  have hloop : Go (A L) (A 0) (L*17) :=
    Reach.symm (Reach.loop (fun k => Reg.get ∘ A k) L 17 fun j hj =>
      Reach.symm (stepShift R b s hB hM ⟨j,hj⟩))
  have hL : A L = R := by
    funext x
    have h : (s x).val ≤ L := (s x).isLt.le
    simp only [A, stage, max_eq_left h, readBit, lt_self_iff_false, ↓reduceDIte,
      Fin.isLt, ↓reduceIte]
    rw [← ht x]
  rw [hL] at hloop
  refine Reach.trans (hloop.mono (show L*17 ≤ L*100 by omega)) ?_
  apply Reach.mcx (k:=0) (fun i => Fin.elim0 i) (ax (by omega)) .tmp 0
  · exact fun i => Fin.elim0 i
  · exact ax_inj _
  · exact fun i => Fin.elim0 i
  · exact fun i => Fin.elim0 i
  · exact fun _ i => Fin.elim0 i
  · intro x
    simp [Function.comp_apply, A, stage, Reg.get, readBit, ht, hs, retainedBitEquiv, Nat.zero_lt_of_lt (s x).isLt]
  · intro x i hi
    cases i <;> first | rfl | contradiction

end WUP.GeneralTomography.RetainedBank
