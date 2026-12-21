import WUP.FermionicPool.ShortUnrankCore
import WUP.FermionicPool.ShortUnrankComb
import WUP.FermionicPool.ShortUnrankStep

namespace WUP.FermionicPool.ShortUnrank
open WUP.Foundations WUP.LowerBounds

/-- The accepted binary index is converted in place to the half-filled
occupation string. All other wires, including the original index, are clean.
The circuit uses only X, CNOT and Toffoli. -/
theorem circuit (n Q : ℕ) (hQ : total n ≤ Q) :
    ∃ L : List (RealGate Q), L.length ≤ 2000 * (n + 1)^3 ∧ (∀ g ∈ L, g.isClassical) ∧
    ∀ r : Fin (Nat.choose n (n/2)), evalClassicalList L (input n Q r.val) =
      output n Q (fun i => decide ((equiv n r).val i = 1)) := by
  obtain ⟨L,hL,gL,pL⟩ := circuitOfStep hQ (@step n Q n Q hQ)
  refine ⟨L,hL,gL,fun r => ?_⟩
  rw [pL r]
  congr 1
  funext i
  rw [equiv_apply]
  cases bits n (n/2) r.val i.val <;> decide

/-- Running the very same gates backwards computes the index and removes
the occupation string, with no ancillary garbage in either direction. -/
theorem reversible (n Q : ℕ) (hQ : total n ≤ Q) :
    ∃ L : List (RealGate Q), L.length ≤ 2000 * (n + 1)^3 ∧ (∀ g ∈ L, g.isClassical) ∧
    (∀ r : Fin (Nat.choose n (n/2)), evalClassicalList L (input n Q r.val) =
      output n Q (fun i => decide ((equiv n r).val i = 1))) ∧
    ∀ x : HalfFilled n, evalClassicalList L.reverse
      (output n Q (fun i => decide (x.val i = 1))) = input n Q (rank n (n/2) x.val) := by
  obtain ⟨L,hL,gL,pL⟩ := circuit n Q hQ
  refine ⟨L,hL,gL,pL,fun x => ?_⟩
  have hx := pL ((equiv n).symm x)
  rw [Equiv.apply_symm_apply, equiv_symm_val] at hx
  rw [← hx, evalClassicalList_reverse]

end WUP.FermionicPool.ShortUnrank

