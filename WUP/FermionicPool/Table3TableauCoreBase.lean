import WUP.FermionicPool.Table3CliffordCore
import WUP.Foundations.BitCost

/-!
# Assembling the signed Majorana tableau

Each row expansion provides a sign bit and Pauli letters. The common Clifford
compiler works on the letters alone. Its sign changes are XORed with the input
signs, with one charged gate per reported observable. In particular, the
algorithm does not compare real numbers or select representatives of matrices.
-/

namespace WUP.FermionicPool

open Matrix WUP.Foundations

namespace GroupTableau

variable {n k : ℕ}

/-- Circuit, negative-sign flags and Z masks. -/
abbrev Output (n k : ℕ) :=
  List (CliffordTGate n) × (Fin k → Bool) × (Fin k → Fin n → Bool)

/-- Generate every row, diagonalize the letters and correct the parity flags. -/
def assemble (rows : Fin k → BitComp (Bool × PauliString n))
    (diag : (Fin k → PauliString n) → BitComp (Output n k)) : BitComp (Output n k) :=
  (BitComp.mapFin k rows).bind fun a =>
    (diag fun r => (a r).2).bind fun d =>
      (BitComp.mapFin k fun r => bXor (a r).1 (d.2.1 r)).map fun flags =>
        (d.1, flags, d.2.2)

lemma assemble_val (rows : Fin k → BitComp (Bool × PauliString n))
    (diag : (Fin k → PauliString n) → BitComp (Output n k)) :
    (assemble rows diag).val =
      let d := (diag fun r => (rows r).val.2).val
      (d.1, fun r => xor (rows r).val.1 (d.2.1 r), d.2.2) := by
  simp only [assemble, BitComp.bind_val, BitComp.map_val, BitComp.mapFin_val]
  exact congrArg (fun flags => (_, flags, _)) (funext (BitComp.mapFin_val k _))

lemma assemble_steps (rows : Fin k → BitComp (Bool × PauliString n))
    (diag : (Fin k → PauliString n) → BitComp (Output n k)) :
    (assemble rows diag).steps =
      (∑ r, (rows r).steps) + ((diag fun r => (rows r).val.2).steps + k) := by
  simp [assemble, BitComp.mapFin_steps_eq, BitComp.mapFin_val, bXor]

lemma assemble_steps_le (rows : Fin k → BitComp (Bool × PauliString n))
    (diag : (Fin k → PauliString n) → BitComp (Output n k))
    (hrows : ∀ r, (rows r).steps ≤ 1000000 * (n + 1)^5)
    (hdiag : ∀ P, (diag P).steps ≤ 1000000 * (n + k + 1)^6) :
    (assemble rows diag).steps ≤ 10000000 * (n + k + 1)^7 := by
  rw [assemble_steps]
  let m := n + k + 1
  have hm : 0 < m := Nat.succ_pos _
  have hk : k ≤ m := by unfold m; omega
  have hp : m ^ 6 ≤ m ^ 7 := Nat.pow_le_pow_right hm (by decide)
  have hk' : k ≤ m ^ 7 := hk.trans (Nat.le_self_pow (by decide) m)
  have ha : ∑ r, (rows r).steps ≤ 1000000 * m ^ 7 := by
    calc
      _ ≤ ∑ _ : Fin k, 1000000 * (n + 1)^5 := Finset.sum_le_sum fun r _ => hrows r
      _ = k * (1000000 * (n + 1)^5) := by simp
      _ ≤ m * (1000000 * m^5) :=
        Nat.mul_le_mul hk (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold m; omega) _))
      _ = 1000000 * m^6 := by ring
      _ ≤ 1000000 * m^7 := Nat.mul_le_mul_left _ hp
  have hb : (diag fun r => (rows r).val.2).steps ≤ 1000000 * m ^ 7 :=
    (hdiag _).trans (Nat.mul_le_mul_left _ hp)
  change _ ≤ 10000000 * m ^ 7
  omega

/-- The output of diagonalization on the unsigned Pauli letters. -/
def PauliSpec (P : Fin k → PauliString n) (d : Output n k) : Prop :=
  IsPureClifford d.1 ∧ d.1.length ≤ 4 * n^2 ∧
    ∀ r, evalCliffordTWord d.1 * pauliMat (P r) * (evalCliffordTWord d.1)ᴴ =
      ((if d.2.1 r then -1 else 1 : ℝ) : ℂ) • diagZMat (d.2.2 r)

/-- The output of the full assembly, including the phases of the Majorana words. -/
def Spec (G : Fin k → Finset (Fin (2 * n))) (d : Output n k) : Prop :=
  IsPureClifford d.1 ∧ d.1.length ≤ 4 * n^2 ∧
    ∀ r, evalCliffordTWord d.1 * majoranaWord n (G r) * (evalCliffordTWord d.1)ᴴ =
      ((if d.2.1 r then -1 else 1 : ℝ) : ℂ) • diagZMat (d.2.2 r)

lemma assemble_spec (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    (rows : Fin k → BitComp (Bool × PauliString n))
    (diag : (Fin k → PauliString n) → BitComp (Output n k))
    (hrows : ∀ r, majoranaWord n (G r) =
      ((if (rows r).val.1 then -1 else 1 : ℝ) : ℂ) • pauliMat (rows r).val.2)
    (hdiag : ∀ P, (∀ r s, pauliMat (P r) * pauliMat (P s) =
      pauliMat (P s) * pauliMat (P r)) → PauliSpec P (diag P).val) :
    Spec G (assemble rows diag).val := by
  let P := fun r => (rows r).val.2
  have hp : ∀ r s, pauliMat (P r) * pauliMat (P s) = pauliMat (P s) * pauliMat (P r) := by
    intro r s
    have h := hcomm r s
    rw [hrows r, hrows s] at h
    cases hr : (rows r).val.1 <;> cases hs : (rows s).val.1 <;>
      simpa [hr, hs, P] using h
  obtain ⟨hpure, hlen, heq⟩ := hdiag P hp
  rw [assemble_val]
  refine ⟨hpure, hlen, fun r => ?_⟩
  let d := (diag P).val
  change evalCliffordTWord d.1 * majoranaWord n (G r) * (evalCliffordTWord d.1)ᴴ =
    ((if xor (rows r).val.1 (d.2.1 r) then -1 else 1 : ℝ) : ℂ) • diagZMat (d.2.2 r)
  rw [hrows r, Matrix.mul_smul, Matrix.smul_mul]
  change _ • (evalCliffordTWord d.1 * pauliMat (P r) * (evalCliffordTWord d.1)ᴴ) = _
  rw [heq r, smul_smul]
  congr 1
  cases hr : (rows r).val.1 <;> cases hs : (diag P).val.2.1 r <;> simp

end GroupTableau
end WUP.FermionicPool
