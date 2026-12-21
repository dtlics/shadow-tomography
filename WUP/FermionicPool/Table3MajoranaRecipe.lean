import WUP.FermionicPool.Table3StructuralCore
import WUP.GeneralTomography.StructuralGatePoly
import WUP.ADAPTGradients.StructuralL1PauliGate

noncomputable section
namespace WUP.FermionicPool
open WUP.GeneralTomography WUP.Foundations WUP.ADAPTGradients WUP.BlockEncoding
set_option maxHeartbeats 1200000

lemma signedPauli_round (s : ℤ) (hs : s = 1 ∨ s = -1) (p : Pauli1) :
    (fun b => roundNearestMat b (mat1OfQubit
      (if decide (s = -1) then -pauli1Mat p else pauli1Mat p))) = signedPauli1Dyadic s p := by
  funext b x y
  simp only [roundNearestMat, mat1OfQubit, signedPauli1Dyadic, roundNearestComplex]
  rw [← L1.PauliTape.round_int, ← L1.PauliTape.round_int]
  rcases hs with rfl | rfl <;>
    simp [pauli1Mat_eq_re_im_int, Matrix.neg_apply]

namespace MajoranaRecipe
variable (code : Bool → Pauli1 → List Bool)

def source (n : ℕ) (T : Finset (Fin (2*n))) : SourceCircuit 0 (n+1) (n+1) where
  gates :=
    let s : ℤ := if majoranaWordSign n T = 1 then -1 else 1
    GateRecipe.one 0 (code (decide (s = -1)) .Y) ::
      (List.finRange n).map fun j =>
        GateRecipe.one ⟨j.val + 1, by omega⟩ (code false (majoranaWordPauli n T j))
  hlen := by simp
  haS := Nat.zero_le _

theorem supplies (P : GateMachine)
    (hlen : ∀ s p, (code s p).length = 3)
    (he : ∀ s p, P.entries 1 (code s p) =
      (fun b => roundNearestMat b (mat1OfQubit (if s then -pauli1Mat p else pauli1Mat p))))
    {n R : ℕ} (hn : n+1 ≤ R) (T : Finset (Fin (2*n))) :
    (source code n T).Supplies P (4*(R+1)) (liftedMajoranaLocalCircuitDesc n T) := by
  have hc : Nat.clog 2 (n+1) ≤ n := by
    apply Nat.clog_le_of_le_pow
    clear hn T
    induction n with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  have gate (i : Fin (0+(n+1))) (s : ℤ) (hs : s = 1 ∨ s = -1) (p : Pauli1) :
      GateRecipe.Supplies P (4*(R+1)) (.one i (code (decide (s = -1)) p))
        (signedPauliLocalGate i s hs p) := by
    have h := (he (decide (s = -1)) p).trans (signedPauli_round s hs p)
    unfold signedPauliLocalGate
    generalize_proofs hU ha
    revert ha
    rw [← h]
    intros
    apply GateRecipe.Supplies.one
    simp only [GateRecipe.bits, hlen, Nat.zero_add]
    omega
  unfold SourceCircuit.Supplies
  simp only [source, liftedMajoranaLocalCircuitDesc]
  refine List.Forall₂.cons (gate _ _ _ _) ?_
  induction List.finRange n with
  | nil => exact .nil
  | cons j js ih => exact .cons (gate _ 1 (Or.inl rfl) _) ih

end MajoranaRecipe
end WUP.FermionicPool

