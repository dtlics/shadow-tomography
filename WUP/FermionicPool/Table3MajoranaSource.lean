import WUP.FermionicPool.Table3MajoranaRecipe
import WUP.ADAPTGradients.StructuralL1PauliGate

/-! The flag stores the negative of the Majorana word sign. All other wires
carry unsigned Paulis. Every payload has three bits, independent of precision. -/
noncomputable section
namespace WUP.FermionicPool
open WUP.GeneralTomography WUP.ADAPTGradients.L1

def majoranaModel : InputModel := ⟨PauliTape.machine, 3, 1⟩

def majoranaSource (n : ℕ) (T : Finset (Fin (2*n))) : SourceCircuit 0 (n+1) (n+1) :=
  MajoranaRecipe.source PauliTape.code n T

theorem majoranaModel_supplies {M n : ℕ} (T : Fin M → Finset (Fin (2*n))) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    majoranaModel.Supplies (a := fun _ => 0) (fun i => majoranaSource n (T i))
      (fun i => liftedMajoranaLocalCircuitDesc n (T i)) ε := by
  intro i
  have hM : 1 ≤ M := Nat.zero_lt_of_lt i.isLt
  have h := h3PublicBound (n := n+1) (S := n+1) hM (Nat.succ_pos _) hε hε1
  simpa only [majoranaModel, InputModel.limit, pow_one, majoranaSource] using
    MajoranaRecipe.supplies PauliTape.code PauliTape.machine PauliTape.code_length
      PauliTape.entries_eq h.hn (T i)

end WUP.FermionicPool


