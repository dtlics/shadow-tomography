import WUP.GeneralTomography.StructuralFiniteRetainedCap
import WUP.GeneralTomography.StructuralSpaceH8Core

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding

/-- A controlled CNOT emits a 15-gate exact Toffoli. Every other
    elementary gate invokes a single two-qubit synthesis. -/
def retainedCTGateWork {d : ℕ} (p : ℕ) : CliffordTGate d → ℕ
  | .CNOT _ _ _ => 15
  | _ => structuralSKBitOps 2 p

def retainedCTWork {d : ℕ} (p : ℕ) (w : List (CliffordTGate d)) : ℕ :=
  (w.map (retainedCTGateWork p)).sum

theorem retainedCTWork_le {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (w : List (CliffordTGate d)) :
    retainedCTWork p w ≤ (w.length * ctrlCTGateMaxLen unconditionalFiniteSynthSpec p) *
      (1 + RetainedSynth.skCap p) := by
  have h15 : 15 ≤ ctrlCTGateMaxLen unconditionalFiniteSynthSpec p := le_max_left _ _
  have hc := RetainedSynth.skCap_le (by decide : 2 ≤ 4) hp le_rfl
  have gate (g : CliffordTGate d) : retainedCTGateWork p g ≤
      ctrlCTGateMaxLen unconditionalFiniteSynthSpec p * (1 + RetainedSynth.skCap p) := by
    have h1 := Nat.mul_le_mul_right (1 + RetainedSynth.skCap p) h15
    apply le_trans _ h1
    cases g <;> simp only [retainedCTGateWork] <;> omega
  induction w with
  | nil => simp [retainedCTWork]
  | cons g w ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_mul, Nat.add_comm]
    exact Nat.add_le_add (gate g) ih

end WUP.GeneralTomography

