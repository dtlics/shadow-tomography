import WUP.ADAPTGradients.GradientsAndPathsCore

namespace WUP.ADAPTGradients
open WUP.Foundations Matrix
noncomputable section

/-- Separate registers. The flag column is obtained by applying H then T twice
(or its adjoint twice). The data rotation has an irrelevant global phase. -/
def SweepShiftCost {n T : ℕ} (c : Fin T → ℝ) (P : Fin T → PauliString n) : Prop :=
  ∀ bl : Bool × Fin T, ∃ (w : List (CliffordTGate n)) (φ : ℂ),
    w.length + 3 ≤ 8 * n + 5 ∧ ‖φ‖ = 1 ∧
    let t := if bl.1 then tDagGate1Mat else tGate1Mat
    ∀ (v : QubitVec (n+1)) (y : QubitVec n),
      (t * t * hadamard1Mat) (v 0) 0 * evalCliffordTWord w (fun i => v i.succ) y =
        φ * revShiftFlagIso c P bl v y

theorem sweepShiftCost {n T : ℕ} (c : Fin T → ℝ) (P : Fin T → PauliString n) :
    SweepShiftCost c P := by
  intro bl
  let pos := decide (0 < WUP.LowerBounds.boolSign bl.1 * coeffSign (c bl.2))
  obtain ⟨φ, hφ, hw⟩ := evalCliffordTWord_pauliPiOver4 (c bl.2) (P bl.2) bl.1
  refine ⟨pauliPiOver4Word (P bl.2) pos, φ, ?_, hφ, ?_⟩
  · have := pauliPiOver4Word_length_le (P bl.2) pos
    omega
  intro t v y
  have hf : ∀ q, (t*t*hadamard1Mat) q 0 = (if bl.1 then ketNegY else ketPosY).vec q := by
    intro q
    unfold t
    cases bl.1 <;> fin_cases q <;>
      simp [tGate1Mat_mul_self, tDagGate1Mat_mul_self, ketNegY, ketPosY, Matrix.mul_apply,
        Fin.sum_univ_two, sGate1Mat, sDagGate1Mat, hadamard1Mat]
  rw [hf]
  unfold pos
  rw [hw]
  simp only [Matrix.smul_apply, smul_eq_mul, revShiftFlagIso, Matrix.of_apply]
  ring

end
end WUP.ADAPTGradients
