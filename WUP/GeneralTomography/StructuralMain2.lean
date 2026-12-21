import WUP.GeneralTomography.StructuralSpaceH8
import WUP.GeneralTomography.StructuralRetainedH3
import WUP.GeneralTomography.StructuralMain2Polynomial

/-! # Theorem 2. Shadow tomography from finite block circuits -/
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

/-- Both implementations use the supplied block circuits. Each branch fixes
its realized protocol before quantification over the input state. The fresh
implementation takes q = 2 and reuses workspace across repetitions. The retained
implementation charges the compact seed draw and dispatch at every stage.
See `main2WorkPoly_joint` for a common polynomial bounding execution costs. -/
theorem thm_main_general_structural :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧
    ∀ {n M a S : ℕ} {ε δ : ℝ},
      1 ≤ n → 1 ≤ M → 1 ≤ S → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ (circs : Fin M → LocalGateCircuitDesc a n S)
        (O : Fin M → HermitianMat (QubitVec n) ℂ),
      (∀ i, zeroBlock (evalLocalCircuit (circs i)) = (O i).mat) →
      StructuralRetainedResult unconditionalFiniteSynthSpec S O ε δ
        (fun _ P => StructuralRetainedRun (ε := min ε (1/2)) P) ∧
      StructuralFreshResult S O ε δ C d
        (4 * spaceBatchCoeff * paperLog M ^ 2 / ε ^ 2)
        (176 * spaceCopyCoeff * paperLog M ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2)
        (C * (4 * ((S : ℝ) + (n : ℝ) * paperLog M ^ 2 / ε ^ 2))) := by
  obtain ⟨C,d,hC,space⟩ := thm_probe_space_structural
  refine ⟨C,d,hC,?_⟩
  intro n M a S ε δ hn hM hS he he1 hd hd1 circs O hz
  have haS := (circs ⟨0, hM⟩).haS
  have hO : ∀ i, ‖(O i).mat‖ ≤ 1 := fun i => by
    rw [← hz i]
    exact zeroBlock_norm_le_one (evalLocalCircuit_mem_unitary (circs i))
  obtain ⟨he',he1',h2⟩ := structural_eps_min hM he
  exact ⟨structural_retained_amplified hM he he1 hd hd1 unconditionalFiniteSynthSpec O _
    (thm_structural_retained_H3_single_run hn hM haS hS he' he1' h2
      unconditionalFiniteSynthSpec circs O hO hz),
    structural_space_binary space hn hM haS hS he he1 hd hd1 O hO circs hz⟩

end WUP.GeneralTomography
