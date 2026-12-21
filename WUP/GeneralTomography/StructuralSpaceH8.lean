import WUP.GeneralTomography.StructuralSpaceH8Assembly
import WUP.GeneralTomography.StructuralSpaceH8Single

/-! # H.8. Simultaneous width, batch, copy and execution bounds -/
namespace WUP.GeneralTomography

/-- For each power of two in the allowed range, the same realized program
attains the reported width, copy count, work and state-uniform accuracy.
The constants are chosen independently of the instance and the bin count. -/
theorem thm_probe_space_structural :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧ StructuralSpaceBounds C d := by
  obtain ⟨C,d,hC,hs⟩ := structural_space_single_run unconditionalFiniteSynthSpec
  exact ⟨C,d,hC,structural_space_amplified hC hs⟩

end WUP.GeneralTomography
