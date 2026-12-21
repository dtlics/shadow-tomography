import WUP.GeneralTomography.StructuralSpaceDynamicPlan
import WUP.GeneralTomography.StructuralSpacePublicScheduledShot

/-! # H.8 with finite-weight samplers and history-dependent integer slot compilation

Each lowered program has the same event probabilities as an explicit iterated
tree. Its stage certificates identify a finite pilot, the public feedback layouts,
the shot laws compiled from the actual integer output tape, and the uniform
terminal sign program. -/

namespace WUP.GeneralTomography
open FeedbackWords

theorem thm_probe_space_finite :
    ∃ C d, 1 ≤ C ∧ FiniteSpaceBounds (spaceController finiteCompiledSlotCleanSimWord dynamicPrec) C d :=
  finite_space_of_plan _ (space_dynamic_plan _ structuralPublicScheduledHashedShot)

theorem thm_probe_space_finite_structural :
    ∃ C d, 1 ≤ C ∧ StructuralSpaceBounds C d := by
  obtain ⟨C,d,hC,h⟩ := thm_probe_space_finite
  exact ⟨C,d,hC,h.structural⟩

end WUP.GeneralTomography

