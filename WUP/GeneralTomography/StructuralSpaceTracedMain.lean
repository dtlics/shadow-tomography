import WUP.GeneralTomography.StructuralSpaceTracedMainCore
import WUP.GeneralTomography.StructuralSpaceTracedStage

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding
set_option maxRecDepth 8192

abbrev TracedSpaceResult := SpaceResultWithTrace tracedController

theorem thm_traced_source_space_main (model : InputModel) :
    ∃ (C : ℝ) (d : ℕ) (A : ℝ) (b U v V w : ℕ), 1 ≤ C ∧ 1 ≤ A ∧
    ∀ {n M S k_q : ℕ} {a : Fin M → ℕ} {ε δ : ℝ},
    ∀ (hn : 1 ≤ n) (hM : 1 ≤ M), 1 ≤ S →
    0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    ∀ (hk : 1 ≤ k_q), 2 ^ k_q ≤ max 2 M →
    ∀ (c : (i : Fin M) → SourceCircuit (a i) n S)
      (E : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ),
    model.Supplies c E (min ε (1/2)) →
    (∀ i, zeroBlock (evalLocalCircuit (E i)) = (O i).mat) →
    TracedSpaceResult model c E O hn hM hk ε δ C d A b U v V w :=
  source_space_with_trace tracedController lift_spaceController model

end WUP.GeneralTomography
