import WUP.GeneralTomography.FullStatementChecks
import WUP.GeneralTomography.StructuralSpaceFinite
import WUP.GeneralTomography.StructuralFiniteRetainedPoly

/-! # Theorem 2 with finite stage generation on both protocols -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding FeedbackWords SynthesisWork
open scoped Matrix.Norms.L2Operator
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Both work estimates apply to the amplified protocols, including median
postprocessing. The retained sampler generation bound is uniform in the input. -/
def Main2FiniteResult {n M a S : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (circs : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (ε δ C : ℝ) (d : ℕ) : Prop :=
  let η := min ε (1/2)
  let H := 11 * paperLog ((M : ℝ) / δ)
  let post := structuralAmpPost M (8 * paperLog ((M : ℝ) / ε)) δ
  let L := C * (((n : ℝ) + 1) * M * S / η)^d
  let G := retainedRunCost unconditionalFiniteSynthSpec n M S η
  let W := main2WorkPoly unconditionalFiniteSynthSpec C d n M S (1 / ε) (paperLog (1 / δ))
  StructuralRetainedResult unconditionalFiniteSynthSpec S O ε δ
    (fun _ P => StructuralRetainedRun (ε := η) P ∧ UniformRetainedRun circs O η P) ∧
  FiniteSpaceResult (spaceController finiteCompiledSlotCleanSimWord dynamicPrec)
    hn hM (k_q := 1) le_rfl circs O ε δ C d
    (4 * spaceBatchCoeff * paperLog M ^ 2 / ε ^ 2)
    (176 * spaceCopyCoeff * paperLog M ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2)
    (C * (4 * ((S : ℝ) + (n : ℝ) * paperLog M ^ 2 / ε ^ 2))) ∧
  (H * G + post ≤ W ∧ H * (L + peelingDispatchCost M (peelingLevels η) L) + post ≤ W) ∧
  (∃ A b : ℕ, ∀ u : ℕ, h3TotalCap u ≤ A*(u+1)^b)

theorem thm_main_general_finite :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧
    ∀ {n M a S : ℕ} {ε δ : ℝ} (hn : 1 ≤ n) (hM : 1 ≤ M),
      1 ≤ S → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ (circs : Fin M → LocalGateCircuitDesc a n S)
        (O : Fin M → HermitianMat (QubitVec n) ℂ),
      (∀ i, zeroBlock (evalLocalCircuit (circs i)) = (O i).mat) →
      Main2FiniteResult hn hM circs O ε δ C d := by
  obtain ⟨C,d,hC,space⟩ := thm_probe_space_finite
  refine ⟨C,d,hC,?_⟩
  intro n M a S ε δ hn hM hS he he1 hd hd1 circs O hz
  have haS := (circs ⟨0, hM⟩).haS
  have hO : ∀ i, ‖(O i).mat‖ ≤ 1 := fun i => by
    rw [← hz i]
    exact zeroBlock_norm_le_one (evalLocalCircuit_mem_unitary (circs i))
  obtain ⟨he',he1',h2⟩ := structural_eps_min hM he
  refine ⟨structural_retained_amplified hM he he1 hd hd1 unconditionalFiniteSynthSpec O _
    (thm_finite_retained_H3_single_run hn hM haS hS he' he1' h2 circs O hO hz), ?_,
    main2WorkPoly_joint (n:=n) (S:=S) (d:=d) unconditionalFiniteSynthSpec hM he he1 hd hC,
    h3TotalCap_poly⟩
  obtain ⟨hb,hc,hq⟩ := spaceRates_binary n M S ε δ
  rw [← hb, ← hc, ← hq]
  exact space hn hM haS hS he he1 hd hd1 (k_q := 1) le_rfl
    (by rw [pow_one]; exact le_max_left _ _) O hO circs hz

theorem thm_main_general_finite_varying_ancillas :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧
    ∀ {n M : ℕ} {a : Fin M → ℕ} {S : ℕ} {ε δ : ℝ} (hn : 1 ≤ n) (hM : 1 ≤ M),
      1 ≤ S → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ (circs : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
        (O : Fin M → HermitianMat (QubitVec n) ℂ),
      (∀ i, zeroBlock (evalLocalCircuit (circs i)) = (O i).mat) →
      Main2FiniteResult hn hM (fun i => (circs i).padToBudget) O ε δ C d := by
  obtain ⟨C,d,hC,h⟩ := thm_main_general_finite
  refine ⟨C,d,hC,?_⟩
  intro n M a S ε δ hn hM hS he he1 hd hd1 circs O hz
  exact h hn hM hS he he1 hd hd1 (fun i => (circs i).padToBudget) O
    (fun i => (zeroBlock_padToBudget _).trans (hz i))

end WUP.GeneralTomography
