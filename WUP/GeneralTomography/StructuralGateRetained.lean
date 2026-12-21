import WUP.GeneralTomography.StructuralGatePoly
import WUP.GeneralTomography.StructuralFiniteRetainedPoly

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork WUP.PauliTomography.UniformPair
open WUP.Foundations.CostedBatchProtocol WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000


/-- The same H.3 stages, with fixed finite input evaluator and description
polynomial. Work includes all query tapes and their signed responses. -/
theorem thm_source_retained_H3 (D : InputModel) :
    ∃ A d : ℕ, ∀ {n M S : ℕ} {a : Fin M → ℕ} {ε : ℝ},
      1 ≤ n → 1 ≤ M → 1 ≤ S → 0 < ε → ε ≤ 1 → 2 ≤ (M:ℝ) / ε →
      ∀ (c : (i : Fin M) → SourceCircuit (a i) n S)
        (C : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
        (O : Fin M → HermitianMat (QubitVec n) ℂ),
      D.Supplies c C ε → (∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) →
      let F := fun i => (C i).padToBudget
      RetainedOneBounds unconditionalFiniteSynthSpec S O ε (fun B P =>
        StructuralRetainedRun (ε:=ε) P ∧ UniformRetainedRun F O ε P ∧
        ∃ (s : FiniteH3Samplers F O ε) (stages : H3Stages n M B ε),
          P = h3Protocol (ε:=ε) stages ∧
          (∀ j, IsSourceSampler D.machine (fun i => (c i).pad) j (s j) ∧
            IsFiniteSamplerWithZ j (s j) ∧ LevelCacheReady M n S 1 j ∧ H3AcceptanceReady j (s j) ∧
            ∀ hist k σ, H3PhysicalStage σ (stages j hist k σ) ∧
              FiniteH3At j (s j) hist k.val σ (stages j hist k σ)) ∧
          ∀ τ : P.Transcript, transcriptWork τ + h3GenerationWork s + D.work c 1 ε ≤
            A * (h3Size M n S ε + 1)^d) := by
  have hp : Poly h3TotalCap := h3TotalCap_poly
  obtain ⟨A,d,hpoly⟩ := hp.add D.cap_poly
  refine ⟨A,d,?_⟩
  intro n M S a ε hn hM hS he he1 hme c C O h hz F
  obtain ⟨B,q,u,P,hB,hc,hq,hd,ha,hg,hw,hz',hfail,hphys,hgen⟩ :=
    thm_finite_retained_H3_single_run hn hM le_rfl hS he he1 hme F O
      (InputModel.norm_of_zero hz) (fun i => (zeroBlock_padToBudget _).trans (hz i))
  refine ⟨B,q,u,P,hB,hc,hq,hd,ha,hg,hw,hz',hfail,hphys,hgen,?_⟩
  obtain ⟨s,stages,heq,hs,_,ht⟩ := hgen
  refine ⟨s,stages,heq, fun j => ⟨h.samplers (hs j).1.1,hs j⟩, fun τ => ?_⟩
  exact (Nat.add_le_add (ht τ) (h.work_le hM hS he he1 hme le_rfl (by omega) hz)).trans (hpoly _)

end WUP.GeneralTomography

