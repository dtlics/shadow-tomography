import WUP.GeneralTomography.StructuralFiniteRetainedPoly
import WUP.GeneralTomography.StructuralGatePoly
import WUP.FermionicPool.Table3GenerationCost

/-! Link finite retained execution and source evaluation on one sampler family. -/
noncomputable section
namespace WUP.FermionicPool.RetainedRow
open WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding
open WUP.PauliTomography.UniformPair WUP.GeneralTomography.SynthesisWork
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- A generation charge for the very samplers used in the protocol. -/
def SourceRun {n M B : ℕ} (D : InputModel)
    (src : Fin M → SourceCircuit 0 (n+1) (n+1))
    (C : Fin M → LocalGateCircuitDesc 0 (n+1) (n+1))
    (O : Fin M → HermitianMat (QubitVec (n+1)) ℂ) (η : ℝ)
    (P : CostedBatchProtocol (QubitVec (n+1)) (Fin (peelingLevels η) → PeelingSigns M) B)
    (fee : ℕ) : Prop :=
  D.Supplies (a := fun _ => 0) src C η ∧
  StructuralRetainedRun (ε := η) P ∧ UniformRetainedRun C O η P ∧
  ∃ (s : FiniteH3Samplers C O η) (stages : H3Stages (n+1) M B η),
    P = h3Protocol (ε:=η) stages ∧
    (∀ j, IsFiniteSamplerWithZ j (s j) ∧ IsSourceSampler D.machine src j (s j) ∧
      LevelCacheReady M (n+1) (n+1) 1 j ∧ H3AcceptanceReady j (s j) ∧
      ∀ hist k σ, H3PhysicalStage σ (stages j hist k σ) ∧
        FiniteH3At j (s j) hist k.val σ (stages j hist k σ)) ∧
    fee = h3GenerationWork s + D.machine.inputCost src 1 η

theorem source_engine (D : InputModel) :
    ∃ A d : ℕ, ∀ {n M : ℕ} {η : ℝ}, 1 ≤ M → 0 < η → η ≤ 1 → 2 ≤ (M:ℝ) / η →
    ∀ (src : Fin M → SourceCircuit 0 (n+1) (n+1))
      (C : Fin M → LocalGateCircuitDesc 0 (n+1) (n+1))
      (O : Fin M → HermitianMat (QubitVec (n+1)) ℂ),
      D.Supplies (a := fun _ => 0) src C η →
      (∀ i, ‖(O i).mat‖ ≤ 1) →
      (∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) →
      RetainedOneBounds unconditionalFiniteSynthSpec (n+1) O η (fun _ P =>
        ∃ fee, SourceRun D src C O η P fee ∧ fee ≤ A * (generationSize n M η + 1)^d) := by
  have hp : Poly h3TotalCap := h3TotalCap_poly
  obtain ⟨A,d,hpoly⟩ := hp.add D.cap_poly
  refine ⟨A,d,?_⟩
  intro n M η hM hη hη1 hratio src C O h hnorm hz
  have hi := InputModel.work_unpadded_le (model := D) (src := src) (k_q := 1)
    hM (by omega) (by omega) hη hη1 hratio le_rfl (by omega) C O hnorm hz h
  obtain ⟨B,q,u,P,hB,hc,hq,hd,ha,hg,hw,hz',hfail,hphys,hgen⟩ :=
    thm_finite_retained_H3_single_run (by omega) hM (by omega) (by omega)
      hη hη1 hratio C O hnorm hz
  have hcopy := hgen
  obtain ⟨s,stages,heq,hs,hg',_⟩ := hgen
  refine ⟨B,q,u,P,hB,hc,hq,hd,ha,hg,hw,hz',hfail,
    h3GenerationWork s + D.machine.inputCost src 1 η,
    ⟨h,hphys,hcopy,s,stages,heq,?_,rfl⟩,?_⟩
  · exact fun j => ⟨(hs j).1, (hs j).1.1.fromSource h, (hs j).2⟩
  · exact (Nat.add_le_add (hg'.trans (Nat.le_add_left _ _)) hi).trans
      (hpoly (generationSize n M η))

end WUP.FermionicPool.RetainedRow

