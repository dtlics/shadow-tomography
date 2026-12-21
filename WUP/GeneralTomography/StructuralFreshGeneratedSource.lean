import WUP.GeneralTomography.StructuralGatePoly
import WUP.GeneralTomography.StructuralFreshGenerated

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork WUP.PauliTomography.UniformPair
open WUP.Foundations.CostedBatchProtocol WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000


open Classical in
theorem thm_source_generatedFresh_H5 :
    ∃ exp expA expS : ℕ, ∀ {n M S k_q : ℕ} {a : Fin M → ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (model : InputModel) (c : (i : Fin M) → SourceCircuit (a i) n S)
    (E : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (h : model.Supplies c E ε) (hz : ∀ i, zeroBlock (evalLocalCircuit (E i)) = (O i).mat),
    model.work c k_q ε ≤ model.cap (h3Size M n S ε) ∧
    let C := fun i => (E i).padToBudget
    let fsk := unconditionalFiniteSynthSpec
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let B := sharpFreshBatchSize M k_q ε
    let D := ⌊structuralFreshDepth n M S k_q ε⌋₊
    let W := D + M * J + 1
    (B : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 /
      (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    ∃ (cap : ℕ) (s : (j : Fin J) → FreshLevelSampler (ε := ε) fsk C O k_q j.val (J - 1 - j.val))
      (t : FreshTree n B (Fin J → PeelingSigns M)),
      have h : J * M ≤ W := by rw [Nat.mul_comm]; omega
      let P := t.lower (M := D) (packSigns h)
      let decode := readSigns h
      t = FreshTree.iterLevels J (fun j hist =>
        FreshTree.iterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val))
          (generatedStages hM hkq C O s j hist)) ∧
      (cap:ℝ) ≤ ((M:ℝ)/ε)^exp ∧
      (∀ j, IsFiniteSamplerWithZ j (s j) ∧ IsSourceSampler model.machine (fun i => (c i).pad) j (s j)) ∧
      (∀ j : Fin J, LevelCacheReady (ε := ε) M n S k_q j) ∧
      (∀ (j : Fin (peelingLevels ε)) (P:ℕ) (L:ℝ),
          let q : ℕ := 2^k_q
          let X := peelingX M (peelingLevels ε - 1 - j.val)
          let L_tot := paperLog (max 2 ((M:ℝ)*X*q/stageTVBudget M k_q ε j))
          1 ≤ P → (P:ℝ) ≤ 2048*L_tot → 1 ≤ L → L ≤ 2^140*L_tot → FreshWorkOK M q X P L cap) ∧
      freshGenerationCost s cap ≤ (peelingLevels ε : ℝ) * budget (budgetArg M n S ε) +
        freshTotalShots M k_q ε * ((finiteAccR M n S ε : ℝ)^17 + cap) ∧
      (let G := ⌊structuralFreshGates fsk n M S k_q ε⌋₊
       let Q := ⌊structuralFreshWidth n M S k_q ε⌋₊
       t.Buffered G Q (D * GateBuffer.cost G Q 1)) ∧
      (∑ j : Fin J, (PublicSchedule.freshScheduleWork M k_q J j.val : ℝ)) ≤ ((M:ℝ)/ε)^expS ∧
      freshArithmeticCost M k_q ε (generatedPrecision M k_q ε) ≤
        freshTotalShots M k_q ε * ((M:ℝ)/ε)^expA ∧
      ReportsThrough (ε := ε) t (structuralFreshCopies M k_q ε) (structuralFreshGates fsk n M S k_q ε)
        (structuralFreshWidth n M S k_q ε) (structuralFreshDepth n M S k_q ε) k_q ∧
      (P.worstCopies : ℝ) ≤ structuralFreshCopies M k_q ε ∧
      (P.worstGates : ℝ) ≤ structuralFreshGates fsk n M S k_q ε ∧
      (P.worstPeakQubits : ℝ) ≤ structuralFreshWidth n M S k_q ε ∧
      (P.worstBitOps : ℝ) ≤ 16 * ((D : ℝ) + 1) * W ∧
      ∀ st ρ,
        let realLaw := (P.toCostedK st (FreshTree.decodeK decode)).protocolLaw ρ
        let ideal := freshIdealProcessOfRealized hM hkq O fsk C (fun j => (s j).base) ρ
        let fail := fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|
        tvDist realLaw ideal ≤ 1 / (20 * (M : ℝ)^2) ∧
        probEvent ideal fail ≤ 1 / (10 * (M : ℝ)^2) ∧
        probEvent realLaw fail ≤ 3 / (20 * (M : ℝ)^2) := by
  obtain ⟨exp,expA,expS,hspec⟩ := thm_generatedFresh_H5
  refine ⟨exp,expA,expS,?_⟩
  intro n M S k_q a ε hM hS hε0 hε1 hMeps2 hkq hkq_le model c E O h hz
  refine ⟨h.work_le hM hS hε0 hε1 hMeps2 hkq hkq_le hz,?_⟩
  intro C fsk J q B D W
  obtain ⟨hb,cap,s,t,htree,hcap,hs,ht⟩ := hspec hM le_rfl hS hε0 hε1 hMeps2 hkq hkq_le
    C O (InputModel.norm_of_zero hz) (fun i => (zeroBlock_padToBudget _).trans (hz i))
  exact ⟨hb,cap,s,t,htree,hcap,fun j => ⟨hs j,h.samplers (hs j).1⟩,ht⟩

end WUP.GeneralTomography
