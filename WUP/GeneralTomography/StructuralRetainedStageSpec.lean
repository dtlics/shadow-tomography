import WUP.GeneralTomography.StructuralRetainedProtocol

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol

namespace WUP.GeneralTomography
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000

theorem h3StageSpec_of_core {n M a S : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (j : Fin (peelingLevels ε))
    (s : CoherentRealizedLevelSampler (ε := ε) fsk C O 1 j.val (peelingLevels ε - 1 - j.val))
    (hist : Fin j.val → PeelingSigns M) (k : ℕ) (σ : PeelingSigns M) :
    let l := peelingLevels ε - 1 - j.val
    let X := peelingX M l
    let K := peelingK M 1 j.val l
    let ξ_stage := stageTVBudget M 1 ε j / 2
    let R := fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) s.base.V_real s.base.hV_u
      (stageAccTable s.base.z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k σ) i
    let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
    let T := keepSteps (X : ℝ)
    let h_avg := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt := keepCounterCutoff T b_star
    let P_comp := sharpCompCutoff M T ξ_stage
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
      42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
    let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
    let p_bits : ℕ := 8 * T + p_extra
    let w_ram : ℕ := sharpRamWordBits T p_bits N_cnt

    ∀ (Λ : Fin (2 ^ (T * p_bits)) → Fin T → POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → Fin K → QubitVec n))
      (g b p q : ℕ), 1 ≤ M → ξ_stage < 1 →
      (∀ (ω : MState (Fin K → QubitVec n)) c j', keepCrossing T b_star (gridVec T p_bits c) = some j' →
        tvDist ((Λ c j').measure (ω ⊗ᴹ^ (B_blk * h_avg)))
          (structuralIdealCountLaw P_comp N_cnt (fun i => avgRegisterOp h_avg (R i)) b_star
            (productMState (productMState ω h_avg) B_blk) p_bits c j') ≤ ξ_stage / 6) →
      ((T * p_bits + g + b + p : ℕ) : ℝ) ≤ h3StageWork fsk n M K S ε →
      q ≤ h3Batch M ε * n + h3Extra M S ε →
      H3StageSpec j s hist k σ (costedLiftBlock K (h3Batch_ge M ε j)
        (structuralRetainedStageCore T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ g b p q)) := by
  intro l X K ξ_stage R η T h_avg B_blk b_star N_cnt P_comp α_max K_p p_extra p_bits w_ram
    Λ g b p q hM hξ_lt1 hcount hw hq
  let P := structuralRetainedStageCore T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ g b p q
  have hB := h3Batch_ge M ε j
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    have hh := costedLiftBlock_copies_real_le K hB P (C := (h3B X : ℝ))
      (fun t => Nat.cast_le.mpr (structuralRetainedStageCore_copies_le T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ g b p q t)) τ
    rw [← Nat.cast_mul] at hh
    exact Nat.cast_le.mp hh
  · exact costedLiftBlock_work_real_le K hB P fun t =>
      (Nat.cast_le.mpr (structuralRetainedStageCore_work_le T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ g b p q t)).trans hw
  · exact costedLiftBlock_peakQubits_le K hB P fun t =>
      (structuralRetainedStageCore_peak_le T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ g b p q t).trans hq
  · intro τ
    exact Nat.eq_zero_of_le_zero (costedLiftBlock_oracles_le K hB P (C := 0) (fun t =>
      (structuralRetainedStageCore_oracles_zero T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ g b p q t).le) τ)
  · intro ρ
    erw [costedLiftBlock_protocolLaw K hB P ρ]
    have h1 : 2 ^ 1 ≤ max 2 M := by omega
    have hξ : 0 < ξ_stage := half_pos (stageTVBudget_pos hM le_rfl h1 j)
    exact structuralRetainedStageCore_tvLe hM X (peelingX_ge_bounds M l).2.1 s.base.V_real s.base.hV_u
      s.base.z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k σ ξ_stage hξ hξ_lt1
      g b p q Λ (ρ ⊗ᴹ^ K) (hcount _)

end
end WUP.GeneralTomography
