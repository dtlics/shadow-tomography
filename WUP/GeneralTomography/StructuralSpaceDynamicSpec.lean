import WUP.GeneralTomography.StructuralSpaceIntegerSlot
import WUP.GeneralTomography.StructuralSpaceFiniteCell
import WUP.GeneralTomography.StructuralSpaceAffine
import WUP.GeneralTomography.StructuralSpaceFlat
import WUP.GeneralTomography.StructuralSpaceShotCost
import WUP.GeneralTomography.StructuralSpaceReset
import WUP.GeneralTomography.StructuralSpacePilot
import WUP.GeneralTomography.StructuralResetReindex
import WUP.PauliTomography.StructuralResetLift
import WUP.Foundations.StructuralResetLift

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512

open FeedbackWords WUP.FeedbackInfo
set_option maxRecDepth 4096

def DynamicShotSpec (gen : IntegerSlotCompiler) (precision : ℕ → ℝ → ℕ) : Prop :=
    ∃ D : ℕ, ∀ {n M k_q X K B a_C a_E q_M : ℕ} [NeZero M]
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X) (hKB : K ≤ B)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (hqM : M ≤ 2 ^ q_M) (haEC : a_E ≤ a_C)
    (w_C : List (CliffordTGate (a_C + K*n)))
    (w_E : List (CliffordTGate (a_E + (q_M + K*n))))
    (C : HermitianMat (Fin K → QubitVec n) ℂ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (hUC : (zeroBlock (reindexMat (pilotDataLayout a_C K n) (evalCliffordTWord w_C))).IsHermitian)
    (hUE :
      let eAD := (Equiv.prodCongr (qubitVecEquivFin q_M).symm (batchFlatEquiv K n)).trans (splitAddEquiv q_M (K*n))
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_E (q_M + K*n)) (evalCliffordTWord w_E))) =
        paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0)
    (QEQ R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hQEQ : ∀ i, (QEQ i).mat = (hermPow C j_t.val).mat * (E i).mat * (hermPow C j_t.val).mat)
    (hR_eq : ∀ i, R' i = (1 / 2 : ℝ) • QEQ i)
    (hD_eq : ∀ i, D' i = (1 / 4 : ℝ) • QEQ i)
    (hD_ge : ∀ i, R' i ^ 2 ≤ D' i)
    (step_k : Fin ((mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).g *
      (mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).s + 1))
    (R : ℝ),
    let q : ℕ := 2 ^ k_q
    let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
    let S := hashedFeedbackSpec (W := W) hM
      (by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; omega) hX R' D' hD_ge
    let Lk := hashedStepSlots n K M q X W step_k.val
    let kk := hashedStepBins n K M q X W step_k.val
    ‖zeroBlock (reindexMat (pilotDataLayout a_C K n) (evalCliffordTWord w_C)) - C.mat‖ ≤
      slotCostDelta n K M q X W (ξ_stage/4) →
    1024 ≤ R → unconditionalFiniteSynthSpec.constC ≤ R → (M : ℝ) ≤ R → (q : ℝ) ≤ R → (X : ℝ) ≤ R →
    4 / ξ_stage ≤ R → (Lk : ℝ) ≤ R → (kk : ℝ) ≤ R → (w_C.length : ℝ) ≤ R →
    (w_E.length : ℝ) ≤ R → (a_C : ℝ) ≤ R → (2 : ℝ)^q_M ≤ R → (K : ℝ)*n ≤ R →
    (hashedPCell n K M q X W ξ_stage : ℝ) ≤ R →
    let v := cap M q X
    let prec := precision v ξ_stage
    ∃ a : Layout step_k.val M (BitWord (width v+(frac v prec+guard v)+1)),
    ∀ h : DepPrefix S.StepOut step_k.val,
    let y := online step_k.val M v prec (fun j => S.B_nat j.val) (fun j => S.N_cnt j.val)
      a (tape S v h)
    let yp := S.yPastOfPrefix step_k.isLt.le h
    (y.steps:ℝ) ≤ R^D ∧
    (∀ i, |(intWordToInt (y.val i):ℝ) / 2^frac v prec - weight S step_k yp i| ≤ 1 / 2^prec) ∧
    ∃ T : ResetFreshTree n B (S.ShotVal step_k.val),
      T.BoundsR K (R^D) ((K:ℝ)*n + 4*kk + 100*((a_C:ℝ) + q_M + counterBits (2*j_t.val+1) +
        paperLog (max 2 ((M:ℝ)*X*q/((ξ_stage/4)/4))))) (R^D) ∧
      (∀ ρ, tvDist (T.law ρ) ((S.oneShotProto step_k yp).protocolLaw (ρ ⊗ᴹ^ K)) ≤
        ξ_stage / (hashedBTotal n K M q X W : ℝ)) ∧
      (∃ p_sel p_ctrl p_g : ℕ,
        let lam := 2*S.u step_k / Real.sqrt (Lk:ℝ)
        let P := integerSlotPOVM gen Lk j_t.val p_sel p_ctrl p_g
          (hashedRSlot M q X) (hashedMSlot n K M q X W ((ξ_stage/4)/4))
          (hashedPCoin n K M q X W ((ξ_stage/4)/4)) hqM haEC
          (hashedStepBins_pos n K M q X W step_k.val) w_C w_E (fun i => intWordToInt (y.val i))
          ⌈lam * 2^frac v prec⌉₊ (2^frac v prec)
        ∀ ρ, T.law ρ = finiteCellLaw S step_k.val (slotUnflatten (batchFlatEquiv K n) P)
          (hashedPCell n K M q X W ξ_stage) (ρ ⊗ᴹ^ K)) ∧
      ∃ depth : ℝ, depth + y.steps ≤ R^D ∧
        T.BoundsR K (R^D) ((K:ℝ)*n + 4*kk + 100*((a_C:ℝ) + q_M + counterBits (2*j_t.val+1) +
          paperLog (max 2 ((M:ℝ)*X*q/((ξ_stage/4)/4))))) depth

end WUP.GeneralTomography
