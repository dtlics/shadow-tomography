import WUP.GeneralTomography.StructuralSpacePublic
import WUP.GeneralTomography.StructuralSpaceSlotWorkDef
import WUP.GeneralTomography.StructuralSpaceIntegerSlot
import WUP.GeneralTomography.StructuralSpaceFiniteCell
import WUP.GeneralTomography.StructuralSpaceAffine
import WUP.GeneralTomography.StructuralSpaceFlat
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

/-- Charge synthesis for every slot even when a compiled word can be reused. -/
def integerSlotWork {M : ℕ} (j_t a_C q_M G_C G_E p_sel p_ctrl p_g r_sim m_sim : ℕ)
    (weights : Fin M → ℤ) (l f : ℕ) : ℕ :=
  let G_qeq := 2 * j_t * G_C + G_E +
      (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24)
  let G_ham := G_qeq + M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (unconditionalFiniteSynthSpec.gateCount 2 p_sel + 108 * (q_M + 1) + 12))
  finiteSlotWork p_sel p_ctrl p_g r_sim m_sim q_M G_ham weights l f

def CostedIntegerSlotSpec (gen : IntegerSlotCompiler) : Prop :=
    ∃ D : ℕ, ∀ {n K M k_q X j_t a_C a_E q_M L k d : ℕ} {W ξ Z : ℝ},
    1 ≤ M → 1 ≤ k_q → 2 ^ 12 * M ^ 3 ≤ X → 0 < ξ → ξ < 1 →
    j_t ≤ X → (L : ℝ) ≤ 2^56 * (M : ℝ) →
    1024 ≤ Z → unconditionalFiniteSynthSpec.constC ≤ Z → (M : ℝ) ≤ Z → ((2 ^ k_q : ℕ) : ℝ) ≤ Z →
    (X : ℝ) ≤ Z → 1 / ξ ≤ Z → (L : ℝ) ≤ Z → (k : ℝ) ≤ Z →
    (a_C : ℝ) ≤ Z → (2 : ℝ)^q_M ≤ Z → k = 2 ^ Nat.clog 2 k →
    ∀
    (hqM : M ≤ 2 ^ q_M) (haEC : a_E ≤ a_C) (hk : 1 ≤ k)
    (w_C : List (CliffordTGate (a_C + d)))
    (w_E : List (CliffordTGate (a_E + (q_M + d))))
    , (w_C.length:ℝ) ≤ Z → (w_E.length:ℝ) ≤ Z →
    ∃ p_sel p_ctrl p_g : ℕ, ∀
    (C_id : HermitianMat (QubitVec d) ℂ) (hC0 : 0 ≤ C_id) (hC1 : C_id ≤ 1)
    (E : Fin M → HermitianMat (QubitVec d) ℂ) (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (hUC_herm : (zeroBlock (reindexMat (splitAddEquiv a_C d) (evalCliffordTWord w_C))).IsHermitian)
    {δ_C : ℝ}
    (hUC_err : ‖zeroBlock (reindexMat (splitAddEquiv a_C d) (evalCliffordTWord w_C)) - C_id.mat‖ ≤ δ_C)
    (hUE_zb :
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_E (q_M + d)) (evalCliffordTWord w_E))) =
        paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0)
    (F : HermitianMat (QubitVec d) ℂ) (R : Fin M → HermitianMat (QubitVec d) ℂ)
    (weights : Fin M → ℤ) (l J f : ℕ) (_hJ : J = 2^f) (_hf : (f:ℝ) ≤ Z^10000) (_hl : 0 < l)
    (w : Fin M → ℝ) (lam c_glob : ℝ) {δ : ℝ}
    (_hw : ∀ i, |(weights i:ℝ)/J - w i| ≤ δ) (_hlam : |(l:ℝ)/J - lam| ≤ δ)
    (_hround : (1/2:ℝ) * ∑ i, (|(weights i:ℝ)/J| + |(l:ℝ)/J|) ≤
       2^87 * (M:ℝ)^2 * ((2 ^ k_q : ℕ):ℝ)^2 * (X:ℝ)^4)
    (hα_pos : 0 < (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|))

    (_hα_le : ((1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)) ≤ 2^87 * (M:ℝ)^2 * ((2 ^ k_q : ℕ):ℝ)^2 * (X:ℝ)^4)
    (_hH_ideal : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M),
      let Q_id := hermPow C_id j_t
      let QEQ_id : Fin M → HermitianMat (QubitVec d) ℂ := fun i =>
        ⟨Q_id.mat * (E i).mat * Q_id.mat, by
          show (Q_id.mat * (E i).mat * Q_id.mat)ᴴ = _
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Q_id.H.eq, (E i).H.eq, Matrix.mul_assoc]⟩
      hashedSlotHam F R lam b g = hashedSlotShiftedHam w lam b g QEQ_id + c_glob • 1)

    , δ_C ≤ slotCostDelta n K M (2 ^ k_q) X W ξ →
    ∃ (P : POVM (Fin L → SlotOutcome M k) (QubitVec d)) (G Q H : ℕ),
      (P = integerSlotPOVM gen L j_t p_sel p_ctrl p_g
        (hashedRSlot M (2^k_q) X) (hashedMSlot n K M (2^k_q) X W (ξ/4))
        (hashedPCoin n K M (2^k_q) X W (ξ/4)) hqM haEC hk w_C w_E weights l J ∧
        (L:ℝ) * (integerSlotWork j_t a_C q_M w_C.length w_E.length p_sel p_ctrl p_g
          (hashedRSlot M (2^k_q) X) (hashedMSlot n K M (2^k_q) X W (ξ/4)) weights l f : ℝ) ≤ Z^D) ∧
      ResetCert (Equiv.refl _) P G Q H ∧
      (G:ℝ) ≤ Z^D ∧ (H:ℝ) ≤ Z^D + d ∧
      (Q:ℝ) ≤ (d:ℝ) + 4*k + 100 * ((a_C : ℝ) + q_M + counterBits (2*j_t+1) +
        paperLog (max 2 ((M:ℝ)*X*((2 ^ k_q : ℕ):ℝ)/(ξ/4)))) ∧
      ∀ ω, tvDist (P.measure ω) ((multiSlotPOVM F R lam hk L).measure ω) ≤
        (L:ℝ)*M*δ + ξ / (hashedBTotal n K M (2 ^ k_q) X W : ℝ)

/-- Select the three synthesis precisions before reading any history. The same
layout and precisions serve all branches at the chosen feedback step. -/
def PublicShotSpec (gen : IntegerSlotCompiler) (precision : ℕ → ℝ → ℕ) : Prop :=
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
    let hp := mkHashedParams n K M q X W
    let a := publicLayout hp.r hp.g hp.s step_k.val v prec S.B_nat S.N_cnt S.M_cell
    ∃ p_sel p_ctrl p_g : ℕ, ∀ h : DepPrefix S.StepOut step_k.val,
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
        let l := publicLam hp.r (publicExp hp.g hp.s step_k.val) Lk (frac v prec)
        let P := integerSlotPOVM gen Lk j_t.val p_sel p_ctrl p_g
          (hashedRSlot M q X) (hashedMSlot n K M q X W ((ξ_stage/4)/4))
          (hashedPCoin n K M q X W ((ξ_stage/4)/4)) hqM haEC
          (hashedStepBins_pos n K M q X W step_k.val) w_C w_E (fun i => intWordToInt (y.val i))
          l (2^frac v prec)
        (∀ ρ, T.law ρ = finiteCellLaw S step_k.val (slotUnflatten (batchFlatEquiv K n) P)
          (hashedPCell n K M q X W ξ_stage) (ρ ⊗ᴹ^ K)) ∧
        let synth := integerSlotWork j_t.val a_C q_M w_C.length w_E.length p_sel p_ctrl p_g
          (hashedRSlot M q X) (hashedMSlot n K M q X W ((ξ_stage/4)/4))
          (fun i => intWordToInt (y.val i)) l (frac v prec)
        ∃ depth : ℝ, depth + y.steps + (Lk:ℝ)*synth ≤ R^D ∧
        T.BoundsR K (R^D) ((K:ℝ)*n + 4*kk + 100*((a_C:ℝ) + q_M + counterBits (2*j_t.val+1) +
          paperLog (max 2 ((M:ℝ)*X*q/((ξ_stage/4)/4))))) depth

end WUP.GeneralTomography
