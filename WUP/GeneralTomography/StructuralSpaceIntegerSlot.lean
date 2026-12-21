import WUP.GeneralTomography.StructuralSpaceCost
import WUP.GeneralTomography.StructuralSpaceReset

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512


/-- A slot compiler receives a common denominator and integer weights. The address,
batch and workspace dimensions are explicit in the type of each gate. -/
abbrev IntegerSlotCompiler := ∀ {M a_qeq q_M k d : ℕ},
    ℕ → ℕ → ℕ → ℕ → ∀ m_sim : ℕ, M ≤ 2 ^ q_M →
    (Fin M → ℤ) → ℕ → ℕ → (Fin M → Fin (4*k)) → QubitVec M →
    List (CliffordTGate (a_qeq + (q_M + d))) →
    List (CliffordTGate (h7AncCount m_sim (slotHamAncWidth a_qeq q_M) + (4*k+d)))

def integerSlotPOVM (gen : IntegerSlotCompiler) {M k d a_C a_E q_M : ℕ}
    (L j_t p_sel p_ctrl p_g r_sim m_sim p_coin : ℕ)
    (hqM : M ≤ 2 ^ q_M) (haEC : a_E ≤ a_C) (hk : 1 ≤ k)
    (w_C : List (CliffordTGate (a_C + d)))
    (w_E : List (CliffordTGate (a_E + (q_M + d))))
    (weights : Fin M → ℤ) (l J : ℕ) : POVM (Fin L → SlotOutcome M k) (QubitVec d) :=
  let a_qeq := fixProdAncWidth (2 * j_t + 1) a_C
  let w_qeq : List (CliffordTGate (a_qeq + (q_M + d))) :=
    embedCliffordTWord (fixProdAncFirstWireEquiv (2 * j_t + 1) a_C (q_M + d)).symm.toEmbedding
      (compiledFilteredQEQWord (j_t := j_t) haEC w_C w_E)
  let a_ham := slotHamAncWidth a_qeq q_M
  let q_work := h7AncCount m_sim a_ham
  let w_slot := fun b g => gen (k := k) p_sel p_ctrl p_g r_sim m_sim hqM weights l J b g w_qeq
  let e_sim : QubitVec q_work × (QubitVec (4 * k) × QubitVec d) ≃ QubitVec (q_work + (4 * k + d)) :=
    (Equiv.prodCongr (Equiv.refl _) (splitAddEquiv (4 * k) d)).trans (splitAddEquiv q_work (4 * k + d))
  let V_slot := fun b g => reindexMat e_sim (evalCliffordTWord (w_slot b g))
  have hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (QubitVec q_work × (QubitVec (4 * k) × QubitVec d)) ℂ :=
    fun _ _ => reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)

  compMultiSlotPOVM (L := L) hk p_coin V_slot hV_slot

def IntegerSlotSpec (gen : IntegerSlotCompiler) : Prop :=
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
    (weights : Fin M → ℤ) (l J : ℕ) (_hJ : 0 < J) (_hl : 0 < l)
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

    , (w_C.length:ℝ) ≤ Z → (w_E.length:ℝ) ≤ Z →
    δ_C ≤ slotCostDelta n K M (2 ^ k_q) X W ξ →
    ∃ (P : POVM (Fin L → SlotOutcome M k) (QubitVec d)) (G Q H : ℕ),
      (∃ p_sel p_ctrl p_g : ℕ, P = integerSlotPOVM gen L j_t p_sel p_ctrl p_g
        (hashedRSlot M (2^k_q) X) (hashedMSlot n K M (2^k_q) X W (ξ/4))
        (hashedPCoin n K M (2^k_q) X W (ξ/4)) hqM haEC hk w_C w_E weights l J) ∧
      ResetCert (Equiv.refl _) P G Q H ∧
      (G:ℝ) ≤ Z^D ∧ (H:ℝ) ≤ Z^D + d ∧
      (Q:ℝ) ≤ (d:ℝ) + 4*k + 100 * ((a_C : ℝ) + q_M + counterBits (2*j_t+1) +
        paperLog (max 2 ((M:ℝ)*X*((2 ^ k_q : ℕ):ℝ)/(ξ/4)))) ∧
      ∀ ω, tvDist (P.measure ω) ((multiSlotPOVM F R lam hk L).measure ω) ≤
        (L:ℝ)*M*δ + ξ / (hashedBTotal n K M (2 ^ k_q) X W : ℝ)

end WUP.GeneralTomography

