import WUP.GeneralTomography.StructuralSpaceCost
import WUP.GeneralTomography.StructuralSpaceReset

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512

/-- A uniform choice of precisions yields one certified reset POVM for all input states.
The gate count and classical depth use the same polynomial exponent. -/
theorem slotShotCost (fsk : FiniteSynthSpec) :
    ∃ D : ℕ, ∀ {n K M k_q X j_t a_C a_E q_M L k d : ℕ} {W ξ Z : ℝ},
    1 ≤ M → 1 ≤ k_q → 2 ^ 12 * M ^ 3 ≤ X → 0 < ξ → ξ < 1 →
    j_t ≤ X → (L : ℝ) ≤ 2^56 * (M : ℝ) →
    1024 ≤ Z → fsk.constC ≤ Z → (M : ℝ) ≤ Z → ((2 ^ k_q : ℕ) : ℝ) ≤ Z →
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
    (w : Fin M → ℝ) (lam c_glob : ℝ)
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
      ResetCert (Equiv.refl _) P G Q H ∧
      (G:ℝ) ≤ Z^D ∧ (H:ℝ) ≤ Z^D + d ∧
      (Q:ℝ) ≤ (d:ℝ) + 4*k + 100 * ((a_C : ℝ) + q_M + counterBits (2*j_t+1) +
        paperLog (max 2 ((M:ℝ)*X*((2 ^ k_q : ℕ):ℝ)/(ξ/4)))) ∧
      ∀ ω, tvDist (P.measure ω) ((multiSlotPOVM F R lam hk L).measure ω) ≤
        ξ / (hashedBTotal n K M (2 ^ k_q) X W : ℝ) := by

  obtain ⟨D,hD⟩ := slotCost_bounds fsk
  refine ⟨D, ?_⟩
  intro n K M k_q X j_t a_C a_E q_M L k d W ξ Z hM hkq hX hξ hξ1 hj hL hZ hf hMZ hqZ hXZ
    hξZ hLZ hkZ haZ hmZ hpow hqM haEC hk w_C w_E C_id hC0 hC1 E hE0 hE1 hUC δ_C hUC_err hUE
    F R w lam c_glob hα_pos hα_le hH hCZ hEZ hδ

  obtain ⟨p_sel,p_ctrl,p_g,hsel,hctrl,hg,hQ,hG,herr⟩ :=
    hD (n := n) (K := K) (W := W) hM hkq hX hξ hξ1 hj hL hZ hf hMZ hqZ hXZ hξZ hLZ hkZ
      hCZ hEZ haZ hmZ
  let q := 2 ^ k_q
  let r_sim := hashedRSlot M q X
  let m_sim := hashedMSlot n K M q X W (ξ/4)
  let p_coin := hashedPCoin n K M q X W (ξ/4)
  have hr : 1 ≤ r_sim := le_max_left _ _
  have hstep : ((1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)) / (r_sim : ℝ) ≤ 1 / 2 := by
    have hr' : (0:ℝ) < r_sim := by exact_mod_cast hr
    apply (div_le_iff₀ hr').mpr
    let ub := (2:ℝ)^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4
    have hb : 2 * ub ≤ (r_sim:ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right 1 ⌈2*ub⌉₊))
    exact hα_le.trans (show ub ≤ _ by linarith only [hb])
  have result := evalCliffordTWord_compiledSlotSeqReset (L := L) (j_t := j_t)
    fsk p_sel p_ctrl p_g r_sim m_sim p_coin hsel hctrl hg hr hqM haEC hk
    w_C w_E C_id hC0 hC1 E hE0 hE1 hUC hUC_err hUE F R w lam c_glob hα_pos hstep hH
  let a_qeq := fixProdAncWidth (2 * j_t + 1) a_C
  let w_qeq : List (CliffordTGate (a_qeq + (q_M + d))) :=
    embedCliffordTWord (fixProdAncFirstWireEquiv (2 * j_t + 1) a_C (q_M + d)).symm.toEmbedding
      (compiledFilteredQEQWord (j_t := j_t) haEC w_C w_E)
  let a_ham := slotHamAncWidth a_qeq q_M
  let q_work := h7AncCount m_sim a_ham
  let w_slot := fun b g => compiledSlotCleanSimWord (k := k) fsk p_sel p_ctrl p_g r_sim m_sim hqM w lam b g w_qeq
  let e_sim : QubitVec q_work × (QubitVec (4 * k) × QubitVec d) ≃ QubitVec (q_work + (4 * k + d)) :=
    (Equiv.prodCongr (Equiv.refl _) (splitAddEquiv (4 * k) d)).trans (splitAddEquiv q_work (4 * k + d))
  let V_slot := fun b g => reindexMat e_sim (evalCliffordTWord (w_slot b g))
  have hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (QubitVec q_work × (QubitVec (4 * k) × QubitVec d)) ℂ :=
    fun b g => reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)

  have cert := compMultiSlotPOVM_reset (L := L) hk hpow p_coin w_slot (result MState.uniform).1
  refine ⟨compMultiSlotPOVM (L := L) hk p_coin V_slot hV_slot, _, _, _, cert, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hG
    apply Nat.cast_le.mpr
    exact (Nat.mul_le_mul_left L (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))).trans
      (Nat.le_add_right _ _)
  · rw [Nat.cast_add]
    refine add_le_add (le_trans ?_ hG) le_rfl
    apply Nat.cast_le.mpr
    refine Nat.add_le_add ?_ le_rfl
    apply Nat.mul_le_mul_left
    exact (fun (a b c : ℕ) => show b+c ≤ a+b+c by omega) _ _ _
  · refine le_trans ?_ (add_le_add (le_refl ((d:ℝ) + 4*k)) hQ)
    change ((d + q_work + 4*k : ℕ) : ℝ) ≤ (d:ℝ) + 4*k + q_work
    rw [Nat.cast_add, Nat.cast_add d q_work, Nat.cast_mul, Nat.cast_ofNat]
    exact le_of_eq (add_right_comm _ _ _)
  · intro ω
    rw [← seqResetMultiSlotDist_eq_compMultiSlotPOVM]
    exact (result ω).2.trans (herr _ _ hα_pos.le hα_le hδ)

end WUP.GeneralTomography
