import WUP.GeneralTomography.StructuralSpaceSlotWork
import WUP.GeneralTomography.StructuralSpacePublicScheduledShotBridge
import WUP.GeneralTomography.StructuralSpaceFiniteSlot

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512

set_option maxRecDepth 4096

/-- The implemented integer-weight compiler meets the reset and accuracy bounds,
with the actual finite circuit retained as the POVM witness. -/
theorem finiteScheduledIntegerSlotSpec : ScheduledIntegerSlotSpec finiteCompiledSlotCleanSimWord := by
  obtain ⟨D,hD⟩ := finiteSlotCost_bounds_fixed
  refine ⟨D, ?_⟩
  intro n K M k_q X j_t a_C a_E q_M L k d W ξ Z hM hkq hX hξ hξ1 hj hL hZ hf hMZ hqZ hXZ
    hξZ hLZ hkZ haZ hmZ hpow hqM haEC hk w_C w_E hCZ hEZ

  obtain ⟨ps,pc,pg,hfix,hsel,hctrl,hg,hsynth,hQ,hG,herr⟩ :=
    hD (n := n) (K := K) (W := W) hM hkq hX hξ hξ1 hj hL hZ hf hMZ hqZ hXZ hξZ hLZ hkZ
      hCZ hEZ haZ hmZ hqM
  intro den hξeq pp p_sel p_ctrl p_g
  rw [hξeq, PublicSchedule.publicPrecisions_eq] at hfix
  change (ps,pc,pg) = (p_sel,p_ctrl,p_g) at hfix
  simp only [Prod.mk.injEq] at hfix
  obtain ⟨hs,hc,hg'⟩ := hfix
  subst ps pc pg
  intro C_id hC0 hC1 E hE0 hE1 hUC δ_C hUC_err hUE
    F R weights l J f hJ_eq hfB hl w lam c_glob δ hw hlam hround hα_pos hα_le hH hδ
  let q := 2 ^ k_q
  let r_sim := hashedRSlot M q X
  let m_sim := hashedMSlot n K M q X W (ξ/4)
  let p_coin := hashedPCoin n K M q X W (ξ/4)
  have hr : 1 ≤ r_sim := le_max_left _ _
  have hJ : 0 < J := by rw [hJ_eq]; exact Nat.two_pow_pos f
  have hpos : 0 < (1/2:ℝ)*∑ i, (|(weights i:ℝ)/J| + |(l:ℝ)/J|) := by
    have hm : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    exact mul_pos (by norm_num) (Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty)
  have hstep : ((1 / 2 : ℝ) * ∑ i : Fin M, (|(weights i:ℝ)/J| + |(l:ℝ)/J|)) / (r_sim : ℝ) ≤ 1 / 2 := by
    have hr' : (0:ℝ) < r_sim := by exact_mod_cast hr
    apply (div_le_iff₀ hr').mpr
    let ub := (2:ℝ)^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4
    have hb : 2 * ub ≤ (r_sim:ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right 1 ⌈2*ub⌉₊))
    exact hround.trans (show ub ≤ _ by linarith only [hb])
  have result := eval_finiteCompiledSlotSeqReset (L := L) (j_t := j_t)
    p_sel p_ctrl p_g r_sim m_sim p_coin hsel hctrl hg hr hqM haEC hk
    w_C w_E C_id hC0 hC1 E hE0 hE1 hUC hUC_err hUE F R weights l J hJ hl w lam c_glob hw hlam hpos hstep hH
  let a_qeq := fixProdAncWidth (2 * j_t + 1) a_C
  let w_qeq : List (CliffordTGate (a_qeq + (q_M + d))) :=
    embedCliffordTWord (fixProdAncFirstWireEquiv (2 * j_t + 1) a_C (q_M + d)).symm.toEmbedding
      (compiledFilteredQEQWord (j_t := j_t) haEC w_C w_E)
  let a_ham := slotHamAncWidth a_qeq q_M
  let q_work := h7AncCount m_sim a_ham
  let w_slot := fun b g => finiteCompiledSlotCleanSimWord (k := k) p_sel p_ctrl p_g r_sim m_sim hqM weights l J b g w_qeq
  let e_sim : QubitVec q_work × (QubitVec (4 * k) × QubitVec d) ≃ QubitVec (q_work + (4 * k + d)) :=
    (Equiv.prodCongr (Equiv.refl _) (splitAddEquiv (4 * k) d)).trans (splitAddEquiv q_work (4 * k + d))
  let V_slot := fun b g => reindexMat e_sim (evalCliffordTWord (w_slot b g))
  have hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (QubitVec q_work × (QubitVec (4 * k) × QubitVec d)) ℂ :=
    fun b g => reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)

  have hsyn : (L:ℝ) * (integerSlotWork j_t a_C q_M w_C.length w_E.length p_sel p_ctrl p_g
      r_sim m_sim weights l f : ℝ) ≤ Z^D := by
    rw [hJ_eq, Nat.cast_pow, Nat.cast_ofNat] at hpos hround
    exact hsynth weights hfB hpos hround
  have cert := compMultiSlotPOVM_reset (L := L) hk hpow p_coin w_slot (result MState.uniform).1
  refine ⟨compMultiSlotPOVM (L := L) hk p_coin V_slot hV_slot, _, _, _, ⟨rfl,hsyn⟩, cert, ?_, ?_, ?_, ?_⟩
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
    refine (result ω).2.trans ?_
    have he := herr _ _ hα_pos.le hα_le hδ
    refine le_trans ?_ (add_le_add (le_refl ((L:ℝ)*M*δ)) he)
    exact (fun (L M δ x y z : ℝ) =>
      show L * (x + M*δ + y) + z ≤ L*M*δ + (L*(x+y)+z) by exact le_of_eq (by ring)) _ _ _ _ _ _

open FeedbackWords in
theorem structuralPublicScheduledHashedShot :
    PublicScheduledShotSpec finiteCompiledSlotCleanSimWord dynamicPrec :=
  scheduledShotOfIntegerSlot _ finiteScheduledIntegerSlotSpec

end WUP.GeneralTomography
