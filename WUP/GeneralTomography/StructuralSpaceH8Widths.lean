import WUP.GeneralTomography.StructuralSpaceH8Core
import WUP.GeneralTomography.StructuralSpaceH8Rates
import WUP.GeneralTomography.StructuralFreshSampler

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000

def spaceH8WidthCoeff := (2 : ℝ)^50 * paperLog hashedCStar

theorem spaceH8Widths {n M a S k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    {fsk : FiniteSynthSpec} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (j : Fin (peelingLevels ε))
    (r : FreshLevelSampler (ε:=ε) fsk C O k_q j.val (peelingLevels ε - 1 - j.val)) :
    let l := peelingLevels ε - 1 - j.val
    let X := peelingX M l
    let K := peelingK M k_q j.val l
    let q : ℕ := 2^k_q
    let ξ := stageTVBudget M k_q ε j
    let a_C := lcuAncWidth r.base.w_anc r.base.q_M r.base.q_D 0
    let U := spaceH8WidthCoeff * spaceWidthRate n M S q ε
    ((K*n + pilotAncWidth X a_C : ℕ) : ℝ) ≤ U ∧
    ∀ (j_t : Fin X) (W : ℝ) (step : ℕ),
    (K:ℝ)*n + 4*(hashedStepBins n K M q X W step : ℝ) +
      100*((a_C:ℝ) + r.base.q_M + counterBits (2*j_t.val+1) +
        paperLog (max 2 ((M:ℝ)*X*q/(((ξ/2)/2)/4)))) ≤ U := by
  intro l X K q ξ a_C U
  have hX : 2 ^ 12 * M ^ 3 ≤ X := by
    have hM_le : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num : 1 < 2) M
    have hM3 : M ^ 3 ≤ 2 ^ (3 * Nat.clog 2 M) := by
      rw [Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hM_le 3
    calc
      _ ≤ 2 ^ 12 * 2 ^ (3 * Nat.clog 2 M) := Nat.mul_le_mul_left _ hM3
      _ = 2 ^ (12 + 3 * Nat.clog 2 M) := (Nat.pow_add 2 12 (3 * Nat.clog 2 M)).symm
      _ ≤ 2 ^ (12 + 3 * Nat.clog 2 M + l) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = X := rfl
  have hK : 1 ≤ K := Nat.two_pow_pos _
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM; omega
  have hξ : 0 < ξ := stageTVBudget_pos hM hkq hkq_le j
  have hξ1 : ξ < 1 := by
    have h1 : (1:ℝ) ≤ M := by exact_mod_cast hM
    have h2 : (1:ℝ) ≤ peelingLevels ε := by exact_mod_cast (show 1 ≤ peelingLevels ε by have := j.isLt; omega)
    have h3 : (1:ℝ) ≤ peelingStages M k_q l := by
      exact_mod_cast (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).1
    change 1 / (20 * (M:ℝ)^2 * (peelingLevels ε:ℝ) * peelingStages M k_q l) < 1
    rw [div_lt_iff₀ (by positivity), one_mul]
    calc
      (1:ℝ) < 20 * (1:ℝ)^2 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  let L := paperLog (max 2 ((M:ℝ)*X*q/ξ))
  let g := Nat.clog 2 (X^2)
  let b := 2 ^ Nat.clog 2 (n*K + Nat.ceil (Real.logb 2
    (hashedCStar * (q:ℝ) * ((g:ℝ)+1))))
  let V := (2:ℝ)^40 * paperLog hashedCStar * spaceWidthRate n M S q ε
  have hU : U = 1024*V := by unfold U spaceH8WidthCoeff V; ring
  obtain ⟨_, _, _, _, hlive, _⟩ :=
    thm_probe_space_ideal_of_engine hn hM hS hε0 hε1 hMeps2 zero_lt_one le_rfl hkq hkq_le O hO
      hashedFeedbackRateSpec_of_feedbackInfo
  have hb := hlive j
  rw [hashedFeedbackRateSpec_of_feedbackInfo_C_star] at hb
  change ((n*K:ℕ):ℝ) + 8 * (b:ℝ) + 75 * ((S:ℝ)+450*paperLog ((M:ℝ)/ε)) ≤ V at hb
  rw [Nat.mul_comm n K, Nat.cast_mul] at hb
  have hex : 64*(L+1) ≤ V := space_extra_precision_qubits_le (S:=S) hn hM hε0 hε1 hMeps2
    hkq hkq_le hashedCStar j
  obtain ⟨hl, he, _, _, _, _, hg⟩ := stageLog_bounds hM hkq hX hξ hξ1
  change 13 ≤ L at hl
  change L = Real.logb 2 ((M:ℝ)*X*q/ξ) at he
  change (g:ℝ) ≤ 2*L+1 at hg
  have hcs : 2*X ≤ X^2 := by nlinarith
  have hM3 : M ≤ M^3 := by simpa using Nat.pow_le_pow_right hM (by decide : 1 ≤ 3)
  have hmq : (r.base.q_M:ℝ) ≤ g := by
    rw [r.base.hqM_eq]
    exact Nat.cast_le.mpr (Nat.clog_mono_right 2 (by omega))
  have hcb : (counterBits (X-1):ℝ) ≤ g :=
    Nat.cast_le.mpr (Nat.clog_mono_right 2 (show X-1+1 ≤ X^2 by omega))
  have hanc := (r.hcoh_effect 0 0 (by simp) (fun _ _ => 0) (by simp) false).2.1
  have ha : (a_C:ℝ) ≤ 75*((S:ℝ)+452*paperLog ((M:ℝ)/ε)) + 2*(r.base.q_M:ℝ)+1 := by
    unfold a_C lcuAncWidth
    simp only [Nat.cast_zero, mul_zero, add_zero] at hanc
    push_cast at hanc ⊢
    linarith only [hanc]
  have hkn : 0 ≤ (K:ℝ)*n := by positivity
  have hbn := Nat.cast_nonneg (α:=ℝ) b
  have hsn := Nat.cast_nonneg (α:=ℝ) S
  have hpn := paperLog_ge_one ((M:ℝ)/ε)
  rw [hU]
  constructor
  · unfold pilotAncWidth
    push_cast
    linarith only [hb,hex,ha,hcb,hmq,hg,hl,hkn,hbn,hsn,hpn]
  intro j_t W step
  have hc : (counterBits (2*j_t.val+1):ℝ) ≤ g :=
    Nat.cast_le.mpr (Nat.clog_mono_right 2 (show 2*j_t.val+1+1 ≤ X^2 by omega))
  have h4 := hashedStepBins_four_le_ub (W:=W) hn hK hM hkq hX step
  dsimp only at h4
  rw [hashedFeedbackRateSpec_of_feedbackInfo_C_star] at h4
  change 4*(hashedStepBins n K M q X W step:ℝ) ≤ 8*(b:ℝ)+8*(g:ℝ) at h4
  have hlog : paperLog (max 2 ((M:ℝ)*X*q/(((ξ/2)/2)/4))) = 4+L := by
    have ht := (stageLog_bounds hM hkq hX (show 0 < ξ/2/2/4 by positivity) (by linarith only [hξ1])).2.1
    change paperLog (max 2 ((M:ℝ)*X*q/(((ξ/2)/2)/4))) = Real.logb 2 _ at ht
    have hq : 0 < q := Nat.two_pow_pos _
    rw [ht, he, show (M:ℝ)*X*q/(((ξ/2)/2)/4) = 2^4*((M:ℝ)*X*q/ξ) by ring,
      Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [hlog]
  linarith only [hb,hex,ha,hc,hmq,hg,hl,hkn,hbn,hsn,hpn,h4]

end WUP.GeneralTomography
