import WUP.GeneralTomography.StructuralSweepGateBounds
import WUP.GeneralTomography.StructuralFreshBatchSweep


open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol

namespace WUP.GeneralTomography
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096


def SweepPulseEncoding {n M K B h T : ℕ} (fsk : FiniteSynthSpec) (S : ℕ) (ε Lξ : ℝ)
    (P N : ℕ) (Rbar : Fin M → HermitianMat (Fin h → Fin K → QubitVec n) ℂ) (b_star : ℝ)
    (p_bits : ℕ) : Prop :=
  ∃ (a G : ℕ) (δ : ℝ),
    (a:ℝ) ≤ 2^170 * (S + M + paperLog (M/ε)) ∧
    (G:ℝ) ≤ 2^300 * h3GBase fsk n 1 K S (h3GateLog n M S ε) ∧
    0 ≤ δ ∧ δ ≤ (2:ℝ)^(-(h3Prec (h3GateLog n M S ε):ℝ)/2) ∧
    ∀ (c : Fin (2 ^ (T * p_bits))) (j : Fin T) (i : Fin (j.val + 1)),
      retainedPulse B P N Rbar b_star p_bits c j i = 1 ∨
      RetainedSimInput (retainedDataEquiv (retainedBatchEquiv B h K n) M P)
        (retainedPulse B P N Rbar b_star p_bits c j i) (h3Taylor Lξ) a (h3Seg M Lξ) G δ

def SweepEncodingFor {n M a S : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) fsk C O 1 j.val (peelingLevels ε - 1 - j.val)) : Prop :=
  let J := paperLog ((M : ℝ) / ε)
  ∀ (acc : Fin M → Fin (2 ^ s.base.q_D) → ℕ), (∀ i y, acc i y ≤ 1) →
    ∀ (B h T P N p_bits : ℕ) (Lξ : ℝ),
      1 ≤ B → 1 ≤ h → 1 ≤ T → 0 < P → 1 ≤ N → 1 ≤ Lξ → Lξ ≤ 50*J →
      (B : ℝ) ≤ 2^25 * J → (h : ℝ) ≤ 2^20 * J →
      (P : ℝ) ≤ 2^49 * ((M : ℝ) + Lξ) → (N : ℝ) ≤ 2^49 * Lξ →
      SweepPulseEncoding (B := B) (T := T) fsk S ε Lξ P N
        (fun i => avgRegisterOp h ((1/2:ℝ) • compiledEffect (b := 0) s.base.V_real s.base.hV_u acc i))
        32768 p_bits

theorem sweepPulseEncoding_all {n M a S : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hMS : M ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) fsk C O 1 j.val (peelingLevels ε - 1 - j.val))
    (hp : ((2 * s.base.w_idx.length + 2 * s.base.q_M + 2 ^ s.base.q_M * 2 ^ s.base.q_D *
      (108 * (s.base.q_M + s.base.q_D) + 96) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (46 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
      ((peelingK M 1 j.val (peelingLevels ε - 1 - j.val) : ℝ) * (n : ℝ) +
        Real.sqrt (peelingK M 1 j.val (peelingLevels ε - 1 - j.val) : ℝ) * (S : ℝ)) *
      (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3)) :
    SweepEncodingFor j s := by
  let J := paperLog ((M : ℝ) / ε)
  intro acc hacc B h T P N p_bits Lξ hB hh hT hP hN hLξ hle hB' hh' hP' hN'
  let K := peelingK M 1 j.val (peelingLevels ε - 1 - j.val)
  let q := s.base.q_M
  let R := fun i => avgRegisterOp h ((1/2:ℝ) • compiledEffect (b := 0) s.base.V_real s.base.hV_u acc i)
  let L := h3GateLog n M S ε
  let p := h3Prec L
  have hK : 1 ≤ K := Nat.two_pow_pos _
  have hprec : 1 ≤ p := h3Prec_pos (paperLog_ge_one _)
  have hq : 2^q ≤ 2*M := by unfold q; rw [s.base.hqM_eq]; exact pow_clog_two_le_two_mul hM
  have hq' : (q : ℝ) ≤ 4*J := by
    unfold q
    rw [s.base.hqM_eq]
    have hm : (0:ℝ) < M := Nat.cast_pos.mpr hM
    have hm' : paperLog (M:ℝ) ≤ J := WUP.Foundations.paperLog_mono hm (le_div_self hm.le hε hε1)
    have hJ : 1 ≤ J := paperLog_ge_one _
    linarith [clog_two_le_two_mul_paperLog M]
  obtain ⟨aA,aD,GA,GD,cA,cD,hcA,hcD,haA,haD,hGA,hGD,hA,hD⟩ :=
    s.sweepBatchEffects acc hacc hM hS hMS hε B h hB hh hB' hh' hp
  have hPmax : (P:ℝ) ≤ 2^49*(M + 50*J) := hP'.trans (by gcongr)
  have hNmax : (N:ℝ) ≤ 2^49*(50*J) := hN'.trans (by gcongr)
  have cost := sweepEncoding_bounds fsk hM hK hS hMS hε hε1 hq' hPmax hNmax haA haD hGA hGD
  let flag := retainedFlag M P N q hM hP
  have hZ := retainedCounterZ fsk p hprec hN s.hqM_le flag
  have hY := retainedCounterY fsk p hprec hN s.hqM_le flag
  refine ⟨_, _, _, cost.1, cost.2.1, cost.2.2.1, cost.2.2.2, ?_⟩
  exact h3RetainedSimInput R hM hT hq hN' hLξ rfl hcA hcD
    (fun ret β hβ => retainedEncode fsk p hprec (retainedBatchEquiv B h K n) R
      s.hqM_le hN ret hβ (by linarith) (by linarith) hA hD hZ hY) p_bits

lemma sweepStageWork_le {M : ℕ} (fsk : FiniteSynthSpec) (n K S : ℕ) (ε : ℝ) (hM : 1 ≤ M) :
    sweepStageWork fsk n M K S ε ≤ h3StageWork fsk n M K S ε := by
  have h := paperLog_ge_one (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
  unfold sweepStageWork h3StageWork
  have hmul : Real.sqrt (K:ℝ) ≤ Real.sqrt (K:ℝ) * M :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast hM)
  gcongr

theorem sweepStage {n M a S : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S) (hMS : M ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) fsk C O 1 j.val (peelingLevels ε - 1 - j.val))
    (hp : ((2 * s.base.w_idx.length + 2 * s.base.q_M + 2 ^ s.base.q_M * 2 ^ s.base.q_D *
      (108 * (s.base.q_M + s.base.q_D) + 96) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (46 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
      ((peelingK M 1 j.val (peelingLevels ε - 1 - j.val) : ℝ) * (n : ℝ) +
        Real.sqrt (peelingK M 1 j.val (peelingLevels ε - 1 - j.val) : ℝ) * (S : ℝ)) *
      (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3))
    (hist : Fin j.val → PeelingSigns M) (k : ℕ) (σ : PeelingSigns M) :
    ∃ Y : CostedBatchProtocol (QubitVec n) (PeelingSigns M) (h3Batch M ε),
      H3StageSpec j s.toCoherentRealizedLevelSampler hist k σ Y ∧ H3PhysicalStage σ Y ∧
      ∀ τ : Y.Transcript, (transcriptWork τ : ℝ) ≤ sweepStageWork fsk n M
        (peelingK M 1 j.val (peelingLevels ε - 1 - j.val)) S ε := by
  have enc := sweepPulseEncoding_all hM hS hMS hε0 hε1 j s hp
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
  let L_X : ℝ := paperLog (X : ℝ)
  let Lξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
  let J := paperLog ((M : ℝ) / ε)
  let L := h3GateLog n M S ε
  have hξ : 0 < ξ_stage := half_pos (stageTVBudget_pos hM le_rfl (by omega) j)
  have hξ1 : ξ_stage < 1 := h3Budget_lt_one hM j
  have hX : 256 ≤ X := (peelingX_ge_bounds M l).2.1
  have hK : 1 ≤ K := Nat.two_pow_pos _
  have hbds := structural_retained_stage_param_bounds hM hX hξ hξ1
  have hT : 1 ≤ T := (show 1 ≤ 13 by decide).trans hbds.hT13
  have hJ : 1 ≤ J := paperLog_ge_one _
  have hL : 1 ≤ L := paperLog_ge_one _
  have hJL : J ≤ L := paperLog_Meps_le_L_gate hM hS hε0
  have hLξ : 1 ≤ Lξ := paperLog_ge_one _
  have hle : Lξ ≤ 50*J := h3StageLogArg_half_le hM hε0 hε1 hMeps2 j
  have hT' : (T:ℝ) ≤ 5*Lξ := hbds.hT_le.trans (by gcongr; exact hbds.hLX_le_Lξ)
  have hXJ : L_X ≤ 50*J := hbds.hLX_le_Lξ.trans hle
  have hh : (h_avg:ℝ) ≤ 2^20 * J := hbds.hh_le.trans (by linarith)
  have hB : (B_blk:ℝ) ≤ 2^25 * J := hbds.hB_le.trans (by linarith)
  let acc := stageAccTable s.base.z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k σ
  have henc : SweepPulseEncoding (B := B_blk) (T := T) fsk S ε Lξ P_comp N_cnt
      (fun i => avgRegisterOp h_avg (R i)) b_star p_bits := by
    have hbe : b_star = 32768 := hbds.hb_eq
    rw [hbe]
    exact enc acc (stageAccTable_le_one _ _ _ _ _) B_blk h_avg T P_comp N_cnt p_bits Lξ
      hbds.hB1 hbds.hh1 hT hbds.hP_pos hbds.hN1 hLξ hle hB hh hbds.hP_le
      (hbds.hN_le.trans (by gcongr; exact hbds.hLX_le_Lξ))
  obtain ⟨a₁,G,δ,ha₁,hG,hδ,hd,henc⟩ := henc
  let p := h3Prec L
  let r := h3Seg M Lξ
  let m := h3Taylor Lξ
  have hsim : retainedSimErr p r m δ ≤ ξ_stage / (6 * (T:ℝ)) := by
    rw [← div_div]
    exact h3SimBudget (M := M) (X := X) hM (by omega) hξ hξ1.le hT hT' rfl hL (by linarith) hδ hd
  obtain ⟨Λ,hcert,hwords,herr⟩ := retainedCounts_cert (B := B_blk) (T := T)
    P_comp N_cnt (fun i => avgRegisterOp h_avg (R i)) b_star p_bits fsk p r m a₁ G
    (h3Prec_pos hL) (h3Seg_pos hM hLξ) δ ξ_stage hδ hξ.le hsim henc
  let W := h3Word M w_ram Lξ
  let Gsim := retainedSimGates fsk p r m a₁ G
  let reset := h3ResetWork m a₁ M P_comp B_blk h_avg K n T
  let dispatch := h3CompactDispatch T p_bits W
  let post := h3Post M P_comp W
  let Q := h7Total m a₁ (B_blk*h_avg*(K*n) + ((M+P_comp)+(M+P_comp)))
  have hwidth : ((h7AncCount m a₁ + 2*(M+P_comp) : ℕ) : ℝ) ≤ 2^180 * ((S : ℝ) + M + J) :=
    h3Width_le hJ hLξ hle hbds.hP_le ha₁
  have hQ : Q ≤ h3Batch M ε * n + h3Extra M S ε := by
    have hdata : B_blk*h_avg*(K*n) ≤ h3Batch M ε * n := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right n (h3Batch_ge M ε j)
    have haux : h7AncCount m a₁ + 2*(M+P_comp) ≤ h3Extra M S ε :=
      Nat.le_floor (hwidth.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
    unfold Q
    rw [h7Total_eq]
    omega
  have htotal : ((T*p_bits + T*Gsim + (dispatch + reset) + post : ℕ) : ℝ) ≤ sweepStageWork fsk n M K S ε := by
    have hclog : (Nat.clog 2 M : ℝ) ≤ 2 * J := by
      have hm : (0:ℝ) < M := Nat.cast_pos.mpr hM
      have hmax : max 2 (M : ℝ) ≤ (M : ℝ)/ε :=
        max_le hMeps2 (le_div_self hm.le hε0 hε1)
      exact (nat_clog2_le_two_paperLog M).trans
        (mul_le_mul_of_nonneg_left (paperLog_mono (by positivity) hmax) (by norm_num))
    have hw : (w_ram:ℝ) ≤ 2200 * Lξ * Lξ :=
      hbds.hw_le.trans (by gcongr; exact hbds.hLX_le_Lξ)
    have hpost : ((T*p_bits + dispatch + post : ℕ) : ℝ) ≤ 2^120 * ((M:ℝ)+J) * J^5 :=
      h3CompactPost_le hM hJ hle hclog hbds.hP_le hbds.hN_lt_pow hw (by linarith) hT' hbds.hp_le
    have hrst : 2^120 * ((M:ℝ)+J) * J^5 + (reset:ℝ) ≤ sweepStageWork fsk n M K S ε / 2 :=
      sweepCompactOverhead_le fsk hn hM hK hS hJ hJL (T:=T) (by linarith) hh hB hwidth
    have hg : (T:ℝ) * Gsim ≤ sweepStageWork fsk n M K S ε / 4 :=
      sweepGates_le fsk hM hK hS hMS hε0 hLξ hle hT' ha₁ hG
    rw [show T*p_bits + T*Gsim + (dispatch + reset) + post =
        (T*p_bits + dispatch + post) + reset + T*Gsim by omega,
      Nat.cast_add, Nat.cast_add, Nat.cast_mul T Gsim]
    linarith only [hpost, hrst, hg, sweepStageWork_nonneg fsk n M K S ε]
  have hW : M + P_comp + M + M + N_cnt + 2 < 2^W := h3Word_ok hbds.hP_le hbds.hN_lt_pow
  have hbeta : 12*T + 2*T*(p_bits+1)+17 ≤ W := by
    have ht : 12*T + 2*T*(p_bits+1)+1 ≤ w_ram := hbds.hbeta_le_w
    unfold W h3Word
    omega
  have hpW : p_bits ≤ W := by
    have h : 1 * (p_bits + 1) ≤ 2*T*(p_bits+1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hram := h3RamSpec σ hbds.hb_eq hbds.hw17 hbds.hN_lt_pow hW hbeta hpW (show 2*w_ram+17 ≤ W by unfold W h3Word; omega) hbds.hbeta_le_w
  refine ⟨_, h3StageSpec_of_core j s.toCoherentRealizedLevelSampler hist k σ Λ (T*Gsim)
      (dispatch+reset) post Q hM hξ1 (fun ω c i _ => herr ω c i) (htotal.trans (sweepStageWork_le fsk n K S ε hM)) hQ,
    .run T p_bits N_cnt w_ram B_blk h_avg K P_comp W m a₁ Gsim b_star
      Λ (h3Batch_ge M ε j) hram ⟨hcert,hwords⟩, ?_⟩
  exact costedLiftBlock_work_real_le K (h3Batch_ge M ε j) _ fun t =>
    (Nat.cast_le.mpr (structuralRetainedStageCore_work_le T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ
      (T*Gsim) (dispatch+reset) post Q t)).trans htotal


end
end WUP.GeneralTomography

