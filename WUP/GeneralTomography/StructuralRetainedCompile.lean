import WUP.GeneralTomography.StructuralRetainedImplementation
import WUP.GeneralTomography.StructuralRetainedStageSpec
import WUP.GeneralTomography.StructuralRetainedCounts
import WUP.GeneralTomography.StructuralRetainedResources
import WUP.GeneralTomography.StructuralFreshSampler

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

/-- Cost and accuracy interface between the pulse encoder and the clean simulator. -/
def H3PulseEncoding {n M K B h T : ℕ} (fsk : FiniteSynthSpec) (S : ℕ) (ε Lξ : ℝ)
    (P N : ℕ) (Rbar : Fin M → HermitianMat (Fin h → Fin K → QubitVec n) ℂ) (b_star : ℝ)
    (p_bits : ℕ) : Prop :=
  ∃ (a G : ℕ) (δ : ℝ),
    (a:ℝ) ≤ 2^170 * (S + M + paperLog (M/ε)) ∧
    (G:ℝ) ≤ 2^300 * h3GBase fsk n M K S (h3GateLog n M S ε) ∧
    0 ≤ δ ∧ δ ≤ (2:ℝ)^(-(h3Prec (h3GateLog n M S ε):ℝ)/2) ∧
    ∀ (c : Fin (2 ^ (T * p_bits))) (j : Fin T) (i : Fin (j.val + 1)),
      retainedPulse B P N Rbar b_star p_bits c j i = 1 ∨
      RetainedSimInput (retainedDataEquiv (retainedBatchEquiv B h K n) M P)
        (retainedPulse B P N Rbar b_star p_bits c j i) (h3Taylor Lξ) a (h3Seg M Lξ) G δ

lemma h3Budget_lt_one {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) (j : Fin (peelingLevels ε)) :
    stageTVBudget M 1 ε j / 2 < 1 := by
  have hq : 2^1 ≤ max 2 M := by omega
  have hJ : (1 : ℝ) ≤ peelingLevels ε := by exact_mod_cast (show 1 ≤ peelingLevels ε from Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hst : (1 : ℝ) ≤ peelingStages M 1 (peelingLevels ε - 1 - j.val) := by
    exact_mod_cast (peelingStages_bounds le_rfl (kq_le_peelingAExp hq (peelingLevels ε - 1 - j.val))).1
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ 20 by norm_num) (one_le_pow₀ (n:=2) hm)) hJ) hst
  unfold stageTVBudget
  linarith [one_div_le_one_div_of_le zero_lt_one h]

def H3EncodingFor {n M a S : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) fsk C O 1 j.val (peelingLevels ε - 1 - j.val)) : Prop :=
  let J := paperLog ((M : ℝ) / ε)
  ∀ (acc : Fin M → Fin (2 ^ s.base.q_D) → ℕ), (∀ i y, acc i y ≤ 1) →
    ∀ (B h T P N p_bits : ℕ) (Lξ : ℝ),
      1 ≤ B → 1 ≤ h → 1 ≤ T → 0 < P → 1 ≤ N → 1 ≤ Lξ → Lξ ≤ 50*J →
      (B : ℝ) ≤ 2^25 * J → (h : ℝ) ≤ 2^20 * J →
      (P : ℝ) ≤ 2^49 * ((M : ℝ) + Lξ) → (N : ℝ) ≤ 2^49 * Lξ →
      H3PulseEncoding (B := B) (T := T) fsk S ε Lξ P N
        (fun i => avgRegisterOp h ((1/2:ℝ) • compiledEffect (b := 0) s.base.V_real s.base.hV_u acc i))
        32768 p_bits

theorem h3Stage_of_encoding {n M a S : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) fsk C O 1 j.val (peelingLevels ε - 1 - j.val))
    (enc : H3EncodingFor j s)
    (hist : Fin j.val → PeelingSigns M) (k : ℕ) (σ : PeelingSigns M) :
    ∃ Y : CostedBatchProtocol (QubitVec n) (PeelingSigns M) (h3Batch M ε),
      H3StageSpec j s.toCoherentRealizedLevelSampler hist k σ Y ∧ H3PhysicalStage σ Y := by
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
  have henc : H3PulseEncoding (B := B_blk) (T := T) fsk S ε Lξ P_comp N_cnt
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
  have htotal : ((T*p_bits + T*Gsim + (dispatch + reset) + post : ℕ) : ℝ) ≤ h3StageWork fsk n M K S ε := by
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
    have hrst : 2^120 * ((M:ℝ)+J) * J^5 + (reset:ℝ) ≤ h3StageWork fsk n M K S ε / 2 :=
      h3CompactOverhead_le fsk hn hM hK hS hJ hJL (T:=T) (by linarith) hh hB hwidth
    have hg : (T:ℝ) * Gsim ≤ h3StageWork fsk n M K S ε / 4 :=
      h3Gates_le fsk hM hK hS hε0 hLξ hle hT' ha₁ hG
    rw [show T*p_bits + T*Gsim + (dispatch + reset) + post =
        (T*p_bits + dispatch + post) + reset + T*Gsim by omega,
      Nat.cast_add, Nat.cast_add, Nat.cast_mul T Gsim]
    linarith only [hpost, hrst, hg, h3StageWork_nonneg fsk n M K S ε]
  have hW : M + P_comp + M + M + N_cnt + 2 < 2^W := h3Word_ok hbds.hP_le hbds.hN_lt_pow
  have hbeta : 12*T + 2*T*(p_bits+1)+17 ≤ W := by
    have ht : 12*T + 2*T*(p_bits+1)+1 ≤ w_ram := hbds.hbeta_le_w
    unfold W h3Word
    omega
  have hpW : p_bits ≤ W := by
    have h : 1 * (p_bits + 1) ≤ 2*T*(p_bits+1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hram := h3RamSpec σ hbds.hb_eq hbds.hw17 hbds.hN_lt_pow hW hbeta hpW (show 2*w_ram+17 ≤ W by unfold W h3Word; omega) hbds.hbeta_le_w
  exact ⟨_, h3StageSpec_of_core j s.toCoherentRealizedLevelSampler hist k σ Λ (T*Gsim)
      (dispatch+reset) post Q hM hξ1 (fun ω c i _ => herr ω c i) htotal hQ,
    .run T p_bits N_cnt w_ram B_blk h_avg K P_comp W m a₁ Gsim b_star
      Λ (h3Batch_ge M ε j) hram ⟨hcert,hwords⟩⟩

theorem h3Run_of_encoding {n M a S : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (fsk : FiniteSynthSpec) (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (enc : ∀ (j : Fin (peelingLevels ε))
      (s : FreshLevelSampler (ε := ε) fsk C O 1 j.val (peelingLevels ε - 1 - j.val)),
      H3EncodingFor j s) :
    RetainedOneBounds fsk S O ε (fun _ P => StructuralRetainedRun (ε := ε) P) := by
  let s := fun j => Classical.choice (compiled_peeling_level_sampler_fresh hM haS hS hε0 hε1 hMeps2
    le_rfl (by omega) fsk C O hO hO_zb j)
  choose stages hstage hphysical using fun (j : Fin (peelingLevels ε)) (hist : Fin j.val → PeelingSigns M)
      (k : Fin (peelingStages M 1 (peelingLevels ε - 1 - j.val))) (σ : PeelingSigns M) =>
    h3Stage_of_encoding hn hM hS hε0 hε1 hMeps2 j (s j) (enc j (s j)) hist k.val σ
  exact h3Protocol_spec hM hS hε0 hε1 hMeps2 hO (fun j => (s j).toCoherentRealizedLevelSampler)
    stages hstage _ ⟨stages,rfl,hphysical⟩

end
end WUP.GeneralTomography

