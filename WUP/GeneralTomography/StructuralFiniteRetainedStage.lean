import WUP.GeneralTomography.StructuralFiniteRetainedSchedule
import WUP.GeneralTomography.StructuralRetainedDurationRAM
import WUP.GeneralTomography.StructuralFiniteRetainedEncoding
import WUP.GeneralTomography.StructuralFiniteRetainedWork
import WUP.GeneralTomography.StructuralFiniteRetainedCountsFor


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


/-- Each seed selects an actual physical bank measurement. For every pulse
its word is generated for the requested Hamiltonian, with a common upper
bound on synthesis, Taylor-table generation and gate emission. -/
def FiniteH3Bank {n K M B h T N : ℕ} (P p_bits m a p r G q w V : ℕ) (δ : ℝ)
    (Rbar : Fin M → HermitianMat (Fin h → Fin K → QubitVec n) ℂ)
    (b_star : ℝ)
    (Λ : Fin (2 ^ (T * p_bits)) → Fin T →
      POVM (Fin M → Fin (N + 1)) (Fin (B * h) → Fin K → QubitVec n)) : Prop :=
  ∀ c (j : Fin T), ∃ (words : Fin (j.val + 1) →
          List (CliffordTGate (h7Total m a (B*h*(K*n) + ((M+P)+(M+P))))))
          (phase : Fin (j.val + 1) → ℝ),
        (∀ i, (words i).length ≤ retainedSimGates unconditionalFiniteSynthSpec p r m a G) ∧
        (∀ i : Fin (j.val+1), FiniteRetainedGeneratedWith (m:=m) (a:=a)
          (KeepDuration.PulseOperands N q B h p_bits c j i.val) (retainedDataEquiv (retainedBatchEquiv B h K n) M P)
          (retainedPulse B P N Rbar b_star p_bits c j i)
          p r G w (w+r) δ (words i) ∧
          FinitePulseReady (m:=m) (a:=a) (d:=h3CountWidth B h n K M P)
            p r G w (w+r) δ V (words i)) ∧
        Λ c j = pullbackPOVM_equiv (retainedDomEquiv B h (Fin K → QubitVec n))
          (ancillaUnitaryPullbackPOVM 1 (one_mem _) (zeroBankKet M P)
            (cleanTwoBankSeqPOVM (zeroBankKet M P) (j.val + 1)
              (retainedSimEval (retainedDataEquiv (retainedBatchEquiv B h K n) M P) words phase)
              (retainedSimEval_unitary _ _ _) (compBankReadoutPOVM M P N)))

def h3GenerationStageCap (V : ℕ) : ℕ :=
  V * (KeepDuration.durationCostCap V + finitePulseWorkCap V)

/-- The pulse target is fixed by the acceptance table and the sampler.
The duration operands are bounded on the same history and branch. -/
inductive FiniteH3Stage {n M R K : ℕ} (σ : PeelingSigns M)
    (J size level q w V : ℕ) (A : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) :
    CostedBatchProtocol (QubitVec n) (PeelingSigns M) R → Prop where
  | run (T p_bits N w_ram B h P W m a p r G : ℕ) (b_star δ : ℝ)
      (Λ : Fin (2 ^ (T * p_bits)) → Fin T →
        POVM (Fin M → Fin (N + 1)) (Fin (B * h) → Fin K → QubitVec n))
      (hB : B*h*K ≤ R)
      (sched : H3PublicSchedule M J size level T h B N P p_bits m r p)
      (bound : b_star = 32768)
      (bits : w_ram = sharpRamWordBits T p_bits N)
      (width : W = 54 + Nat.clog 2 M + m / 1024 + 2*w_ram)
      (ram : H3RamSpec M P N T p_bits w_ram W σ b_star)
      (hT : T ≤ V) (hw : w ≤ V)
      (hN : 0 < N) (hb : 0 < B) (hh : 0 < h)
      (hop : h3OperandBits T p_bits N q B h ≤ w)
      (arith : KeepDuration.DurationRAMReady T p_bits N q B h w)
      (charged : ∀ j : Fin T,
        (j.val+1) * (1200*(T+1)*WUP.PauliTomography.NatExpr.unitCost T w + finitePulseWorkCap V) ≤
          h3GenerationStageCap V)
      (banks : FiniteH3Bank (B:=B) (h:=h) P p_bits m a p r G q w V δ
        (fun i => avgRegisterOp h (A i)) b_star Λ) :
      FiniteH3Stage σ J size level q w V A (costedLiftBlock K hB
        (structuralRetainedStageCore T p_bits N w_ram B h b_star σ Λ
          (T*retainedSimGates unconditionalFiniteSynthSpec p r m a G)
          (h3CompactDispatch T p_bits W + h3ResetWork m a M P B h K n T)
          (h3Post M P W) (h7Total m a (B*h*(K*n) + ((M+P)+(M+P))))))

def FiniteH3At {n M a S R : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O 1 j.val (peelingLevels ε - 1 - j.val))
    (hist : Fin j.val → PeelingSigns M) (k : ℕ) (σ : PeelingSigns M)
    (Y : CostedBatchProtocol (QubitVec n) (PeelingSigns M) R) : Prop :=
  let l := peelingLevels ε - 1 - j.val
  let acc := stageAccTable s.base.z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k σ
  FiniteH3Stage σ (peelingLevels ε) (h3Size M n S ε) j.val s.base.q_M (h3WordBound (h3Size M n S ε))
    (h3PulseBound unconditionalFiniteSynthSpec (h3Size M n S ε))
    (fun i => (1/2 : ℝ) • compiledEffect (b:=0) s.base.V_real s.base.hV_u acc i) Y

theorem finiteH3Stage {n M a S : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O 1 j.val (peelingLevels ε - 1 - j.val))
    (hs : IsFiniteSampler j s)
    (hist : Fin j.val → PeelingSigns M) (k : ℕ) (σ : PeelingSigns M) :
    ∃ Y : CostedBatchProtocol (QubitVec n) (PeelingSigns M) (h3Batch M ε),
      H3StageSpec j s.toCoherentRealizedLevelSampler hist k σ Y ∧ H3PhysicalStage σ Y ∧
        FiniteH3At j s hist k σ Y := by
  let fsk := unconditionalFiniteSynthSpec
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
  have pub := h3PublicBound (n:=n) hM hS hε0 hε1
  let w := h3WordBound (h3Size M n S ε)
  have hop : h3OperandBits T p_bits N_cnt s.base.q_M B_blk h_avg ≤ w :=
    h3OperandBits_le pub hle hLξ (hbds.hw_le.trans (by gcongr; exact hbds.hLX_le_Lξ)) s.base.hqM_eq
      (hbds.hclog_B.trans (by gcongr; exact hbds.hLX_le_Lξ))
      (hbds.hclog_h.trans (by gcongr; exact hbds.hLX_le_Lξ)) hbds.hp_le
  have henc : FiniteH3PulseEncoding (B := B_blk) (T := T) S ε Lξ P_comp N_cnt s.base.q_M
      (fun i => avgRegisterOp h_avg (R i)) b_star p_bits := by
    have hbe : b_star = 32768 := hbds.hb_eq
    rw [hbe]
    exact finiteH3PulseEncoding hM hS hε0 hε1 j s hs acc (stageAccTable_le_one _ _ _ _ _) B_blk h_avg T P_comp N_cnt p_bits Lξ
      hbds.hB1 hbds.hh1 hT hbds.hP_pos hbds.hN1 hLξ hle hB hh hbds.hP_le
      (hbds.hN_le.trans (by gcongr; exact hbds.hLX_le_Lξ)) hop
  obtain ⟨a₁,G,δ,ha₁,hG,hδ,hd,henc⟩ := henc
  let p := h3Prec L
  let r := h3Seg M Lξ
  let m := h3Taylor Lξ
  have hsim : retainedSimErr p r m δ ≤ ξ_stage / (6 * (T:ℝ)) := by
    rw [← div_div]
    exact h3SimBudget (M := M) (X := X) hM (by omega) hξ hξ1.le hT hT' rfl hL (by linarith) hδ hd
  obtain ⟨Λ,hcert,hwords,herr⟩ := finiteRetainedCounts_cert_for (B := B_blk) (T := T)
    P_comp N_cnt (fun i => avgRegisterOp h_avg (R i)) b_star p_bits p r m a₁ G w (w+r)
    (h3Prec_pos hL) (h3Seg_pos hM hLξ) δ ξ_stage hδ hξ.le hsim
      (KeepDuration.PulseOperands N_cnt s.base.q_M B_blk h_avg p_bits) henc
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
  have hK' : (K:ℝ) ≤ ((M:ℝ)/ε)^29 :=
    (peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt le_rfl
      (kq_le_peelingAExp (by omega : 2^1 ≤ max 2 M) l)).1
  have bd := h3PulseBounds pub hle hT' hB hh hK hK' hwidth hG hε0
  have hm : 1 ≤ m := Nat.mul_pos (by decide : 0 < 1024) (Nat.ceil_pos.mpr (by linarith : 0 < Lξ))
  refine ⟨_, h3StageSpec_of_core j s.toCoherentRealizedLevelSampler hist k σ Λ (T*Gsim)
      (dispatch+reset) post Q hM hξ1 (fun ω c i _ => herr ω c i) htotal hQ,
    .run T p_bits N_cnt w_ram B_blk h_avg K P_comp W m a₁ Gsim b_star
      Λ (h3Batch_ge M ε j) hram ⟨hcert,?_⟩, ?_⟩
  · intro c i
    obtain ⟨v,φ,hv,_,heq⟩ := hwords c i
    exact ⟨v,φ,hv,heq⟩
  · refine FiniteH3Stage.run T p_bits N_cnt w_ram B_blk h_avg P_comp W m a₁ p r G b_star δ
      Λ (h3Batch_ge M ε j) (h3PublicSchedule_spec (n:=n) (S:=S) hM j) hbds.hb_eq rfl
      (by unfold W h3Word m h3Taylor; omega) hram bd.ht bd.hw hbds.hN1 hbds.hB1 hbds.hh1 hop
      (KeepDuration.durationRAMReady hop hbds.hN1 hbds.hB1 hbds.hh1)
      (fun i => Nat.mul_le_mul (Nat.le_trans i.isLt bd.ht)
        (Nat.add_le_add_right (KeepDuration.durationCost_le bd.ht bd.hw) _)) ?_
    intro c i
    obtain ⟨v,φ,hv,hg,heq⟩ := hwords c i
    exact ⟨v,φ,hv,fun t => ⟨hg t, (hg t).generatedFor.generated.ready (h3Prec_pos hL) hm
      (h3Seg_pos hM hLξ) bd.hp bd.hr bd.hm bd.ha bd.hg bd.hw bd.hL bd.hd⟩,heq⟩


end
end WUP.GeneralTomography

