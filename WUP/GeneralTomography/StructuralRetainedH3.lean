import WUP.GeneralTomography.StructuralRetainedCompile
import WUP.GeneralTomography.StructuralRetainedCounterBounds
import WUP.GeneralTomography.StructuralRetainedSimInput
import WUP.GeneralTomography.StructuralFreshBatchCost
import WUP.GeneralTomography.StructuralRetainedCounter
import WUP.GeneralTomography.StructuralRetainedEncode
import WUP.GeneralTomography.StructuralRetainedBankProof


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

/-- H.3 encoder for every finite sign and threshold table. The two indexed
calls use the same coherent sampler family, including both the workspace
and the output register in its ancillary width. -/
theorem h3PulseEncoding_all {n M a S : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) fsk C O 1 j.val (peelingLevels ε - 1 - j.val)) :
    H3EncodingFor j s := by
  let J := paperLog ((M : ℝ) / ε)
  intro acc hacc B h T P N p_bits Lξ hB hh hT hP hN hLξ hle hB' hh' hP' hN'
  let K := peelingK M 1 j.val (peelingLevels ε - 1 - j.val)
  let q := s.base.q_M
  let R := fun i => avgRegisterOp h ((1/2:ℝ) • compiledEffect (b := 0) s.base.V_real s.base.hV_u acc i)
  let L := h3GateLog n M S ε
  let p := h3Prec L
  have hK : 1 ≤ K := Nat.two_pow_pos _
  have hp : 1 ≤ p := h3Prec_pos (paperLog_ge_one _)
  have hq : 2^q ≤ 2*M := by unfold q; rw [s.base.hqM_eq]; exact pow_clog_two_le_two_mul hM
  have hq' : (q : ℝ) ≤ 4*J := by
    unfold q
    rw [s.base.hqM_eq]
    have hm : (0:ℝ) < M := Nat.cast_pos.mpr hM
    have hm' : paperLog (M:ℝ) ≤ J := WUP.Foundations.paperLog_mono hm (le_div_self hm.le hε hε1)
    have hJ : 1 ≤ J := paperLog_ge_one _
    linarith [clog_two_le_two_mul_paperLog M]
  obtain ⟨aA,aD,GA,GD,cA,cD,hcA,hcD,haA,haD,hGA,hGD,hA,hD⟩ :=
    s.h3BatchEffects acc hacc hM hS hε B h hB hh hB' hh'
  have hPmax : (P:ℝ) ≤ 2^49*(M + 50*J) := hP'.trans (by gcongr)
  have hNmax : (N:ℝ) ≤ 2^49*(50*J) := hN'.trans (by gcongr)
  have cost := h3Encoding_bounds fsk hM hK hS hε hε1 hq' hPmax hNmax haA haD hGA hGD
  let flag := retainedFlag M P N q hM hP
  have hZ := retainedCounterZ fsk p hp hN s.hqM_le flag
  have hY := retainedCounterY fsk p hp hN s.hqM_le flag
  refine ⟨_, _, _, cost.1, cost.2.1, cost.2.2.1, cost.2.2.2, ?_⟩
  exact h3RetainedSimInput R hM hT hq hN' hLξ rfl hcA hcD
    (fun ret β hβ => retainedEncode fsk p hp (retainedBatchEquiv B h K n) R
      s.hqM_le hN ret hβ (by linarith) (by linarith) hA hD hZ hY) p_bits

/-- A single retained search, with Clifford+T, width, copy and success
guarantees on the very same adaptive protocol. -/
theorem thm_structural_retained_H3_single_run {n M a S : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (fsk : FiniteSynthSpec) (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    RetainedOneBounds fsk S O ε (fun _ P => StructuralRetainedRun (ε := ε) P) :=
  h3Run_of_encoding hn hM haS hS hε0 hε1 hMeps2 fsk C O hO hO_zb (h3PulseEncoding_all hM hS hε0 hε1)

end
end WUP.GeneralTomography

