import WUP.GeneralTomography.StructuralFiniteRetainedSizes
import WUP.GeneralTomography.StructuralRetainedCompile
import WUP.GeneralTomography.StructuralRetainedCounterBounds
import WUP.GeneralTomography.StructuralRetainedFiniteExact
import WUP.GeneralTomography.StructuralFiniteFreshBatchCost
import WUP.GeneralTomography.StructuralRetainedScaledCounter
import WUP.GeneralTomography.StructuralRetainedFiniteEncode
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

/-- Cost and accuracy interface between the pulse encoder and the clean simulator. -/
def FiniteH3PulseEncoding {n M K B h T : ℕ} (S : ℕ) (ε Lξ : ℝ)
    (P N q : ℕ) (Rbar : Fin M → HermitianMat (Fin h → Fin K → QubitVec n) ℂ) (b_star : ℝ)
    (p_bits : ℕ) : Prop :=
  ∃ (a G : ℕ) (δ : ℝ),
    (a:ℝ) ≤ 2^170 * (S + M + paperLog (M/ε)) ∧
    (G:ℝ) ≤ 2^300 * h3GBase unconditionalFiniteSynthSpec n M K S (h3GateLog n M S ε) ∧
    0 ≤ δ ∧ δ ≤ (2:ℝ)^(-(h3Prec (h3GateLog n M S ε):ℝ)/2) ∧
    ∀ (c : Fin (2 ^ (T * p_bits))) (j : Fin T) (i : Fin (j.val + 1)),
      retainedPulse B P N Rbar b_star p_bits c j i = 1 ∨
      ∃ num den, KeepDuration.PulseOperands N q B h p_bits c j i.val num den ∧
      Nat.clog 2 (den * h3Seg M Lξ) ≤ h3WordBound (h3Size M n S ε) + h3Seg M Lξ ∧
      FiniteRetainedSimInput (retainedDataEquiv (retainedBatchEquiv B h K n) M P)
        (retainedPulse B P N Rbar b_star p_bits c j i) (h3Taylor Lξ) a (h3Seg M Lξ) G δ num den
          (h3Prec (h3GateLog n M S ε)) (h3WordBound (h3Size M n S ε))

def FiniteH3EncodingFor {n M a S : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O 1 j.val (peelingLevels ε - 1 - j.val)) : Prop :=
  let J := paperLog ((M : ℝ) / ε)
  ∀ (acc : Fin M → Fin (2 ^ s.base.q_D) → ℕ), (∀ i y, acc i y ≤ 1) →
    ∀ (B h T P N p_bits : ℕ) (Lξ : ℝ),
      1 ≤ B → 1 ≤ h → 1 ≤ T → 0 < P → 1 ≤ N → 1 ≤ Lξ → Lξ ≤ 50*J →
      (B : ℝ) ≤ 2^25 * J → (h : ℝ) ≤ 2^20 * J →
      (P : ℝ) ≤ 2^49 * ((M : ℝ) + Lξ) → (N : ℝ) ≤ 2^49 * Lξ →
      h3OperandBits T p_bits N s.base.q_M B h ≤ h3WordBound (h3Size M n S ε) →
      FiniteH3PulseEncoding (B := B) (T := T) S ε Lξ P N s.base.q_M
        (fun i => avgRegisterOp h ((1/2:ℝ) • compiledEffect (b := 0) s.base.V_real s.base.hV_u acc i))
        32768 p_bits

/-- H.3 encoder for every finite sign and threshold table. The two indexed
calls use the same coherent sampler family, including both the workspace
and the output register in its ancillary width. -/
theorem finiteH3PulseEncoding {n M a S : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O 1 j.val (peelingLevels ε - 1 - j.val)) (hs : IsFiniteSampler j s) :
    FiniteH3EncodingFor j s := by
  let J := paperLog ((M : ℝ) / ε)
  intro acc hacc B h T P N p_bits Lξ hB hh hT hP hN hLξ hle hB' hh' hP' hN' hop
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
  obtain ⟨aA,aD,GA,GD,_,_,haA,haD,hGA,hGD,hA,hD⟩ :=
    s.finiteH3BatchEffects hs p (h3WordBound (h3Size M n S ε)) acc hacc hM hS hε B h hB hh hB' hh'
  have hPmax : (P:ℝ) ≤ 2^49*(M + 50*J) := hP'.trans (by gcongr)
  have hNmax : (N:ℝ) ≤ 2^49*(50*J) := hN'.trans (by gcongr)
  have cost := h3Encoding_bounds unconditionalFiniteSynthSpec hM hK hS hε hε1 hq' hPmax hNmax haA haD hGA hGD
  let flag := retainedFlag M P N q hM hP
  obtain ⟨hb,hb'⟩ := h3OperandBits_bounds hop hN
  have hZ := retainedScaledCounterZ p hp hN _ (retainedQ_sq N) hb (lt_trans (by decide) hb') s.hqM_le flag
  have hY := retainedScaledCounterY p hp hN _ (retainedQ_sq N) hb (lt_trans (by decide) hb') s.hqM_le flag
  refine ⟨_, _, _, cost.1, cost.2.1, cost.2.2.1, cost.2.2.2, ?_⟩
  intro c k i
  rcases h3FiniteRetainedSimInput_exact R hM hT hq hN hN' hLξ rfl hB hh hop
    (fun ret X Y hx hy hcap => finiteRetainedEncode hp (retainedBatchEquiv B h K n) R
      s.hqM_le hN ret hB hh hx hy hcap hA hD hZ hY) c k i with he|⟨x,y,hxy,_,_,_,hy,hsi⟩
  · exact Or.inl he
  · exact Or.inr ⟨x,y,hxy,h3DenBits hy,hsi⟩

end
end WUP.GeneralTomography

