import WUP.ADAPTGradients.PaperClaimsClosureCore
import WUP.ADAPTGradients.PaperClaimsClosurePath
import WUP.ADAPTGradients.PaperClaimsClosureSweep
import WUP.Foundations.StructuralCostModel

/-!
# Structural path kernels, trial resource bounds, and v26 regression checks

The imported modules contain the statistical results. Here `pathRamJointLikelihood`
factors the exact joint distribution from `PaperClaimsClosurePath` into conditional
RAM draw probabilities, including the terminal sign. The integer counts are initialized
from mathematical approximations. Computing those counts, updating the Pauli word
and preparing the quantum inputs are outside this RAM cost proof.

The trial protocol routes each draw to the corresponding shift measurement. The unflagged statistical reduction
`thm_trial_copy_unflagged_2n_pauli` is a separate costed protocol.
-/

open BigOperators Complex Matrix WUP.Foundations WUP.PauliTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

namespace WUP.ADAPTGradients

noncomputable section

/-! ## Section 1: Structural `SRamProg` Realizations for `PATH` (`dyadicUnifStepDist` & `dyadicRound4Dist`) -/

section StructuralPathLift

/-- First-order `SRamProg` realizing `dyadicUnifStepDist R_step hR b_step`:
    draws `b_step` fair coins into `rDraw`, loads `R_step` into `rMod`, and computes
    `rRem := rDraw % rMod` via primitive `divMod` (ZERO HOAS, ZERO real-valued branches!). -/
def sramUnifStepDrawProg {R_reg M_mem W : ℕ} (R_step b_step : ℕ)
    (rDraw rTmp rMod rQuot rRem : Fin R_reg) : SRamProg R_reg M_mem W :=
  SRamProg.seqList [
    sramUnifDyadicDraw b_step rDraw rTmp,
    .instr (.loadConst rMod (sramWrap W R_step)),
    .instr (.divMod rQuot rRem rDraw rMod)
  ]

lemma sramUnifStepDrawProg_maxCoins {R_reg M_mem W : ℕ} (R_step b_step : ℕ)
    (rDraw rTmp rMod rQuot rRem : Fin R_reg) :
    sramMaxCoins (sramUnifStepDrawProg (M_mem := M_mem) (W := W) R_step b_step
      rDraw rTmp rMod rQuot rRem) = b_step := by
  simp [sramUnifStepDrawProg, SRamProg.seqList, sramMaxCoins, sramInstrCoins,
    sramUnifDyadicDraw_maxCoins]

lemma sramUnifStepDrawProg_worstBitOps_ge {R_reg M_mem W : ℕ} (R_step b_step : ℕ)
    (rDraw rTmp rMod rQuot rRem : Fin R_reg) :
    b_step + 16 * (sramWordWidth W) ^ 2 ≤
      sramWorstBitOps (sramUnifStepDrawProg (M_mem := M_mem) (W := W) R_step b_step
        rDraw rTmp rMod rQuot rRem) := by
  simp only [sramUnifStepDrawProg, SRamProg.seqList, sramWorstBitOps, sramUnifDyadicDraw,
    sramInstrCost, sramAluCost, sramMulCost]
  nlinarith

lemma sramUnifStepDrawProg_worstBitOps_le {R_reg M_mem W : ℕ} (R_step b_step : ℕ)
    (rDraw rTmp rMod rQuot rRem : Fin R_reg) :
    sramWorstBitOps (sramUnifStepDrawProg (M_mem := M_mem) (W := W) R_step b_step
      rDraw rTmp rMod rQuot rRem) ≤
      (8 * b_step + 8) * sramWordWidth W + 16 * (sramWordWidth W) ^ 2 + b_step := by
  simp only [sramUnifStepDrawProg, SRamProg.seqList, sramWorstBitOps, sramInstrCost,
    sramAluCost, sramMulCost]
  have h1 := sramUnifDyadicDraw_worstBitOps (R := R_reg) (M_mem := M_mem) (W := W) b_step rDraw rTmp
  nlinarith

/-- **Exact Structural Coin-Stream Law (`sramUnifStepDrawProg_dist`):**
    Executing the primitive Word-RAM program `sramUnifStepDrawProg` on `b_step` fair coins produces
    the **EXACT** probability distribution `dyadicUnifStepDist R_step hR b_step` (bit-for-bit!). -/
theorem sramUnifStepDrawProg_dist {R_reg M_mem W : ℕ}
    {R_step b_step : ℕ} (hR : 0 < R_step) (hR_ltW : R_step < 2 ^ W) (hb : b_step ≤ W)
    {rDraw rTmp rMod rQuot rRem : Fin R_reg}
    (hDT : rDraw ≠ rTmp) (hDM : rDraw ≠ rMod)
    (st : SRamState R_reg M_mem W) :
    sramOutDistWith b_step
      (sramUnifStepDrawProg R_step b_step rDraw rTmp rMod rQuot rRem)
      st
      (fun s => (⟨(s.regs rRem).val % R_step, Nat.mod_lt _ hR⟩ : Fin R_step)) =
      dyadicUnifStepDist R_step hR b_step := by
  have hpoint : ∀ cs : BitWord b_step,
      (⟨((sramFinalState (sramUnifStepDrawProg R_step b_step rDraw rTmp rMod rQuot rRem)
          (sramCoinStream st.coinIdx b_step cs) st).regs rRem).val % R_step,
        Nat.mod_lt _ hR⟩ : Fin R_step) =
      ⟨(msbWordToFinEquiv b_step cs).val % R_step, Nat.mod_lt _ hR⟩ := by
    intro cs
    apply Fin.ext
    dsimp only
    let coins := sramCoinStream st.coinIdx b_step cs
    let st1 := sramFinalState (sramUnifDyadicDraw b_step rDraw rTmp) coins st
    have hsp := sramUnifDyadicDraw_spec hb hDT coins st
    have hdraw_eq : (st1.regs rDraw).val = (msbWordToFinEquiv b_step cs).val := by
      rw [hsp.1, msbWordToFinEquiv_val]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : st.coinIdx ≤ st.coinIdx + j.val ∧ st.coinIdx + j.val < st.coinIdx + b_step := by omega
      simp only [coins, sramCoinStream, hlt, and_self, ↓reduceDIte]
      have hj : (⟨st.coinIdx + j.val - st.coinIdx, by omega⟩ : Fin b_step) = j :=
        Fin.ext (by dsimp only; omega)
      simp only [hj]
    have hrem_lt : (msbWordToFinEquiv b_step cs).val % R_step < 2 ^ W :=
      lt_trans (Nat.mod_lt _ hR) hR_ltW
    have hRne : R_step ≠ 0 := hR.ne'
    have hfin : ((sramFinalState (sramUnifStepDrawProg R_step b_step rDraw rTmp rMod rQuot rRem)
        coins st).regs rRem).val = (msbWordToFinEquiv b_step cs).val % R_step := by
      change ((execSRam (.instr (.divMod rQuot rRem rDraw rMod)) coins
        (execSRam (.instr (.loadConst rMod (sramWrap W R_step))) coins st1).1).1.regs rRem).val = _
      simp only [execSRam_instr, execSRamInstr, SRamState.setReg, Function.update_self,
        Function.update_of_ne hDM, sramWrap_val_of_lt hR_ltW, eq_false hRne, ↓reduceIte,
        hdraw_eq, sramWrap_val_of_lt hrem_lt]
    rw [hfin, Nat.mod_mod]
  ext s
  rw [sramOutDistWith, dyadicUnifStepDist, probMap_apply, probMap_apply]
  simp_rw [hpoint]
  refine Finset.sum_bij (fun cs _ => msbWordToFinEquiv b_step cs) ?_ ?_ ?_ ?_
  · intro cs hcs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs ⊢
    exact hcs
  · intro a _ b _ hab
    exact (msbWordToFinEquiv b_step).injective hab
  · intro u hu
    refine ⟨(msbWordToFinEquiv b_step).symm u, ?_, (msbWordToFinEquiv b_step).apply_symm_apply u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    simpa [(msbWordToFinEquiv b_step).apply_symm_apply] using hu
  · intro cs _
    rw [finUniformDist_apply (Nat.two_pow_pos b_step)]
    change (1 : ℝ) / (2 : ℝ) ^ b_step = (((2 ^ b_step : ℕ) : ℝ))⁻¹
    rw [one_div]; push_cast; rfl

/-- Exact 4 integer dyadic weights `![k0, k1, k2, 2^{b_coin} - (k0 + k1 + k2)]` defining
    `dyadicRound4Dist w hw hS b_coin` (ZERO equality-to-zero test!). -/
def dyadicRound4NatWeights (w : Fin 4 → ℝ) (_hw : ∀ d, 0 ≤ w d) (_hS : 0 < ∑ d : Fin 4, w d)
    (b_coin : ℕ) : Fin 4 → ℕ :=
  let N : ℕ := 2 ^ b_coin
  let S : ℝ := ∑ d : Fin 4, w d
  let k0 : ℕ := Nat.floor ((w 0 / S) * (N : ℝ))
  let k1 : ℕ := Nat.floor ((w 1 / S) * (N : ℝ))
  let k2 : ℕ := Nat.floor ((w 2 / S) * (N : ℝ))
  ![k0, k1, k2, N - (k0 + k1 + k2)]

lemma dyadicRound4NatWeights_sum (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d) (hS : 0 < ∑ d : Fin 4, w d)
    (b_coin : ℕ) :
    ∑ d : Fin 4, dyadicRound4NatWeights w hw hS b_coin d = 2 ^ b_coin := by
  set N : ℕ := 2 ^ b_coin
  set S : ℝ := ∑ d : Fin 4, w d
  set k0 : ℕ := Nat.floor ((w 0 / S) * (N : ℝ))
  set k1 : ℕ := Nat.floor ((w 1 / S) * (N : ℝ))
  set k2 : ℕ := Nat.floor ((w 2 / S) * (N : ℝ))
  have hsum_le : k0 + k1 + k2 ≤ N := by
    have hR : (k0 : ℝ) + (k1 : ℝ) + (k2 : ℝ) ≤ (N : ℝ) := by
      have h0 : (k0 : ℝ) ≤ (w 0 / S) * (N : ℝ) :=
        Nat.floor_le (mul_nonneg (div_nonneg (hw 0) hS.le) (Nat.cast_nonneg N))
      have h1 : (k1 : ℝ) ≤ (w 1 / S) * (N : ℝ) :=
        Nat.floor_le (mul_nonneg (div_nonneg (hw 1) hS.le) (Nat.cast_nonneg N))
      have h2 : (k2 : ℝ) ≤ (w 2 / S) * (N : ℝ) :=
        Nat.floor_le (mul_nonneg (div_nonneg (hw 2) hS.le) (Nat.cast_nonneg N))
      have hS_eq : S = w 0 + w 1 + w 2 + w 3 := by dsimp only [S]; rw [Fin.sum_univ_four]
      have hfrac : (w 0 + w 1 + w 2) / S ≤ 1 := by rw [div_le_one hS]; linarith [hS_eq, hw 3]
      calc (k0 : ℝ) + (k1 : ℝ) + (k2 : ℝ)
          ≤ (w 0 / S) * (N : ℝ) + (w 1 / S) * (N : ℝ) + (w 2 / S) * (N : ℝ) := by linarith
        _ = ((w 0 + w 1 + w 2) / S) * (N : ℝ) := by ring
        _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg N)
        _ = (N : ℝ) := one_mul _
    exact_mod_cast hR
  rw [Fin.sum_univ_four]
  simp only [dyadicRound4NatWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  dsimp only [N, S, k0, k1, k2] at hsum_le
  omega

lemma dyadicRound4Dist_eq_natWeights (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d)
    (hS : 0 < ∑ d : Fin 4, w d) (b_coin : ℕ) (d : Fin 4) :
    (dyadicRound4Dist w hw hS b_coin d : ℝ) =
      (dyadicRound4NatWeights w hw hS b_coin d : ℝ) / ((2 ^ b_coin : ℕ) : ℝ) := by
  fin_cases d <;> rfl

/-- First-order `SRamProg` realizing one 4-branch finite-precision path step (`dyadicRound4Dist`)
    using `sramBuildAndSampleCDF 4` (ZERO equality-to-zero test, `b_coin` fair coins!). -/
def sramFinitePathStep4Prog {R_reg M_mem W : ℕ} (wBase cBase b_coin : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R_reg) :
    SRamProg R_reg M_mem W :=
  sramBuildAndSampleCDF 4 wBase cBase b_coin
    rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp

lemma sramFinitePathStep4Prog_maxCoins {R_reg M_mem W : ℕ} (wBase cBase b_coin : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R_reg) :
    sramMaxCoins (sramFinitePathStep4Prog (M_mem := M_mem) (W := W) wBase cBase b_coin
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) = b_coin :=
  sramBuildAndSampleCDF_maxCoins 4 wBase cBase b_coin _ _ _ _ _ _ _ _ _ _ _

lemma sramFinitePathStep4Prog_worstBitOps_ge {R_reg M_mem W : ℕ} (wBase cBase b_coin : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R_reg) :
    8 * sramMemOpCost M_mem W ≤
      sramWorstBitOps (sramFinitePathStep4Prog (M_mem := M_mem) (W := W) wBase cBase b_coin
        rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) := by
  have h := sramBuildAndSampleCDF_worstBitOps_ge (M_mem := M_mem) (W := W) 4 wBase cBase b_coin
    rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp
  exact (show 8 * sramMemOpCost M_mem W = 2 * 4 * sramMemOpCost M_mem W by ring).trans_le h

lemma sramFinitePathStep4Prog_worstBitOps_le {R_reg M_mem W : ℕ} (wBase cBase b_coin : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R_reg) :
    sramWorstBitOps (sramFinitePathStep4Prog (M_mem := M_mem) (W := W) wBase cBase b_coin
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) ≤
      (8 * b_coin + 178) * sramWordWidth W + 11 * sramMemOpCost M_mem W + b_coin := by
  have h := sramBuildAndSampleCDF_worstBitOps_le (M_mem := M_mem) (W := W) 4 wBase cBase b_coin
    rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp
  have hclog : Nat.clog 2 (max 2 4) = 2 := by decide
  rw [hclog] at h
  exact h.trans (by nlinarith)

/-- **Exact Structural 4-Branch Path Step Law (`sramFinitePathStep4Prog_dist`):**
    When the 4 nonnegative integer weights `dyadicRound4NatWeights w hw hS b_coin` are stored in
    `mem[wBase .. wBase + 3]`, executing `sramFinitePathStep4Prog` on `b_coin` fair coins produces
    the **EXACT** distribution `dyadicRound4Dist w hw hS b_coin` (with ZERO equality-to-zero test!). -/
theorem sramFinitePathStep4Prog_dist {R_reg M_mem W : ℕ} (hW : 1 ≤ W)
    {wBase cBase b_coin : ℕ} (hb : b_coin ≤ W)
    (hw_fit : wBase + 4 ≤ M_mem) (hc_fit : cBase + 4 + 1 ≤ M_mem)
    (h8_lt : 8 < 2 ^ W) (hM_lt : M_mem < 2 ^ W)
    (hdisj : wBase + 4 ≤ cBase ∨ cBase + 4 + 1 ≤ wBase)
    {rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R_reg}
    (h01 : rIdx ≠ rAcc) (h02 : rIdx ≠ rAddr) (h03 : rIdx ≠ rVal) (h04 : rIdx ≠ rOne)
    (h12 : rAcc ≠ rAddr) (h13 : rAcc ≠ rVal) (h14 : rAcc ≠ rOne)
    (h23 : rAddr ≠ rVal) (h24 : rAddr ≠ rOne) (h34 : rVal ≠ rOne)
    (hTT : rTarget ≠ rTmp)
    (hT1 : rTarget ≠ rLo) (hT2 : rTarget ≠ rHi) (hT3 : rTarget ≠ rMid)
    (hT4 : rTarget ≠ rAddr) (hT5 : rTarget ≠ rVal) (hT6 : rTarget ≠ rCmp)
    (hB12 : rLo ≠ rHi) (hB13 : rLo ≠ rMid) (hB14 : rLo ≠ rAddr) (hB15 : rLo ≠ rVal) (hB16 : rLo ≠ rCmp)
    (hB23 : rHi ≠ rMid) (hB24 : rHi ≠ rAddr) (hB25 : rHi ≠ rVal) (hB26 : rHi ≠ rCmp)
    (hB34 : rMid ≠ rAddr) (hB35 : rMid ≠ rVal) (hB36 : rMid ≠ rCmp)
    (hB46 : rAddr ≠ rCmp) (hB56 : rVal ≠ rCmp)
    (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d) (hS : 0 < ∑ d : Fin 4, w d)
    (h2b_lt : 2 ^ b_coin < 2 ^ W)
    (st : SRamState R_reg M_mem W)
    (hmem_w : ∀ d : Fin 4, (st.mem ⟨wBase + d.val, by omega⟩).val =
      dyadicRound4NatWeights w hw hS b_coin d) :
    sramOutDistWith b_coin
      (sramFinitePathStep4Prog wBase cBase b_coin
        rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp)
      st
      (fun s => (⟨(s.regs rLo).val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4)) =
      dyadicRound4Dist w hw hS b_coin := by
  have hsum_eq : (∑ i : Fin 4, (st.mem ⟨wBase + i.val, by omega⟩).val) = 2 ^ b_coin := by
    calc ∑ i : Fin 4, (st.mem ⟨wBase + i.val, by omega⟩).val
        = ∑ i : Fin 4, dyadicRound4NatWeights w hw hS b_coin i :=
          Finset.sum_congr rfl fun i _ => hmem_w i
      _ = 2 ^ b_coin := dyadicRound4NatWeights_sum w hw hS b_coin
  ext d
  rw [sramFinitePathStep4Prog, sramBuildAndSampleCDF_dist hW (by omega) hb hw_fit hc_fit h8_lt hM_lt hdisj
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hTT hT1 hT2 hT3 hT4 hT5 hT6
    hB12 hB13 hB14 hB15 hB16 hB23 hB24 hB25 hB26 hB34 hB35 hB36 hB46 hB56
    st hsum_eq h2b_lt d, hmem_w d, dyadicRound4Dist_eq_natWeights]

/-- Structural `RealizedProtocol` preamble executing one `sramUnifStepDrawProg` draw and `L_steps`
    iterations of `sramFinitePathStep4Prog` (all bitOps & fair coins accounted structurally,
    zero quantum copies/gates/qubits). -/
def pathClassicalSamplingProtocol {n B R_reg M_mem W : ℕ}
    (R_step b_step L_steps wBase cBase b_coin : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R_reg) :
    RealizedProtocol n B R_reg M_mem W :=
  .runSRam (sramUnifStepDrawProg R_step b_step rTarget rTmp rHi rMid rLo)
    (.seqLoop L_steps
      (.runSRam (sramFinitePathStep4Prog wBase cBase b_coin
        rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) .halt)
      .halt)

lemma pathClassicalSamplingProtocol_resources {n B R_reg M_mem W : ℕ}
    (R_step b_step L_steps wBase cBase b_coin : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R_reg)
    (init : SRamState R_reg M_mem W)
    (τ : ((pathClassicalSamplingProtocol (n := n) (B := B)
      R_step b_step L_steps wBase cBase b_coin
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp).toCosted init).Transcript) :
    CostedBatchProtocol.transcriptCopies τ = 0 ∧
    CostedBatchProtocol.transcriptGates τ = 0 ∧
    CostedBatchProtocol.transcriptOracleCalls τ = 0 ∧
    CostedBatchProtocol.transcriptPeakQubits τ = 0 ∧
    CostedBatchProtocol.transcriptBitOps τ ≤
      ((8 * b_step + 8) * sramWordWidth W + 16 * (sramWordWidth W) ^ 2 + b_step) +
        L_steps * ((8 * b_coin + 178) * sramWordWidth W + 11 * sramMemOpCost M_mem W + b_coin) := by
  let P := pathClassicalSamplingProtocol (n := n) (B := B) (W := W) (M_mem := M_mem)
    R_step b_step L_steps wBase cBase b_coin
    rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp
  have hcp := P.toCosted_transcriptCopies_le init τ
  have hgt := P.toCosted_transcriptGates_le init τ
  have hor := P.toCosted_transcriptOracleCalls_eq_zero init τ
  have hpk := P.toCosted_transcriptPeakQubits_le init τ
  have hbo := P.toCosted_transcriptBitOps_le init τ
  have hcp0 : P.worstCopies = 0 := by simp [P, pathClassicalSamplingProtocol, RealizedProtocol.worstCopies]
  have hgt0 : P.worstGates = 0 := by simp [P, pathClassicalSamplingProtocol, RealizedProtocol.worstGates]
  have hpk0 : P.worstPeakQubits = 0 := by
    simp only [P, pathClassicalSamplingProtocol, RealizedProtocol.worstPeakQubits]
    split_ifs <;> simp
  have hbo_le : P.worstBitOps ≤
      ((8 * b_step + 8) * sramWordWidth W + 16 * (sramWordWidth W) ^ 2 + b_step) +
        L_steps * ((8 * b_coin + 178) * sramWordWidth W + 11 * sramMemOpCost M_mem W + b_coin) := by
    simp only [P, pathClassicalSamplingProtocol, RealizedProtocol.worstBitOps, add_zero]
    exact Nat.add_le_add
      (sramUnifStepDrawProg_worstBitOps_le R_step b_step rTarget rTmp rHi rMid rLo)
      (Nat.mul_le_mul_left L_steps
        (sramFinitePathStep4Prog_worstBitOps_le wBase cBase b_coin
          rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp))
  exact ⟨Nat.eq_zero_of_le_zero (hcp.trans_eq hcp0),
    Nat.eq_zero_of_le_zero (hgt.trans_eq hgt0),
    hor,
    Nat.eq_zero_of_le_zero (hpk.trans_eq hpk0),
    hbo.trans hbo_le⟩

/-- Concrete marginal RAM checks and the non-dyadic X,Z regression. -/
theorem thm_PATH_structural_end_to_end :
    -- (1) Concrete `SRamProg` exact-law check for `R = 3, b_step = 8` and `b_coin = 12`
    (∀ (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d) (hS : 0 < ∑ d : Fin 4, w d)
       (st : SRamState 12 16 16),
      (∀ d : Fin 4, (st.mem ⟨d.val, by omega⟩).val = dyadicRound4NatWeights w hw hS 12 d) →
      sramOutDistWith 8
        (sramUnifStepDrawProg (R_reg := 12) (M_mem := 16) (W := 16) 3 8 5 6 8 9 7) st
        (fun s => (⟨(s.regs 7).val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3)) =
        dyadicUnifStepDist 3 (by omega) 8 ∧
      sramOutDistWith 12
        (sramFinitePathStep4Prog (R_reg := 12) (M_mem := 16) (W := 16) 0 4 12 0 1 2 3 4 5 6 7 8 9 10) st
        (fun s => (⟨(s.regs 7).val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4)) =
        dyadicRound4Dist w hw hS 12) ∧
    -- (2) Concrete `R = 3` noncommuting `X, Z` non-dyadic regression
    (let Q : Fin 2 → PauliString 1 := ![Fin.cons .X Fin.elim0, Fin.cons .Z Fin.elim0]
     let θ : Fin 2 → ℝ := ![0, 1 / 3]
     let h : ℝ := 1 / 3
     (∀ k m : ℕ, h * θ 1 ≠ (k : ℝ) / ((2 ^ m : ℕ) : ℝ)) ∧
     (pauliSymplectic (Q 1) (Q 0) = 1) ∧
     (tvDist (dyadicUnifStepDist 3 (by omega) 8) (finUniformDist 3 (by omega)) < 1 / 64)) := by
  refine ⟨fun w hw hS st hmem_w => ⟨?_, ?_⟩, ?_⟩
  · exact sramUnifStepDrawProg_dist (by omega) (by decide) (by omega) (by decide) (by decide) st
  · exact sramFinitePathStep4Prog_dist (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (Or.inl (by omega))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      w hw hS (by decide) st (fun d => by simpa using hmem_w d)
  · rcases regression_PATH_R3_XZ_nondyadic with ⟨hnd, hsymp, _, htv⟩
    exact ⟨hnd, hsymp, htv⟩

/-- Independent calls use fresh coins and four supplied integer counts. Five spare bits
    suffice for every count, including the entire mass, and the 16 memory addresses. -/
def pathDrawState (b : ℕ) (counts : Fin 4 → ℕ) : SRamState 12 16 (b + 5) where
  regs := fun _ => ⟨0, Nat.two_pow_pos _⟩
  mem := fun i => ⟨counts ⟨i.val % 4, by omega⟩ % 2 ^ (b + 5), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  coinIdx := 0

def pathRamKernel (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d) (hS : 0 < ∑ d, w d)
    (b : ℕ) : ProbDistribution (Fin 4) :=
  sramOutDistWith b (sramFinitePathStep4Prog 0 4 b 0 1 2 3 4 5 6 7 8 9 10)
    (pathDrawState b (dyadicRound4NatWeights w hw hS b))
    (fun s => ⟨(s.regs 7).val % 4, by omega⟩)

lemma pathRamKernel_eq (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d) (hS : 0 < ∑ d, w d)
    (b : ℕ) : pathRamKernel w hw hS b = dyadicRound4Dist w hw hS b := by
  have hpow : 2 ^ (b + 5) = 2 ^ b * 32 := by norm_num [pow_add]
  have hb := Nat.two_pow_pos b
  unfold pathRamKernel
  refine sramFinitePathStep4Prog_dist (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (Or.inl (by omega))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      w hw hS (by omega) _ ?_
  intro d
  have hd : dyadicRound4NatWeights w hw hS b d ≤ 2 ^ b := by
    rw [← dyadicRound4NatWeights_sum w hw hS b]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
  have hlt : dyadicRound4NatWeights w hw hS b d < 2 ^ (b + 5) := by omega
  simp only [pathDrawState, zero_add, Nat.mod_eq_of_lt d.isLt, Nat.mod_eq_of_lt hlt]

/-- State update with branch likelihoods from fresh RAM runs. The deterministic
    Pauli update, sign and normalization arithmetic remain mathematical operations. -/
def pathRamStep {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (b_coin : ℕ) (ℓ : Fin M) (d : Fin 4) (st : PauliPathState n M) : PauliPathState n M :=
  if pauliSymplectic (Q ℓ) st.pauli = 0 then
    { st with prob := if d = 0 then st.prob else 0 }
  else
    have hS : 0 < ∑ i : Fin 4, finitePathWeights4 ap ℓ i := by
      rw [finitePathWeights4_sum]
      linarith [(finitePathApprox_bounds ap hr_lo hr_hi ℓ).2.2.2.2.2.1]
    let q : ProbDistribution (Fin 4) :=
      pathRamKernel (finitePathWeights4 ap ℓ) (finitePathWeights4_nonneg ap ℓ) hS b_coin
    let ph := finitePathPHat ap ℓ
    let rh := ap.r_hat ℓ
    match d with
    | ⟨0, _⟩ =>
        { pauli := st.pauli
          sign := st.sign
          prob := st.prob * (q 0 : ℝ)
          weight := st.weight * ph
          sineSet := st.sineSet
          unskipped := insert ℓ st.unskipped }
    | ⟨1, _⟩ =>
        { pauli := st.pauli
          sign := -st.sign
          prob := st.prob * (q 1 : ℝ)
          weight := st.weight * ph
          sineSet := st.sineSet
          unskipped := insert ℓ st.unskipped }
    | ⟨2, _⟩ =>
        { pauli := pauliMul (Q ℓ) st.pauli
          sign := st.sign * pauliAntiSign (Q ℓ) st.pauli
          prob := st.prob * (q 2 : ℝ)
          weight := st.weight * (ph / rh)
          sineSet := insert ℓ st.sineSet
          unskipped := insert ℓ st.unskipped }
    | ⟨3, _⟩ =>
        { pauli := pauliMul (Q ℓ) st.pauli
          sign := -(st.sign * pauliAntiSign (Q ℓ) st.pauli)
          prob := st.prob * (q 3 : ℝ)
          weight := st.weight * (ph / rh)
          sineSet := insert ℓ st.sineSet
          unskipped := insert ℓ st.unskipped }

/-- Length-`k` finite-precision 4-branch path evaluation starting from `Q j`. -/
def pathRamEval {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (b_coin : ℕ) (j : Fin M) :
    (k : ℕ) → (j.val + 1 + k ≤ M) → (Fin k → Fin 4) → PauliPathState n M
  | 0, _, _ =>
      { pauli := Q j
        sign := 1
        prob := 1
        weight := 1
        sineSet := ∅
        unskipped := ∅ }
  | k + 1, hk, b =>
      pathRamStep ap hr_lo hr_hi b_coin ⟨j.val + 1 + k, by omega⟩ (b ⟨k, by omega⟩)
        (pathRamEval ap hr_lo hr_hi b_coin j k (by omega) (fun i => b ⟨i.val, by omega⟩))
section PathLikelihood
variable {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (b : ℕ) (j : Fin M)

lemma pathRamStep_eq (ℓ : Fin M) (d : Fin 4) (st : PauliPathState n M) :
    pathRamStep ap hr_lo hr_hi b ℓ d st = finitePathStep4 ap hr_lo hr_hi b ℓ d st := by
  fin_cases d <;> simp only [pathRamStep, finitePathStep4, pathRamKernel_eq]

lemma pathRamEval_eq (k : ℕ) (hk : j.val + 1 + k ≤ M) (a : Fin k → Fin 4) :
    pathRamEval ap hr_lo hr_hi b j k hk a = finitePathEval4 ap hr_lo hr_hi b j k hk a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pathRamEval, finitePathEval4, pathRamStep_eq, ih]

/-- Read output zero as true, pooling the three remaining outcomes as false. -/
def pathRamSignProb (b k : ℕ) (hk : k ≤ 2 ^ b) : ℝ :=
  pathRamKernel ![(k : ℝ),0,0,((2 ^ b : ℕ) : ℝ) - k] (by
    have h : (k : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hk
    intro i
    fin_cases i <;>
      first | exact Nat.cast_nonneg _ | exact le_rfl | exact sub_nonneg.mpr h)
    (by simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h := (Nat.cast_pos (α := ℝ)).mpr (Nat.two_pow_pos b)
        linarith) b 0

lemma pathRamSignProb_eq (b k : ℕ) (hk : k ≤ 2 ^ b) :
    pathRamSignProb b k hk = (k : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
  have h : ((2 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
  unfold pathRamSignProb
  rw [pathRamKernel_eq, dyadicRound4Dist_eq_natWeights]
  simp only [dyadicRound4NatWeights, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, add_zero, add_sub_cancel, div_mul_cancel₀ _ h,
    Nat.floor_natCast]

/-- Exact conditional path and terminal sign likelihood. Clipping the final count
    also defines the sampler on branches of probability zero. -/
theorem pathRamJointLikelihood (a : Fin (M - 1 - j.val) → Fin 4) (c : Bool) :
    let ev := pathRamEval ap hr_lo hr_hi b j (M - 1 - j.val) (by omega) a
    let k := Nat.floor (((1 + ev.weight / 3) / 2) * ((2 ^ b : ℕ) : ℝ))
    let p := pathRamSignProb b (min k (2 ^ b)) (min_le_right _ _)
    (finitePathJointDist ap hr_lo hr_hi hr_prod b j (a,c) : ℝ) =
      ev.prob * (if c then p else 1 - p) := by
  simp only [pathRamEval_eq, pathRamSignProb_eq]
  let ev := finitePathEval4 ap hr_lo hr_hi b j (M - 1 - j.val) (by omega) a
  let N : ℕ := 2 ^ b
  let k := Nat.floor (((1 + ev.weight / 3) / 2) * ((N : ℕ) : ℝ))
  let q := (k : ℝ) / (N : ℝ)
  have htrue : 0 ≤ ev.prob * q :=
    prob_nonneg (finitePathJointDist ap hr_lo hr_hi hr_prod b j) (a,true)
  have hfalse : 0 ≤ ev.prob * (1 - q) :=
    prob_nonneg (finitePathJointDist ap hr_lo hr_hi hr_prod b j) (a,false)
  change ev.prob * (if c then q else 1 - q) =
    ev.prob * (if c then (min k N : ℕ) / (N : ℝ) else 1 - (min k N : ℕ) / (N : ℝ))
  by_cases hp : ev.prob = 0
  · rw [hp, zero_mul, zero_mul]
  have hpos : 0 < ev.prob := lt_of_le_of_ne (by linarith) (Ne.symm hp)
  have hq : q ≤ 1 := by nlinarith
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos b)
  have hk : k ≤ N := by
    have h := (div_le_iff₀ hN).mp hq
    rw [one_mul] at h
    exact_mod_cast h
  rw [min_eq_left hk]

end PathLikelihood

end StructuralPathLift

/-! ## Section 2: Structural `TRIAL` Lift (`SRamProg` + `RealizedProtocol` + `3^w` Local-Shadow Link) -/

section StructuralTrialLift

/-- First-order `SRamProg` for the `b_term`-bit dyadic Hamiltonian-term index draw over `Fin T_H`
    (structurally charges `≥ 2 * T_H * sramMemOpCost M_mem W` bitOps and `b_term` fair coins). -/
def sramTrialTermDrawProg {R_reg M_mem W : ℕ} (T_H wBase cBase b_term : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R_reg) :
    SRamProg R_reg M_mem W :=
  sramBuildAndSampleCDF T_H wBase cBase b_term
    rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp

lemma sramTrialTermDrawProg_maxCoins {R_reg M_mem W : ℕ} (T_H wBase cBase b_term : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R_reg) :
    sramMaxCoins (sramTrialTermDrawProg (M_mem := M_mem) (W := W) T_H wBase cBase b_term
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) = b_term :=
  sramBuildAndSampleCDF_maxCoins T_H wBase cBase b_term _ _ _ _ _ _ _ _ _ _ _

lemma sramTrialTermDrawProg_worstBitOps_ge {R_reg M_mem W : ℕ} (T_H wBase cBase b_term : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R_reg) :
    2 * T_H * sramMemOpCost M_mem W ≤
      sramWorstBitOps (sramTrialTermDrawProg (M_mem := M_mem) (W := W) T_H wBase cBase b_term
        rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) :=
  sramBuildAndSampleCDF_worstBitOps_ge T_H wBase cBase b_term _ _ _ _ _ _ _ _ _ _ _

/-- Canonical identity wire embedding `Fin n ↪ Fin (1 * n + 0)` (zero cast, zero ancillas!). -/
def trialOneCopyWireEmb (n : ℕ) : Fin n ↪ Fin (1 * n + 0) where
  toFun i := ⟨i.val, by omega⟩
  inj' a b h := Fin.ext (by simpa using congrArg Fin.val h)

/-- **Unflagged `RealizedQuantumStep` for one reversed-shift `pauliPiOver4Word` (`TRIAL`):**
    Acts on `k = 1` copy of `n` qubits with `q_anc = 0` (ZERO flag qubit!), structurally deriving:
    - `stepLiveQubits = n ≤ 2 * n < 2 * (n + 1)` (strictly unflagged!),
    - `stepGateCount ≤ 8 * n + 2`! -/
def trialUnflaggedShiftStep {n T_H : ℕ} (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (b : Bool) (l : Fin T_H) : RealizedQuantumStep n 2 where
  k := 1
  hk := by omega
  q_anc := 0
  circuit := WUP.GeneralTomography.embedCliffordTWord (trialOneCopyWireEmb n) (unflaggedShiftWord c P_H b l)

lemma trialUnflaggedShiftStep_liveQubits {n T_H : ℕ} (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (b : Bool) (l : Fin T_H) :
    (trialUnflaggedShiftStep c P_H b l).stepLiveQubits = n := by
  simp [trialUnflaggedShiftStep, RealizedQuantumStep.stepLiveQubits]

lemma trialUnflaggedShiftStep_gateCount_le {n T_H : ℕ} (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (b : Bool) (l : Fin T_H) :
    (trialUnflaggedShiftStep c P_H b l).stepGateCount ≤ 8 * n + 2 := by
  simp only [trialUnflaggedShiftStep, RealizedQuantumStep.stepGateCount,
    WUP.GeneralTomography.embedCliffordTWord_length]
  exact unflaggedShiftWord_length_le c P_H b l

/-- Repeated one-row `SRamProg` kernel for the tied gradient subtraction from the `+` and `-`
    Pauli expectation tables via `sramRatLinearComb` + `sramSignedSub` (`0` coins, genuine
    `Ω(B_tied * M * memOpCost)` lower bound AND polynomial upper bound!). -/
def sramTrialTiedPostProg {R_reg M_mem W : ℕ}
    (B_tied M cSBase cMBase xPSBase xPMBase xMSBase xMMBase : ℕ)
    (rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
     rDS rDM rNegS rNegM rZero rCmp : Fin R_reg) : SRamProg R_reg M_mem W :=
  .repeatN B_tied (SRamProg.seqList [
    sramRatLinearComb M cSBase cMBase xPSBase xPMBase
      rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rNS rNM rCmp,
    sramRatLinearComb M cSBase cMBase xMSBase xMMBase
      rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccMS rAccMM rNS rNM rCmp,
    sramSignedSub rAccPS rAccPM rAccMS rAccMM rDS rDM rNegS rNegM rZero rOne rCmp
  ])

lemma sramTrialTiedPostProg_maxCoins {R_reg M_mem W : ℕ}
    (B_tied M cSBase cMBase xPSBase xPMBase xMSBase xMMBase : ℕ)
    (rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
     rDS rDM rNegS rNegM rZero rCmp : Fin R_reg) :
    sramMaxCoins (sramTrialTiedPostProg (M_mem := M_mem) (W := W)
      B_tied M cSBase cMBase xPSBase xPMBase xMSBase xMMBase
      rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
      rDS rDM rNegS rNegM rZero rCmp) = 0 := by
  simp [sramTrialTiedPostProg, SRamProg.seqList, sramMaxCoins,
    sramRatLinearComb_maxCoins, sramSignedSub_maxCoins]

private lemma sramRatLinearComb_worstBitOps_ge {R_reg M_mem W : ℕ}
    (M cSBase cMBase xSBase xMBase : ℕ)
    (rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp : Fin R_reg) :
    4 * M * sramMemOpCost M_mem W ≤
      sramWorstBitOps (sramRatLinearComb (M_mem := M_mem) (W := W)
        M cSBase cMBase xSBase xMBase
        rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp) := by
  simp only [sramRatLinearComb, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
  generalize sramWorstBitOps (sramSignedMul (M_mem := M_mem) (W := W) rCS rCM rXS rXM rPS rPM) = a
  generalize sramWorstBitOps (sramSignedAdd (M_mem := M_mem) (W := W) rAccS rAccM rPS rPM rNS rNM rCmp) = b
  generalize sramWordWidth W = w
  generalize sramMemOpCost M_mem W = mc
  have hstep : 4 * mc ≤
      4 * w + (4 * w + (mc + (4 * w + (4 * w + (mc + (4 * w + (4 * w + (mc +
        (4 * w + (4 * w + (mc + (a + (b + (4 * w + (4 * w + 4 * w))))))))))))))) := by omega
  have hmul := Nat.mul_le_mul_left M hstep
  have heq : 4 * M * mc = M * (4 * mc) := by ring
  omega

lemma sramTrialTiedPostProg_worstBitOps_ge {R_reg M_mem W : ℕ}
    (B_tied M cSBase cMBase xPSBase xPMBase xMSBase xMMBase : ℕ)
    (rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
     rDS rDM rNegS rNegM rZero rCmp : Fin R_reg) :
    8 * B_tied * M * sramMemOpCost M_mem W ≤
      sramWorstBitOps (sramTrialTiedPostProg (M_mem := M_mem) (W := W)
        B_tied M cSBase cMBase xPSBase xPMBase xMSBase xMMBase
        rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
        rDS rDM rNegS rNegM rZero rCmp) := by
  simp only [sramTrialTiedPostProg, SRamProg.seqList, sramWorstBitOps]
  have hP := sramRatLinearComb_worstBitOps_ge (M_mem := M_mem) (W := W) M cSBase cMBase xPSBase xPMBase
    rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rNS rNM rCmp
  have hM := sramRatLinearComb_worstBitOps_ge (M_mem := M_mem) (W := W) M cSBase cMBase xMSBase xMMBase
    rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccMS rAccMM rNS rNM rCmp
  have hrow : 8 * M * sramMemOpCost M_mem W ≤
      sramWorstBitOps (sramRatLinearComb (M_mem := M_mem) (W := W) M cSBase cMBase xPSBase xPMBase
        rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rNS rNM rCmp) +
      (sramWorstBitOps (sramRatLinearComb (M_mem := M_mem) (W := W) M cSBase cMBase xMSBase xMMBase
        rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccMS rAccMM rNS rNM rCmp) +
        sramWorstBitOps (sramSignedSub (M_mem := M_mem) (W := W)
          rAccPS rAccPM rAccMS rAccMM rDS rDM rNegS rNegM rZero rOne rCmp)) := by nlinarith
  calc 8 * B_tied * M * sramMemOpCost M_mem W
      = B_tied * (8 * M * sramMemOpCost M_mem W) := by ring
    _ ≤ _ := Nat.mul_le_mul_left B_tied hrow

lemma sramTrialTiedPostProg_worstBitOps_le {R_reg M_mem W : ℕ}
    (B_tied M cSBase cMBase xPSBase xPMBase xMSBase xMMBase : ℕ)
    (rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
     rDS rDM rNegS rNegM rZero rCmp : Fin R_reg) :
    sramWorstBitOps (sramTrialTiedPostProg (M_mem := M_mem) (W := W)
      B_tied M cSBase cMBase xPSBase xPMBase xMSBase xMMBase
      rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
      rDS rDM rNegS rNegM rZero rCmp) ≤
      B_tied * (32 * M * (sramWordWidth W) ^ 2 + (146 * M + 73) * sramWordWidth W +
        8 * M * sramMemOpCost M_mem W) := by
  simp only [sramTrialTiedPostProg, SRamProg.seqList, sramWorstBitOps]
  have hP := sramRatLinearComb_worstBitOps (M_mem := M_mem) (W := W) M cSBase cMBase xPSBase xPMBase
    rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rNS rNM rCmp
  have hM := sramRatLinearComb_worstBitOps (M_mem := M_mem) (W := W) M cSBase cMBase xMSBase xMMBase
    rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccMS rAccMM rNS rNM rCmp
  have hS := sramSignedSub_worstBitOps (M_mem := M_mem) (W := W)
    rAccPS rAccPM rAccMS rAccMM rDS rDM rNegS rNegM rZero rOne rCmp
  refine Nat.mul_le_mul_left B_tied ?_
  nlinarith

section TrialReport

variable {R D W : ℕ}
    (M cSBase cMBase xPSBase xPMBase xMSBase xMMBase : ℕ)
    (rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
     rDS rDM rNegS rNegM rZero rCmp : Fin R)

/-- One coefficient block per tied row. Two output words per row follow the
    negative-shift magnitude table. This is a resource bound on the RAM code.
    Its arithmetic correctness requires a suitable memory layout and precision. -/
def sramTrialReport : ℕ → SRamProg R D W
  | 0 => .nop
  | j + 1 =>
    .seq (sramTrialReport j)
      (.seq (sramTrialTiedPostProg 1 M (cSBase + j * M) (cMBase + j * M)
        xPSBase xPMBase xMSBase xMMBase rIdx rOne rAddr rCS rCM rXS rXM rPS rPM
        rAccPS rAccPM rAccMS rAccMM rNS rNM rDS rDM rNegS rNegM rZero rCmp)
        (.seq (.instr (.loadConst rAddr (sramWrap W (xMMBase + M + 2*j))))
         (.seq (.instr (.storeMem rAddr rDS))
          (.seq (.instr (.loadConst rAddr (sramWrap W (xMMBase + M + 2*j + 1))))
                (.instr (.storeMem rAddr rDM))))))

lemma sramTrialReport_cost (rows : ℕ) :
    let p := sramTrialReport (D := D) (W := W) M cSBase cMBase xPSBase xPMBase xMSBase xMMBase
      rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
      rDS rDM rNegS rNegM rZero rCmp rows
    8 * rows * M * sramMemOpCost D W ≤ sramWorstBitOps p ∧
    sramWorstBitOps p ≤ rows * (32 * M * (sramWordWidth W) ^ 2 + (146 * M + 73) * sramWordWidth W +
      8 * M * sramMemOpCost D W + 2 * sramAluCost W + 2 * sramMemOpCost D W) := by
  induction rows with
  | zero => simp [sramTrialReport, sramWorstBitOps]
  | succ j ih =>
    obtain ⟨hl,hu⟩ := ih
    have hlo := sramTrialTiedPostProg_worstBitOps_ge (M_mem := D) (W := W)
      1 M (cSBase + j*M) (cMBase + j*M) xPSBase xPMBase xMSBase xMMBase
      rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
      rDS rDM rNegS rNegM rZero rCmp
    have hup := sramTrialTiedPostProg_worstBitOps_le (M_mem := D) (W := W)
      1 M (cSBase + j*M) (cMBase + j*M) xPSBase xPMBase xMSBase xMMBase
      rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
      rDS rDM rNegS rNegM rZero rCmp
    simp only [sramTrialReport, sramWorstBitOps, sramInstrCost]
    constructor
    · rw [show 8 * (j+1) * M * sramMemOpCost D W =
        8 * j * M * sramMemOpCost D W + 8 * 1 * M * sramMemOpCost D W by ring]
      exact Nat.add_le_add hl (hlo.trans (Nat.le_add_right _ _))
    · rw [Nat.succ_mul]
      apply Nat.add_le_add hu
      rw [one_mul] at hup
      omega

end TrialReport

section TrialRouting

variable {n T R D W : ℕ} (c : Fin T → ℝ) (P : Fin T → PauliString n)
    (b : Bool) (fallback : Fin T) (out : ℕ) (idx tmp test : Fin R)

/-- Test a decoded CDF index without modifying the source register. -/
def trialMatch (i : Fin T) : SRamProg R D W :=
  .seq (.instr (.loadConst tmp (sramWrap W T)))
    (.seq (.instr (.divMod test test idx tmp))
      (.seq (.instr (.loadConst tmp (sramWrap W i.val)))
        (.instr (.cmpEq test test tmp))))

lemma trialMatch_spec (hT : T < 2 ^ W) (h1 : idx ≠ tmp) (h2 : idx ≠ test)
    (h3 : test ≠ tmp) (i : Fin T) (st : SRamState R D W) :
    let s := (execSRam (trialMatch idx tmp test i) (fun _ => false) st).1
    s.regs idx = st.regs idx ∧
      ((s.regs test).val ≠ 0 ↔ (st.regs idx).val % T = i.val) := by
  have ht : 0 < T := Nat.zero_lt_of_lt i.isLt
  have hm := (Nat.mod_lt (st.regs idx).val ht).trans hT
  have hpow : 1 < 2 ^ W := by omega
  simp only [trialMatch, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
    Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h3, sramWrap_val_of_lt hT, sramWrap_val_of_lt (i.isLt.trans hT),
    ite_eq_right ht.ne', sramWrap_val_of_lt hm]
  split_ifs <;> simp_all [sramWrap_val, Nat.mod_eq_of_lt hpow]

/-- A linear scan of the Hamiltonian table. Each branch is a static shift on one copy. -/
def trialRoute : List (Fin T) → RealizedProtocol n 2 R D W
  | [] => .qMeasureStatic (trialUnflaggedShiftStep c P b fallback) out .halt
  | i :: is => .runSRam (trialMatch idx tmp test i)
      (.ifRegNz test (.qMeasureStatic (trialUnflaggedShiftStep c P b i) out .halt)
        (trialRoute is))

lemma trialRoute_resources (is : List (Fin T)) :
    let p := trialRoute (D := D) (W := W) c P b fallback out idx tmp test is
    p.worstCopies = 1 ∧ p.worstGates ≤ 8 * n + 2 ∧ p.worstPeakQubits = n ∧
      p.worstBitOps ≤ n * sramMemOpCost D W +
        is.length * (3 * sramAluCost W + sramMulCost W + sramWordWidth W) := by
  induction is with
  | nil =>
    simp only [trialRoute, RealizedProtocol.worstCopies, RealizedProtocol.worstGates,
      RealizedProtocol.worstPeakQubits, RealizedProtocol.worstBitOps, add_zero,
      trialUnflaggedShiftStep_liveQubits, List.length_nil, zero_mul, max_eq_left (Nat.zero_le n)]
    exact ⟨rfl, trialUnflaggedShiftStep_gateCount_le c P b fallback, trivial, le_rfl⟩
  | cons i is ih =>
    obtain ⟨hc,hg,hp,hw⟩ := ih
    simp only [trialRoute, RealizedProtocol.worstCopies, RealizedProtocol.worstGates,
      RealizedProtocol.worstPeakQubits, RealizedProtocol.worstBitOps, add_zero,
      trialUnflaggedShiftStep_liveQubits, List.length_cons, hc, hp, max_eq_left (Nat.zero_le n),
      trialMatch, sramWorstBitOps, sramInstrCost]
    refine ⟨?_, max_le (trialUnflaggedShiftStep_gateCount_le c P b i) hg, max_self _, ?_⟩
    · change max 1 1 = 1
      exact max_self _
    · rw [Nat.succ_mul]
      omega

/-- The erased compiler selects exactly the decoded label. The existential state
    records the scratch values passed to the continuation after the comparisons. -/
theorem trialRoute_selected (hT : T < 2 ^ W) (h1 : idx ≠ tmp) (h2 : idx ≠ test)
    (h3 : test ≠ tmp) {Out : Type}
    (k : SRamState R D W → CostedBatchProtocol (QubitVec n) Out 2)
    (i : Fin T) (is : List (Fin T)) (hi : i ∈ is)
    (st : SRamState R D W) (hidx : (st.regs idx).val % T = i.val) :
    ∃ s : SRamState R D W, s.regs idx = st.regs idx ∧
      ((trialRoute c P b fallback out idx tmp test is).toCostedK st k).toProtocol =
      (RealizedProtocol.toCostedK (.qMeasureStatic (trialUnflaggedShiftStep c P b i) out .halt)
        s k).toProtocol := by
  induction is generalizing st with
  | nil => simp at hi
  | cons j is ih =>
    let s := (execSRam (trialMatch idx tmp test j) (fun _ => false) st).1
    obtain ⟨hs,ht⟩ := trialMatch_spec idx tmp test hT h1 h2 h3 j st
    have hz : sramMaxCoins (trialMatch (D := D) (W := W) idx tmp test j) = 0 := rfl
    rw [trialRoute, RealizedProtocol.toCostedK, ite_eq_left hz, addRootBitOps_toProtocol]
    rw [RealizedProtocol.toCostedK, addRootBitOps_toProtocol]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left (ht.mpr hidx)]
      exact ⟨s, hs, rfl⟩
    · have hne : ¬ (st.regs idx).val % T = j.val := fun h => he (Fin.ext (hidx.symm.trans h))
      rw [ite_eq_right (mt ht.mp hne)]
      obtain ⟨s',hs',heq⟩ := ih ((List.mem_cons.mp hi).resolve_left he) s
        (by rw [show s.regs idx = _ from hs, hidx])
      exact ⟨s', hs'.trans hs, heq⟩

/-- The same label has the supplied dyadic mass and determines the compiled
    measurement for every coin word. Registers 0–10 are the CDF workspace. -/
theorem trialTermDraw_selected_shift {a z bits : ℕ} (hW : 1 ≤ W) (hb : bits ≤ W)
    (ha : a + T ≤ D) (hz : z + T + 1 ≤ D) (ht : 2 * T < 2 ^ W) (hd : D < 2 ^ W)
    (hdisj : a + T ≤ z ∨ z + T + 1 ≤ a)
    (st : SRamState 12 D W)
    (hsum : (∑ i : Fin T, (st.mem ⟨a + i.val, by omega⟩).val) = 2 ^ bits)
    (hpow : 2 ^ bits < 2 ^ W)
    {Out : Type} (k : SRamState 12 D W → CostedBatchProtocol (QubitVec n) Out 2) :
    let draw := sramTrialTermDrawProg (M_mem := D) (W := W) (R_reg := 12)
      T a z bits 0 1 2 3 4 5 6 7 8 9 10
    let label := fun s : SRamState 12 D W =>
      (⟨(s.regs 7).val % T, Nat.mod_lt _ (Nat.zero_lt_of_lt fallback.isLt)⟩ : Fin T)
    (∀ i : Fin T, (sramOutDistWith bits draw st label i : ℝ) =
      ((st.mem ⟨a + i.val, by omega⟩).val : ℝ) / ((2 ^ bits : ℕ) : ℝ)) ∧
    (∀ cs : BitWord bits,
      let u := sramFinalState draw (sramCoinStream st.coinIdx bits cs) st
      ∃ s : SRamState 12 D W, s.regs 7 = u.regs 7 ∧
        ((trialRoute c P b fallback out 7 6 10 (List.finRange T)).toCostedK u k).toProtocol =
        (RealizedProtocol.toCostedK
          (.qMeasureStatic (trialUnflaggedShiftStep c P b (label u)) out .halt) s k).toProtocol) := by
  intro draw label
  refine ⟨fun i => ?_, fun cs => ?_⟩
  · unfold draw label sramTrialTermDrawProg
    exact sramBuildAndSampleCDF_dist hW (Nat.zero_lt_of_lt fallback.isLt) hb ha hz ht hd hdisj
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) st hsum hpow i
  · intro u
    exact trialRoute_selected c P b fallback out 7 6 10 (by omega)
      (by decide) (by decide) (by decide) k (label u) (List.finRange T) (by simp) u rfl

end TrialRouting

/-- Draw-dependent unflagged `RealizedProtocol n 2` in `WUP.Foundations.StructuralCostModel`:
    executes `N_plus` unflagged `+`-shift draws & measurements, then `N_minus` unflagged `-`-shift
    draws & measurements on the SAME `≤ n` (`≤ 2n < 2(n+1)`) qubits, then `sramTrialReport`
    over all `B_tied` tied rows! -/
def trialUnflaggedStructuralProtocol {n T_H R_reg M_mem W : ℕ}
    (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n) (l0 : Fin T_H)
    (N_plus N_minus B_tied M b_term : ℕ)
    (wBase cBase outAddr cSBase cMBase xPSBase xPMBase xMSBase xMMBase : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp
     rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM rDS rDM rNegS rNegM rZero : Fin R_reg) :
    RealizedProtocol n 2 R_reg M_mem W :=
  let termDraw := sramTrialTermDrawProg T_H wBase cBase b_term
    rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp
  let shiftPlus := trialRoute c P_H true l0 outAddr rLo rTmp rCmp (List.finRange T_H)
  let shiftMinus := trialRoute c P_H false l0 outAddr rLo rTmp rCmp (List.finRange T_H)
  let tiedPost := sramTrialReport M cSBase cMBase xPSBase xPMBase xMSBase xMMBase
    rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
    rDS rDM rNegS rNegM rZero rCmp B_tied
  .seqLoop N_plus (.runSRam termDraw shiftPlus)
    (.seqLoop N_minus (.runSRam termDraw shiftMinus)
      (.runSRam tiedPost .halt))

/-- **Structural Resource Theorem for `trialUnflaggedStructuralProtocol` (`TRIAL`):**
    Proves directly inside `WUP.Foundations.StructuralCostModel`:
    - `transcriptPeakQubits ≤ n ≤ 2 * n` (and strictly `< 2 * (n + 1)` whenever `1 ≤ n` — NO flag qubit!),
    - `transcriptCopies ≤ N_plus + N_minus`,
    - `transcriptGates ≤ (N_plus + N_minus) * (8 * n + 2)`,
    - `transcriptOracleCalls = 0`,
    - `transcriptBitOps ≤ worstBitOps`, AND `worstBitOps` structurally charges at least
      `(N_plus + N_minus) * (2 * T_H * memOpCost) + 8 * B_tied * M * memOpCost`! -/
theorem trialUnflaggedStructuralProtocol_resources {n T_H R_reg M_mem W : ℕ} (hn : 1 ≤ n)
    (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n) (l0 : Fin T_H)
    (N_plus N_minus B_tied M b_term : ℕ)
    (wBase cBase outAddr cSBase cMBase xPSBase xPMBase xMSBase xMMBase : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp
     rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM rDS rDM rNegS rNegM rZero : Fin R_reg)
    (init : SRamState R_reg M_mem W) :
    let P := trialUnflaggedStructuralProtocol (W := W) (M_mem := M_mem)
      c P_H l0 N_plus N_minus B_tied M b_term
      wBase cBase outAddr cSBase cMBase xPSBase xPMBase xMSBase xMMBase
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp
      rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM rDS rDM rNegS rNegM rZero
    ((N_plus + N_minus) * (2 * T_H * sramMemOpCost M_mem W) + 8 * B_tied * M * sramMemOpCost M_mem W ≤
      P.worstBitOps) ∧
    (∀ τ : (P.toCosted init).Transcript,
      CostedBatchProtocol.transcriptCopies τ ≤ N_plus + N_minus ∧
      CostedBatchProtocol.transcriptGates τ ≤ (N_plus + N_minus) * (8 * n + 2) ∧
      CostedBatchProtocol.transcriptOracleCalls τ = 0 ∧
      CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n ∧
      CostedBatchProtocol.transcriptPeakQubits τ < 2 * (n + 1) ∧
      CostedBatchProtocol.transcriptBitOps τ ≤ P.worstBitOps) := by
  intro P
  obtain ⟨hcp,hgp,hpp,_⟩ := trialRoute_resources (D := M_mem) (W := W)
    c P_H true l0 outAddr rLo rTmp rCmp (List.finRange T_H)
  obtain ⟨hcm,hgm,hpm,_⟩ := trialRoute_resources (D := M_mem) (W := W)
    c P_H false l0 outAddr rLo rTmp rCmp (List.finRange T_H)
  have hcp_w : P.worstCopies = N_plus + N_minus := by
    simp [P, trialUnflaggedStructuralProtocol, RealizedProtocol.worstCopies, hcp, hcm]
  have hgt_w : P.worstGates ≤ (N_plus + N_minus) * (8 * n + 2) := by
    simp only [P, trialUnflaggedStructuralProtocol, RealizedProtocol.worstGates, add_zero]
    nlinarith
  have hpk_w : P.worstPeakQubits ≤ n := by
    simp only [P, trialUnflaggedStructuralProtocol, RealizedProtocol.worstPeakQubits,
      hpp, hpm]
    split_ifs <;> omega
  have hbo_ge : (N_plus + N_minus) * (2 * T_H * sramMemOpCost M_mem W) +
      8 * B_tied * M * sramMemOpCost M_mem W ≤ P.worstBitOps := by
    simp only [P, trialUnflaggedStructuralProtocol, RealizedProtocol.worstBitOps, add_zero]
    have htd := sramTrialTermDrawProg_worstBitOps_ge (M_mem := M_mem) (W := W) T_H wBase cBase b_term
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp
    obtain ⟨htp,_⟩ := sramTrialReport_cost (D := M_mem) (W := W)
      M cSBase cMBase xPSBase xPMBase xMSBase xMMBase
      rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
      rDS rDM rNegS rNegM rZero rCmp B_tied
    rw [add_mul, add_assoc]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left N_plus (htd.trans (Nat.le_add_right _ _)))
      (Nat.add_le_add (Nat.mul_le_mul_left N_minus (htd.trans (Nat.le_add_right _ _))) htp)
  refine ⟨hbo_ge, fun τ => ?_⟩
  have hpk := (P.toCosted_transcriptPeakQubits_le init τ).trans hpk_w
  exact ⟨(P.toCosted_transcriptCopies_le init τ).trans_eq hcp_w,
    (P.toCosted_transcriptGates_le init τ).trans hgt_w,
    P.toCosted_transcriptOracleCalls_eq_zero init τ,
    by omega,
    by omega,
    P.toCosted_transcriptBitOps_le init τ⟩

theorem trialUnflaggedStructuralProtocol_bitOps_le {n T_H R_reg M_mem W : ℕ}
    (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n) (l0 : Fin T_H)
    (N_plus N_minus B_tied M b_term : ℕ)
    (wBase cBase outAddr cSBase cMBase xPSBase xPMBase xMSBase xMMBase : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp
     rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM rDS rDM rNegS rNegM rZero : Fin R_reg)
    :
    let P := trialUnflaggedStructuralProtocol (W := W) (M_mem := M_mem)
      c P_H l0 N_plus N_minus B_tied M b_term
      wBase cBase outAddr cSBase cMBase xPSBase xPMBase xMSBase xMMBase
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp
      rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM rDS rDM rNegS rNegM rZero
    let drawCost := (24 * T_H + 25 * Nat.clog 2 (max 2 T_H) + 8 * b_term + 32) * sramWordWidth W +
        (2 * T_H + Nat.clog 2 (max 2 T_H) + 1) * sramMemOpCost M_mem W + b_term
    let routeCost := n * sramMemOpCost M_mem W +
        T_H * (3 * sramAluCost W + sramMulCost W + sramWordWidth W)
    let reportCost := B_tied * (32 * M * (sramWordWidth W) ^ 2 + (146 * M + 73) * sramWordWidth W +
      8 * M * sramMemOpCost M_mem W + 2 * sramAluCost W + 2 * sramMemOpCost M_mem W)
    P.worstBitOps ≤ (N_plus + N_minus) * (drawCost + routeCost) + reportCost := by
  intro P drawCost routeCost reportCost
  obtain ⟨_,_,_,hp⟩ := trialRoute_resources (D := M_mem) (W := W)
    c P_H true l0 outAddr rLo rTmp rCmp (List.finRange T_H)
  obtain ⟨_,_,_,hm⟩ := trialRoute_resources (D := M_mem) (W := W)
    c P_H false l0 outAddr rLo rTmp rCmp (List.finRange T_H)
  rw [List.length_finRange] at hp hm
  have hd := sramBuildAndSampleCDF_worstBitOps_le (M_mem := M_mem) (W := W)
    T_H wBase cBase b_term rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp
  obtain ⟨_,hr⟩ := sramTrialReport_cost (D := M_mem) (W := W)
    M cSBase cMBase xPSBase xPMBase xMSBase xMMBase
    rIdx rOne rAddr rCS rCM rXS rXM rPS rPM rAccPS rAccPM rAccMS rAccMM rNS rNM
    rDS rDM rNegS rNegM rZero rCmp B_tied
  simp only [P, trialUnflaggedStructuralProtocol, RealizedProtocol.worstBitOps, add_zero]
  rw [add_mul, add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hd hp))
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hd hm)) hr)

/-- The local-shadow accuracy bound together with a two-column width regression. -/
theorem thm_TRIAL_structural_end_to_end
    {n M w T_H B_tied : ℕ} (hM : 1 ≤ M)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (Q : Fin M → PauliString n) (hwt : ∀ j : Fin M, pauliWeight (Q j) ≤ w)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    let L : ℝ := lamH / ε
    -- (1) Genuine 3-axis single-copy `3^w` local-shadow protocol for all `B_tied` tied rows
    (∃ P_sh : AdaptiveBatchProtocol (QubitVec n) (Fin B_tied → ℝ) 1,
      (∀ τ : P_sh.Transcript,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          55 * (3 : ℝ) ^ w * (max 1 (β * L)) ^ 2 * paperLog ((M : ℝ) / δ)) ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (P_sh.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ b : Fin B_tied,
            |AdaptiveBatchProtocol.transcriptOut τ b -
              ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (Q j))| ≤ ε)) ∧
    -- (2) Concrete `n = 2, M = 2, B_tied = 3` unflagged `2n = 4 < 6 = 2(n+1)` regression
    (∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec 2) (Fin 3 → ℝ) B),
      B ≤ 2 ∧
      (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 4 ∧ prot.transcriptPeakQubits τ < 2 * (2 + 1))) := by
  refine ⟨thm_local_shadow_gradients hM h0 c P_H hlam Q hwt β_mat hβ hβ_row hε hδ0 hδ1, ?_⟩
  rcases regression_TRIAL_unflagged_2n_two_cols_tied with ⟨_, _, B, prot, hB, hq, _⟩
  exact ⟨B, prot, hB, hq⟩

end StructuralTrialLift

/-! ## Section 3: Regression summary (`TABLES`, `TRIAL`, `PATH`, `SWEEP`) -/

section MasterClosure

/-- Regression summary for the four topics. This conjunction covers the crossover interval, trial width, step error and sweep resources. -/
theorem thm_v26_paper_claims_closure :
    -- [TABLES] Crossover verification: `M^{1/6}` and `√M` lie in `[1, L]` whenever `M ≥ 1` and `√M ≤ L`
    (∀ {M L : ℝ}, 1 ≤ M → Real.sqrt M ≤ L →
      (1 ≤ M ^ ((1 : ℝ) / 6) ∧ M ^ ((1 : ℝ) / 6) ≤ L) ∧
      (1 ≤ Real.sqrt M ∧ Real.sqrt M ≤ L)) ∧
    -- [TRIAL] Concrete `n = 2, M = 2, B_tied = 3` check separating unflagged `2n = 4` from `2(n+1) = 6`
    (∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec 2) (Fin 3 → ℝ) B),
      B ≤ 2 ∧
      (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 4 ∧ prot.transcriptPeakQubits τ < 2 * (2 + 1))) ∧
    -- [PATH] Concrete `R = 3` noncommuting `X, Z` non-dyadic (`h θ₁ = 1/9`) step TV check
    ((∀ k m : ℕ, (1 / 3 : ℝ) * (1 / 3) ≠ (k : ℝ) / ((2 ^ m : ℕ) : ℝ)) ∧
     (tvDist (dyadicUnifStepDist 3 (by omega) 8) (finUniformDist 3 (by omega)) < 1 / 64)) ∧
    -- [SWEEP] Concrete same-word-two-gaps (`X₀ I₁` at gaps `0 ≠ 1`) + `StructuralCostModel` check
    (let G_circ : Fin 2 → List (CliffordTGate (2 + 0)) :=
       ![[.H 0, .CNOT 0 1 (by decide)], [.T 0, .H 1]]
     let gap : Fin 2 → Fin 2 := ![0, 1]
     let P_same : PauliString 2 := ![Pauli1.X, Pauli1.I]
     let Q : Fin 2 → PauliString 2 := ![P_same, P_same]
     let sw := singleSweepFlagCircuitWord G_circ gap Q
     22 ≤ sw.length ∧ sw.length ≤ 286 ∧
     (∃ (step : RealizedQuantumStep 6 1) (P : RealizedProtocol 6 1 4 4 8),
       step.stepGateCount = sw.length ∧
       step.stepLiveQubits = sweepTotalQubits 2 2 0 ∧
       P.worstGates = sw.length ∧
       P.worstPeakQubits = sweepTotalQubits 2 2 0)) := by
  refine ⟨fun {M L} hM hL => ?_, ?_, ?_, ?_⟩
  · have hsq1 : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
    have hL1 : 1 ≤ L := hsq1.trans hL
    have hc := table5_crossover_in_allowed_interval hM hL1
    exact ⟨⟨hc.1.1, hc.1.2.trans hL⟩, ⟨hsq1, hL⟩⟩
  · rcases regression_TRIAL_unflagged_2n_two_cols_tied with ⟨_, _, B, prot, hB, hq, _⟩
    exact ⟨B, prot, hB, hq⟩
  · rcases regression_PATH_R3_XZ_nondyadic with ⟨hnd, _, _, htv⟩
    exact ⟨fun k m => by simpa using hnd k m, htv⟩
  · rcases regression_SWEEP_same_word_two_gaps with ⟨_, _, _, ⟨h22, h286⟩, step, P, h1, h2, h3, h4, _⟩
    exact ⟨h22, h286, step, P, h1, h2, h3, h4⟩

end MasterClosure

end

end WUP.ADAPTGradients
