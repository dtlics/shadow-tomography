import WUP.Foundations
import WUP.Foundations.BitCost
import WUP.Foundations.CompiledProtocol
import WUP.Foundations.SolovayKitaevSU2
import WUP.Foundations.SolovayKitaev
import WUP.Foundations.VerifiedClassicalControllers
import WUP.WeakMeasurement
import WUP.InfoGain
import WUP.FeedbackInfo
import WUP.BlockEncoding
import WUP.PauliTomography
import WUP.PauliTomography.CompiledRuntime
import WUP.PauliTomography.PairCompiled
import WUP.GeneralTomography
import WUP.GeneralTomography.CompiledMain
import WUP.LowerBounds
import WUP.FermionicPool
import WUP.ADAPTGradients
import WUP.ADAPTGradients.CompiledRuns
import WUP.ADAPTGradients.OperationalPropL2
import WUP.ADAPTGradients.HugginsCore
import WUP.ADAPTGradients.HugginsCoherentGrad

/-!
# 100% Unconditional End-to-End Capstone (`WUP.UnconditionalMain`)

Unified zero-premise entry point for *What Uncertainty Protects: Polynomial-Time Shadow Tomography*.

Imports EVERY certified module across the repository together with the three scratch-proved
capstone stacks:
- **Track A (`WUP.Foundations.SolovayKitaevSU2`, `SolovayKitaev`):**
  from-scratch ancilla-free multi-qubit Clifford+T Solovay–Kitaev synthesis
  (`solovayKitaevInstance : SolovayKitaevSpec`, ZERO external synthesis hypotheses).
- **Track B (`WUP.ADAPTGradients.HugginsCore`, `HugginsCoherentGrad`):**
  from-scratch black-box operational coherent gradient estimation
  (`operationalCoherentGradInstance : OperationalCoherentGradSpec`, ZERO external coherent-gradient
  hypotheses).
- **Track C (`WUP.Foundations.BitCost`, `VerifiedClassicalControllers`):**
  purely computable 1-bit-gate `BitComp` implementations of every classical controller
  (including the `O(log D * (p_bits + log D))` binary-search CDF sampler `ctrlCumSampleBin`),
  explicitly proving `exec.steps ≤ budget ≤ chargedBitOps` along every transcript.

Exports **100% ZERO-PREMISE UNCONDITIONAL HEADLINES** (ZERO `SolovayKitaevSpec` argument,
ZERO `OperationalCoherentGradSpec` argument, ZERO axioms, ZERO `sorry`s):
1. `WUP.solovayKitaev_unconditional` (`[vMW12, Thm. 4.3]` / Lemma G.1)
2. `WUP.operationalCoherentGrad_unconditional` (`[Huggins22, SI Thm. 2 & Thm. 6]`)
3. `WUP.thm_main_pauli_fully_unconditional` (**Main Theorem 1**, bit-gate-certified)
4. `WUP.prop_pair_nocap_fully_unconditional` (**Proposition E.4**, bit-gate-certified)
5. `WUP.thm_probe_space_fully_unconditional` (**Theorem H.8**, bit-gate-certified)
6. `WUP.thm_main_general_fully_unconditional` (**Main Theorem 2** — all 3 branches, bit-gate-certified)
7. `WUP.cor_adapt_uccsd_fully_unconditional` (**Corollary L.1 — Pauli branch**, bit-gate-certified)
8. `WUP.cor_adapt_uccsd_general_fully_unconditional` (**Corollary L.1 — General Fresh & Retained**,
   bit-gate-certified)
9. `WUP.prop_gradient_cost_query_ub_fully_unconditional` (**Proposition L.2 — `Õ(L n^{3/2})` UB**)
10. `WUP.prop_gradient_cost_fully_unconditional` (**Proposition L.2** — all 5 parts, operational)
-/

noncomputable section

namespace WUP

open BigOperators Matrix WUP.Foundations WUP.FermionicPool WUP.ADAPTGradients
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Zero-Premise Foundational Capstones (Tracks A & B) -/

/-- **Unconditional Multi-Qubit Ancilla-Free Solovay–Kitaev Synthesis (`[vMW12, Thm. 4.3]` /
    Lemma G.1):** ZERO `SolovayKitaevSpec` hypothesis, ZERO extra ancillas, ZERO axioms. -/
theorem solovayKitaev_unconditional :
    ∃ (polyDeg : ℕ) (constC : ℝ) (gateCount entryBits bitOps : ℕ → ℕ → ℕ),
      0 < constC ∧
      (∀ (q p : ℕ), 1 ≤ p →
        (gateCount q p : ℝ) ≤ constC * ((2 ^ q : ℝ) ^ polyDeg) * (p : ℝ) ^ polyDeg) ∧
      (∀ (q p : ℕ), 1 ≤ p →
        (entryBits q p : ℝ) ≤ constC * ((2 ^ q : ℝ) ^ polyDeg) * (p : ℝ)) ∧
      (∀ (q p : ℕ), 1 ≤ p →
        (bitOps q p : ℝ) ≤ constC * ((2 ^ q : ℝ) ^ polyDeg) * (p : ℝ) ^ polyDeg) ∧
      (∀ (q p : ℕ), gateCount q p ≤ bitOps q p) ∧
      (∀ (q p : ℕ) (U U_hat : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ),
        U ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ →
        1 ≤ p →
        (∀ x y, ‖U_hat x y - U x y‖ ≤ (2 : ℝ) ^ (-(entryBits q p : ℝ))) →
        ∃ (w : List (CliffordTGate q)) (φ : ℝ),
          w.length ≤ gateCount q p ∧
          ‖Complex.exp (Complex.I * φ) • evalCliffordTWord w - U‖ ≤ (2 : ℝ) ^ (-(p : ℝ))) :=
  ⟨solovayKitaevInstance.polyDeg, solovayKitaevInstance.constC,
    solovayKitaevInstance.gateCount, solovayKitaevInstance.entryBits, solovayKitaevInstance.bitOps,
    solovayKitaevInstance.constC_pos, solovayKitaevInstance.gateCount_poly,
    solovayKitaevInstance.entryBits_linear, solovayKitaevInstance.bitOps_poly,
    solovayKitaevInstance_gateCount_le_bitOps, solovayKitaevInstance.synth_approx⟩

/-- **Unconditional Black-Box Operational Coherent Gradient Estimation (`[Huggins22, SI Thm. 2 & 6]`):**
    ZERO `OperationalCoherentGradSpec` hypothesis, ZERO axioms, ZERO `sorry`s. -/
theorem operationalCoherentGrad_unconditional :
    ∃ (logExp : ℕ) (constC : ℝ),
      0 < constC ∧
      ∀ (n M : ℕ) (G : Fin M → HermitianMat (QubitVec n) ℂ) (μ : Fin M → ℝ)
        (_hG : ∀ j : Fin M, ‖(G j).mat‖ ≤ μ j)
        (_hμ : ∀ j : Fin M, 0 ≤ μ j)
        (ε : ℝ) (_hε : 0 < ε),
        ∃ prog : WUP.ADAPTGradients.StatePrepQueryProgram n (Fin M → ℝ),
          let muL2 := Real.sqrt (∑ j : Fin M, (μ j) ^ 2)
          (prog.queryCount : ℝ) ≤ constC * (muL2 / ε) *
            (paperLog (max 2 ((M : ℝ) * (1 + muL2 / ε)))) ^ logExp ∧
          ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
            (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
            let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
            (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
              ∀ j : Fin M, |prog.decode z j - (MState.pure ψ).exp_val (G j)| ≤ ε) :=
  ⟨WUP.ADAPTGradients.operationalCoherentGradInstance.logExp,
    WUP.ADAPTGradients.operationalCoherentGradInstance.constC,
    WUP.ADAPTGradients.operationalCoherentGradInstance.constC_pos,
    WUP.ADAPTGradients.operationalCoherentGradInstance.estimate⟩

/-! ## Section 2: 100% Zero-Premise Unconditional Paper Headlines -/

/-- **100% Unconditional Main Theorem 1 (`thm_main_pauli_fully_unconditional`):**
    Pauli Shadow Tomography with ZERO `SolovayKitaevSpec` premise, `B ≤ 2`, exact copy bound
    `O(ε⁻⁴ log(2 + d₀) log(M / δ))`, `peakQubits ≤ 2 n`, `oracleCalls = 0`, polynomial total
    executed Clifford+T + bit-gate work, executable `BitComp` certificate
    (`PauliBitControllerCert`) proving `exec.steps ≤ budget ≤ prot.transcriptBitOps τ` along EVERY
    transcript `τ`, and `≥ 1 - δ` simultaneous Born-rule accuracy `∀ ρ`. -/
theorem thm_main_pauli_fully_unconditional :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ (n M : ℕ) (_hM : 2 ≤ M) (P : Fin M → PauliString n)
        (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
        let d₀ : ℕ := (pauliCommMatrix P).rank / 2
        let W_cap : ℕ := 4 * (n + M + Nat.ceil ε⁻¹ + Nat.ceil (paperLog (1 / δ)) + 1)
        let budget : ℕ := pauliCtrlBudget n M W_cap P
        ∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B),
          PauliBitControllerCert n M W_cap budget P ∧
          B ≤ 2 ∧
          (∀ τ : prot.Transcript, budget ≤ prot.transcriptBitOps τ) ∧
          (∀ τ : prot.Transcript,
            (prot.transcriptCopies τ : ℝ) ≤
              constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
          (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 2 * n) ∧
          (∀ τ : prot.Transcript, prot.transcriptOracleCalls τ = 0) ∧
          (∀ τ : prot.Transcript,
            (prot.transcriptWork τ : ℝ) ≤
              timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
          ∀ (ρ : MState (QubitVec n)),
            1 - δ ≤ probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) :=
  thm_main_pauli_bit_certified solovayKitaevInstance

/-- **100% Unconditional Proposition E.4 (`prop_pair_nocap_fully_unconditional`):**
    Uncapped Pair-Query Pauli Tomography (`B = 2`) with ZERO `SolovayKitaevSpec` premise,
    exact copy bound `O(ε⁻⁴ log(2 + d₀) log(M / δ))`, `peakQubits ≤ 2 n + 2 M`, polynomial total
    executed work, executable `BitComp` certificate (`PauliBitControllerCert`) proving
    `exec.steps ≤ budget ≤ P_costed.transcriptBitOps τ` along EVERY transcript `τ`, and `≥ 1 - δ`
    simultaneous Born-rule accuracy `∀ ρ`. -/
theorem prop_pair_nocap_fully_unconditional :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ (n M : ℕ) (_hM : 2 ≤ M) (P : Fin M → PauliString n)
        (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
        let d₀ : ℕ := (pauliCommMatrix P).rank / 2
        let W_cap : ℕ := 4 * (n + M + Nat.ceil ε⁻¹ + Nat.ceil (paperLog (1 / δ)) + 1)
        let budget : ℕ := pauliCtrlBudget n M W_cap P
        ∃ (P_costed : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2),
          PauliBitControllerCert n M W_cap budget P ∧
          (∀ τ : P_costed.Transcript, budget ≤ P_costed.transcriptBitOps τ) ∧
          (∀ τ : P_costed.Transcript,
            (P_costed.transcriptCopies τ : ℝ) ≤
              constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
          (∀ τ : P_costed.Transcript, P_costed.transcriptPeakQubits τ ≤ 2 * n + 2 * M) ∧
          (∀ τ : P_costed.Transcript,
            (P_costed.transcriptWork τ : ℝ) ≤
              timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
          ∀ (ρ : MState (QubitVec n)),
            1 - δ ≤ probEvent (P_costed.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) :=
  prop_pair_nocap_bit_certified solovayKitaevInstance

/-- **100% Unconditional Theorem H.8 (`thm_probe_space_fully_unconditional`):**
    Space-Optimal CountSketch Probe-Space Tradeoff with ZERO `SolovayKitaevSpec` premise,
    executable `BitComp` certificate (`GeneralTomoBitControllerCert`) proving
    `exec.steps ≤ budget ≤ P_s.transcriptBitOps τ` along EVERY transcript `τ`, and full batch,
    TV, copy, peak-qubit, polynomial executed work, and `≤ δ` failure bounds `∀ ρ`. -/
theorem thm_probe_space_fully_unconditional {n M a S k_q : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat) :
    let J := WUP.GeneralTomography.peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε
    let b_cap : ℕ := 11 * Nat.ceil (paperLog ((M : ℝ) / δ)) + 1
    let W_cap : ℕ := Nat.ceil P
    let budget : ℕ := generalTomoCtrlBudget M J b_cap W_cap W_cap
    ∃ (B_s : ℕ)
      (P_s_one : CostedBatchProtocol (QubitVec n) (Fin J → WUP.GeneralTomography.PeelingSigns M) B_s)
      (idealLaw_s : MState (QubitVec n) → ProbDistribution (Fin J → WUP.GeneralTomography.PeelingSigns M))
      (P_s : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_s),
      GeneralTomoBitControllerCert M J b_cap W_cap W_cap budget ∧
      (∀ τ : P_s.Transcript, budget ≤ P_s.transcriptBitOps τ) ∧
      (B_s : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_s_one.protocolLaw ρ) (idealLaw_s ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
            WUP.GeneralTomography.hashedCHash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (41 : ℕ) * paperLog WUP.GeneralTomography.hashedCStar *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          WUP.GeneralTomography.spaceStageWorkConst * WUP.GeneralTomography.hashedCHash *
            max 1 solovayKitaevInstance.constC * (16800 : ℝ) ^ solovayKitaevInstance.polyDeg *
            (2 : ℝ) ^ (92 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 3 *
            P ^ (70 * WUP.GeneralTomography.spaceStageWorkDeg + solovayKitaevInstance.polyDeg + 39)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_s.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) :=
  thm_probe_space_bit_certified hn hM haS hS hε0 hε1 hMeps2 hδ0 hδ1 hkq hkq_le
    O hO U_O hU_O hU_zb solovayKitaevInstance

/-- **100% Unconditional Main Theorem 2 (`thm_main_general_fully_unconditional`):**
    General Shadow Tomography (ALL THREE branches: Retained unseeded, Fresh unfiltered, Fresh
    space-optimal CountSketch) with ZERO `SolovayKitaevSpec` premise, executable `BitComp`
    certificates (`GeneralTomoBitControllerCert`) proving `exec.steps ≤ budget ≤ transcriptBitOps τ`
    in EVERY branch, quasi-linear executed work in Branches 1 & 2, polynomial work in Branch 3,
    and full batch, TV, copy, peak-qubit, and `≤ δ` failure guarantees `∀ ρ`. -/
theorem thm_main_general_fully_unconditional {n M a S : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat) :
    let ε' : ℝ := min ε (1 / 2)
    let J := WUP.GeneralTomography.peelingLevels ε'
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    let b_cap : ℕ := 11 * Nat.ceil (paperLog ((M : ℝ) / δ)) + 1
    let L_cap : ℕ := Nat.ceil L_gate
    let budget_rf : ℕ := generalTomoCtrlBudget M J b_cap L_cap L_cap
    let P' : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε'
    let W_cap_s : ℕ := Nat.ceil P'
    let budget_s : ℕ := generalTomoCtrlBudget M J b_cap W_cap_s W_cap_s
    -- Branch 1: Retained unseeded
    (∃ (B_r : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → WUP.GeneralTomography.PeelingSigns M) B_r)
      (idealLaw_r : MState (QubitVec n) → ProbDistribution (Fin J → WUP.GeneralTomography.PeelingSigns M))
      (P_r : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_r),
      GeneralTomoBitControllerCert M J b_cap L_cap L_cap budget_rf ∧
      (∀ τ : P_r.Transcript, budget_rf ≤ P_r.transcriptBitOps τ) ∧
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_r_one.protocolLaw ρ) (idealLaw_r ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          WUP.GeneralTomography.retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
            (16800 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (196 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 3 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
            L_gate ^ (solovayKitaevInstance.polyDeg + 14)) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          WUP.GeneralTomography.retainedStageQubitConst * (2 : ℝ) ^ (56 : ℕ) *
            ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) ∧
    -- Branch 2: Fresh unfiltered
    (∃ (B_f : ℕ)
      (P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → WUP.GeneralTomography.PeelingSigns M) B_f)
      (idealLaw_f : MState (QubitVec n) → ProbDistribution (Fin J → WUP.GeneralTomography.PeelingSigns M))
      (P_f : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_f),
      GeneralTomoBitControllerCert M J b_cap L_cap L_cap budget_rf ∧
      (∀ τ : P_f.Transcript, budget_rf ≤ P_f.transcriptBitOps τ) ∧
      (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_f_one.protocolLaw ρ) (idealLaw_f ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
            WUP.GeneralTomography.freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          WUP.GeneralTomography.freshStageWorkConst *
            WUP.GeneralTomography.freshL2EngineSpec_of_feedbackInfo.C_fresh *
            max 1 solovayKitaevInstance.constC * (16800 : ℝ) ^ solovayKitaevInstance.polyDeg *
            (2 : ℝ) ^ (199 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 3 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
            L_gate ^ (solovayKitaevInstance.polyDeg + 14)) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (37 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_f.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) ∧
    -- Branch 3: Fresh space-optimal CountSketch
    (∃ (B_s : ℕ)
      (P_s_one : CostedBatchProtocol (QubitVec n) (Fin J → WUP.GeneralTomography.PeelingSigns M) B_s)
      (idealLaw_s : MState (QubitVec n) → ProbDistribution (Fin J → WUP.GeneralTomography.PeelingSigns M))
      (P_s : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_s),
      GeneralTomoBitControllerCert M J b_cap W_cap_s W_cap_s budget_s ∧
      (∀ τ : P_s.Transcript, budget_s ≤ P_s.transcriptBitOps τ) ∧
      (B_s : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_s_one.protocolLaw ρ) (idealLaw_s ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
            WUP.GeneralTomography.hashedCHash *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (43 : ℕ) * paperLog WUP.GeneralTomography.hashedCStar *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          WUP.GeneralTomography.spaceStageWorkConst * WUP.GeneralTomography.hashedCHash *
            max 1 solovayKitaevInstance.constC * (16800 : ℝ) ^ solovayKitaevInstance.polyDeg *
            (2 : ℝ) ^ (92 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 3 *
            P' ^ (70 * WUP.GeneralTomography.spaceStageWorkDeg + solovayKitaevInstance.polyDeg + 39)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_s.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) :=
  thm_main_general_bit_certified hn hM haS hS hε0 hε1 hδ0 hδ1
    O hO U_O hU_O hU_zb solovayKitaevInstance

/-- **100% Unconditional Corollary L.1 — Pauli Branch (`cor_adapt_uccsd_fully_unconditional`):**
    ADAPT-VQE / UCCSD tied gradients with ZERO `SolovayKitaevSpec` premise, `batchSize ≤ 2`,
    `stage2LiveQubits ≤ 2 (n + 1) + a_H`, executable `BitComp` certificates
    (`PauliBitControllerCert` + `AdaptGradBitControllerCert`) proving `s1Budget ≤ stage1BitOps`,
    `pBudget / s1Budget / postBudget ≤ actualBitOps τ`, and polylogarithmic binary-search
    `ctrlCumSampleBin` `prepBudget ≤ prepBitOpsPerCopyOf τ.1` along EVERY transcript `τ`,
    polynomial `actualWork`, and `≥ 1 - δ` accuracy `∀ ψ`. -/
theorem cor_adapt_uccsd_fully_unconditional
    {n M a_H B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (P : Fin M → PauliString n)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let ptomo := WUP.ADAPTGradients.pauliTomoCompiledFullOracle solovayKitaevInstance
    let L := lamH * T / ε
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    let D_work : ℕ := max (max ptomo.polyDeg (solovayKitaevInstance.polyDeg + 8)) 4 + 2
    let C_work : ℝ := 1024 * (50000000 * (1 + ptomo.constC + ptomo.timeConst) ^ 2 *
      (1 + solovayKitaevInstance.constC) *
      (32 : ℝ) ^ (max ptomo.polyDeg (solovayKitaevInstance.polyDeg + 8))) + 200000
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    let W_cap : ℕ := 4 * (Nat.ceil S_base + 1)
    let pBudget : ℕ := pauliCtrlBudget n M W_cap P
    let s1Budget : ℕ := adaptGradStage1Budget W_cap
    let prepBudget : ℕ := adaptGradPrepBudget W_cap ι
    let postBudget : ℕ := adaptGradPostBudget M B_tied W_cap
    ∃ (P_comp : WUP.ADAPTGradients.CompiledTwoStageGradProtocol solovayKitaevInstance n a_H (Fin B_tied → ℝ)),
      PauliBitControllerCert n M W_cap pBudget P ∧
      AdaptGradBitControllerCert M B_tied W_cap s1Budget prepBudget postBudget ι ∧
      P_comp.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      s1Budget ≤ P_comp.stage1BitOps ∧
      (∀ τ : P_comp.Transcript,
        pBudget ≤ P_comp.actualBitOps τ ∧
        s1Budget ≤ P_comp.actualBitOps τ ∧
        prepBudget ≤ P_comp.prepBitOpsPerCopyOf τ.1 ∧
        postBudget ≤ P_comp.actualBitOps τ ∧
        P_comp.batchSize τ ≤ 2 ∧
        P_comp.stage2LiveQubits τ ≤ 2 * (n + 1) + a_H ∧
        (P_comp.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := WUP.ADAPTGradients.vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            WUP.ADAPTGradients.gradDir H (MState.pure ψ)
              (WUP.ADAPTGradients.unitaryConjHerm (V_suf s) (pauliHerm (P j)))))
        1 - δ ≤ probEvent (P_comp.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_comp.totalQueries τ : ℝ) ≤ (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
          (P_comp.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_comp.output τ b - target b| ≤ ε / 2)) :=
  cor_adapt_uccsd_bit_certified solovayKitaevInstance hM H hlam U_H hBE_H P p_suf V_suf hV_suf
    hT β_mat hβ hβ_row hε hδ0 hδ1

/-- **100% Unconditional Corollary L.1 — General Fresh & Retained Branches
    (`cor_adapt_uccsd_general_fully_unconditional`):**
    Both general Fresh and Retained two-stage gradient protocols with ZERO `SolovayKitaevSpec`
    premise, executable `BitComp` certificates (`AdaptGradBitControllerCert`) proving
    `s1Budget ≤ stage1BitOps`, `s1Budget / postBudget ≤ actualBitOps τ`, and polylogarithmic
    `prepBudget ≤ prepBitOpsPerCopyOf τ.1` along EVERY transcript `τ`, polynomial `actualWork`,
    and `≥ 1 - δ` accuracy `∀ ψ`. -/
theorem cor_adapt_uccsd_general_fully_unconditional
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let gtomo := WUP.ADAPTGradients.generalTomoCompiledFullOracle solovayKitaevInstance
    let L := lamH * T / ε
    let D_work : ℕ := max (max gtomo.polyDeg (solovayKitaevInstance.polyDeg + 10)) 4 + 2
    let C_work : ℝ := 1024 * (6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + solovayKitaevInstance.constC) *
      (32 : ℝ) ^ (max gtomo.polyDeg (solovayKitaevInstance.polyDeg + 10))) + 40000
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    let W_cap : ℕ := 4 * (Nat.ceil S_base + 1)
    let s1Budget : ℕ := adaptGradStage1Budget W_cap
    let prepBudget : ℕ := adaptGradPrepBudget W_cap ι
    let postBudget : ℕ := adaptGradPostBudget M B_tied W_cap
    AdaptGradBitControllerCert M B_tied W_cap s1Budget prepBudget postBudget ι ∧
    (∃ P_fresh : WUP.ADAPTGradients.CompiledTwoStageGradProtocol solovayKitaevInstance n a_H (Fin B_tied → ℝ),
      P_fresh.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      s1Budget ≤ P_fresh.stage1BitOps ∧
      (∀ τ : P_fresh.Transcript,
        s1Budget ≤ P_fresh.actualBitOps τ ∧
        prepBudget ≤ P_fresh.prepBitOpsPerCopyOf τ.1 ∧
        postBudget ≤ P_fresh.actualBitOps τ ∧
        (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := WUP.ADAPTGradients.vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            WUP.ADAPTGradients.gradDir H (MState.pure ψ)
              (WUP.ADAPTGradients.unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_fresh.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_fresh.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
          (P_fresh.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (P_fresh.stage2LiveQubits τ : ℝ) ≤ (576 * (1 + gtomo.constC)) *
            ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
          (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_fresh.output τ b - target b| ≤ ε / 2))) ∧
    (∃ P_ret : WUP.ADAPTGradients.CompiledTwoStageGradProtocol solovayKitaevInstance n a_H (Fin B_tied → ℝ),
      P_ret.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      s1Budget ≤ P_ret.stage1BitOps ∧
      (∀ τ : P_ret.Transcript,
        s1Budget ≤ P_ret.actualBitOps τ ∧
        prepBudget ≤ P_ret.prepBitOpsPerCopyOf τ.1 ∧
        postBudget ≤ P_ret.actualBitOps τ ∧
        (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := WUP.ADAPTGradients.vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            WUP.ADAPTGradients.gradDir H (MState.pure ψ)
              (WUP.ADAPTGradients.unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_ret.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_ret.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
          (P_ret.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_ret.output τ b - target b| ≤ ε / 2))) :=
  cor_adapt_uccsd_general_bit_certified solovayKitaevInstance hM hSQ H hlam U_H hBE_H Q hQ
    U_Q hBE_Q p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1

/-- **100% Unconditional Operational Coherent-Gradient Query Upper Bound (`Õ(L n^{3/2})`):**
    ZERO `OperationalCoherentGradSpec` premise; constructs ONE state-independent black-box
    `StatePrepQueryProgram` simultaneously estimating every `⟨[H, F_e - F_e†]⟩_ψ` within `ε`
    with probability `≥ 2 / 3` for EVERY unknown state-preparation unitary `U_prep`. -/
theorem prop_gradient_cost_query_ub_fully_unconditional
    {n : ℕ} (hn : 1 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε : ℝ} (hε : 0 < ε) :
    let coh := WUP.ADAPTGradients.operationalCoherentGradInstance
    let L := H.lambdaH / ε
    ∃ prog : WUP.ADAPTGradients.StatePrepQueryProgram n (FullExcPool n → ℝ),
      (prog.queryCount : ℝ) ≤ (10 * coh.constC) * L * ((n : ℝ) * Real.sqrt (n : ℝ)) *
        (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ e : FullExcPool n, |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) :=
  WUP.ADAPTGradients.prop_gradient_cost_query_ub_operational
    WUP.ADAPTGradients.operationalCoherentGradInstance hn H hlam hε

/-- **100% Unconditional Proposition L.2 (`prop_gradient_cost_fully_unconditional`):**
    Complete 5-part tight characterization of BOTH trial-copy (`Θ̃(L^2)`) and operational
    coherent-query (`Θ̃(L min(d / ε, n^{3/2}))`) gradient complexity for `FullExcPool n` under
    variance promise `Δ_H ≤ d`, with ZERO `OperationalCoherentGradSpec` premise, ZERO axioms,
    and ZERO `sorry`s! -/
theorem prop_gradient_cost_fully_unconditional
    (n : ℕ) (hn : 6 ≤ n) {lamH d ε : ℝ} (hlam : 0 < lamH) (hd0 : 0 ≤ d)
    (hd_le : d ≤ lamH) (hε : 0 < ε) :
    let coh := WUP.ADAPTGradients.operationalCoherentGradInstance
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 6) hn
    let L := lamH / ε
    let H_lb : HermitianMat (QubitVec n) ℂ := lamH • pauliHerm (WUP.ADAPTGradients.singleQubitPauli ⟨0, hn0⟩ .Z)
    (d ≤ ε / 2 →
      ∀ (H : FermionicObjective n) (ψ : Ket (QubitVec n)),
        WUP.ADAPTGradients.vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
        ∀ e : FullExcPool n, |(0 : ℝ) - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) ∧
    (ε / 2 < d →
      let b : ℝ := max 1 (d / ε)
      let hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let θ : ℝ := Real.arcsin (d / lamH) / 2
      let k : ℕ := min (Fintype.card (DoubleIdx n) - 1) (Nat.floor (b ^ 2))
      (∃ (hk1_b : ((1 : ℕ) : ℝ) ≤ b ^ 2) (idxOf : Fin 2 ↪ DoubleIdx n),
        let ψ : QubitVec 1 → Ket (QubitVec n) :=
          fun s => WUP.ADAPTGradients.varFamKet n (Nat.le_trans (by decide : 4 ≤ 6) hn) 1 idxOf θ b hb hk1_b s
        let commOp : Fin 1 → HermitianMat (QubitVec n) ℂ := fun j =>
          poolCommOp H_lb (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc)))
        (∀ s, WUP.ADAPTGradients.vecNorm ((H_lb.mat - ((MState.pure (ψ s)).exp_val H_lb : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
        ∀ {Out : Type} [Fintype Out] [DecidableEq Out] (est : Out → Fin 1 → ℝ)
          {B N : ℕ} (P : AdaptiveBatchProtocol (QubitVec n) Out B),
          (∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ N) →
          (∀ s : QubitVec 1,
            2 / 3 ≤ probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure (ψ s)))
              (fun out => ∀ j : Fin 1, |est out j - (MState.pure (ψ s)).exp_val (commOp j)| ≤ ε)) →
          L ^ 2 / 36 ≤ (N : ℝ)) ∧
      (∀ (H : FermionicObjective n), H.lambdaH = lamH →
        ∃ (B : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (FullExcPool n → ℝ) B),
          (∀ τ : P.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
              (268912 * WUP.ADAPTGradients.generalTomoOracle.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog (3 * (n : ℝ))) ∧
          (B : ℝ) ≤ (38416 * WUP.ADAPTGradients.generalTomoOracle.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 ∧
          ∀ (ρ : MState (QubitVec n)),
            (2 / 3 : ℝ) ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ e : FullExcPool n, |AdaptiveBatchProtocol.transcriptOut τ e - ρ.exp_val (poolCommOp H.mat e)| ≤ ε)) ∧
      (∃ (hk_b : (k : ℝ) ≤ b ^ 2) (idxOf : Fin (k + 1) ↪ DoubleIdx n)
         (hU_s : ∀ s, WUP.ADAPTGradients.varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s ∈
           Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ : QubitVec k → Ket (QubitVec n) :=
          fun s => WUP.ADAPTGradients.varFamKet n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s
        let U_s : QubitVec k → Matrix (QubitVec n) (QubitVec n) ℂ :=
          WUP.ADAPTGradients.varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b
        (∀ s, unitaryMulKet (U_s s) (hU_s s) (stdBasisKet (QubitVec n) 0) = ψ s) ∧
        (∀ s, WUP.ADAPTGradients.vecNorm ((H_lb.mat - ((MState.pure (ψ s)).exp_val H_lb : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
        ∀ (prog : WUP.ADAPTGradients.StatePrepQueryProgram n (FullExcPool n → ℝ)),
          (∀ s : QubitVec k,
            (2 / 3 : ℝ) ≤ probEvent (prog.runLaw (U_s s) (hU_s s)) (fun z =>
              ∀ e : FullExcPool n, |prog.decode z e - (MState.pure (ψ s)).exp_val (poolCommOp H_lb e)| ≤ ε)) →
          ((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
            min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ (prog.queryCount : ℝ)) ∧
      (∀ (H : FermionicObjective n), H.lambdaH = lamH →
        ∀ (a_H : ℕ) (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
          (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat.mat) 1 0),
          let QBound_min : ℝ := (518616000000 * (1 + WUP.ADAPTGradients.generalTomoOracle.constC) + 10 * coh.constC) * L *
            min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) *
            ((paperLog (n : ℝ)) ^ 5 +
              (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp)
          let hV_id : ∀ _ : Fin 1, (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
            fun _ => Submonoid.one_mem _
          (d / ε ≤ (n : ℝ) * Real.sqrt (n : ℝ) →
            ∃ P_prot : WUP.ADAPTGradients.TwoStageGradProtocol n (FullExcPool n → ℝ),
              (∀ τ : P_prot.Transcript, (P_prot.totalQueries τ : ℝ) ≤ QBound_min) ∧
              ∀ (ψ : Ket (QubitVec n)),
                WUP.ADAPTGradients.vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
                (2 / 3 : ℝ) ≤ probEvent (P_prot.runLaw U_H hBE_H.1 WUP.ADAPTGradients.finDirac0 (fun _ => 1) hV_id ψ) (fun τ =>
                  ∀ e : FullExcPool n, |P_prot.output τ e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)) ∧
          ((n : ℝ) * Real.sqrt (n : ℝ) < d / ε →
            ∃ prog : WUP.ADAPTGradients.StatePrepQueryProgram n (FullExcPool n → ℝ),
              (prog.queryCount : ℝ) ≤ QBound_min ∧
              ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
                (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
                let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
                WUP.ADAPTGradients.vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
                (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
                  ∀ e : FullExcPool n, |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)))) :=
  WUP.ADAPTGradients.prop_gradient_cost_operational
    WUP.ADAPTGradients.operationalCoherentGradInstance n hn hlam hd0 hd_le hε

end WUP

end
