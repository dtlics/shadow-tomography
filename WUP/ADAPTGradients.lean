import WUP.GeneralTomography
import WUP.PauliTomography
import WUP.ADAPTGradients.Interior
import WUP.ADAPTGradients.Extensions

/-!
# Appendices J & L Unconditional Umbrella (`WUP.ADAPTGradients`)

Top-level re-export and unconditional assembly of Appendices J & L (`app_gradients.tex`,
`app_interior.tex`, `app_extensions.tex`, and Table 3), wiring Main Theorem 1
(`WUP.PauliTomography.thm_main_pauli_ideal`, `WUP.PauliTomography.thm_main_pauli_compiled`)
and Main Theorem 2 (`WUP.GeneralTomography.thm_general_tomo_oracle_witness`,
`WUP.GeneralTomography.thm_general_tomo_compiled_oracle_witness`) into `WUP.ADAPTGradients.Extensions`
so that every headline theorem is discharged with **ZERO tomography-oracle premises**:

1. **Corollary J.1 (`cor_interior`, `cor:interior`, `app_interior.tex:22`):**
   re-exported directly from `WUP.ADAPTGradients.Interior` (100% unconditional).
2. **Table 3 Large-Batch Upper Bound (`table3_large_batch_ub`):**
   100% unconditional `O(L^2 log^4 n log(n/δ))` trial copies in retained batches `O(L^2 log^4 n)`
   for full fermionic excitation pool gradient estimation.
3. **Corollary L.1 (`cor_adapt_uccsd`, `thm:adapt-uccsd`, `app_extensions.tex:86–260`):**
   100% unconditional residual-amplified gradient estimation for BOTH appended gates (`T = 1`)
   and continuous evolution (`U(θ) = exp(-i T K(θ)) U_ref`) across all three branches
   (Pauli pair-query, general fresh-batch, general retained-batch), plus the common-suffix drivers
   `cor_adapt_uccsd_core_pauli`, `cor_adapt_uccsd_core_general_fresh`,
   `cor_adapt_uccsd_core_general_retained`.
4. **Compiled Corollary L.1 (`cor_adapt_uccsd_compiled`, `cor_adapt_uccsd_compiled_general`):**
   polynomial-time Clifford+T compilation with deterministic worst-case `workOps τ ≤ poly(S_base)`
   and TV synthesis robustness `≤ δ / 4` under `SolovayKitaevSpec` ONLY (zero tomography oracles).
5. **Product-Formula Pauli Path Companion (`cor_product_formula_pauli_queries_uncond`):**
   100% unconditional product-formula differentiation, commutation-rank preservation (`≤ 2 d₀`),
   and pair-query `TwoStageGradProtocol` (`B ≤ 2`, `≤ 2(n+1) + a_H` live qubits).
6. **Proposition L.2 (`prop_gradient_cost`, `prop:gradient-cost`, `app_extensions.tex:125–141, 389–464`):**
   complete tight characterization of copy (`Θ̃(L^2)`) and coherent-query (`Θ̃(L min(d/ε, n^{3/2}))`)
   gradient complexity under variance promise `Δ_H ≤ d`, plus the standalone unconditional
   tomography query upper bound `prop_gradient_cost_query_ub` (zero tomography oracles;
   `prop_gradient_cost` takes only `CoherentGradOracleSpec` for the `d/ε > n^{3/2}` branch).
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.FermionicPool
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## 1. Unconditional Main-Theorem Tomography Witnesses -/

section MainTheoremWitnesses

/-- Unconditional `GeneralTomoOracle` instantiated directly from Main Theorem 2
    (`WUP.GeneralTomography.thm_general_tomo_oracle_witness`). -/
def generalTomoOracle : GeneralTomoOracle where
  constC := WUP.GeneralTomography.generalTomoOracleConst
  constC_pos := WUP.GeneralTomography.generalTomoOracleConst_pos
  estimateRetained := WUP.GeneralTomography.thm_general_tomo_oracle_witness.1
  estimateFresh := WUP.GeneralTomography.thm_general_tomo_oracle_witness.2

/-- Compiled `GeneralTomoCompiledOracle sk` instantiated directly from Main Theorem 2 — Compiled
    (`WUP.GeneralTomography.thm_general_tomo_compiled_oracle_witness sk`). -/
def generalTomoCompiledOracle (sk : SolovayKitaevSpec) : GeneralTomoCompiledOracle sk where
  toGeneralTomoOracle := generalTomoOracle
  polyDeg := WUP.GeneralTomography.generalTomoCompiledPolyDeg sk
  timeConst := WUP.GeneralTomography.generalTomoCompiledTimeConst sk
  timeConst_pos := WUP.GeneralTomography.generalTomoCompiledTimeConst_pos sk
  estimateRetainedCompiled := (WUP.GeneralTomography.thm_general_tomo_compiled_oracle_witness sk).1
  estimateFreshCompiled := (WUP.GeneralTomography.thm_general_tomo_compiled_oracle_witness sk).2

/-- Unconditional `PauliTomoOracle` instantiated directly from Main Theorem 1 — Ideal
    (`WUP.PauliTomography.thm_main_pauli_ideal`). -/
def pauliTomoOracle : PauliTomoOracle where
  constC := Classical.choose WUP.PauliTomography.thm_main_pauli_ideal
  constC_pos := (Classical.choose_spec WUP.PauliTomography.thm_main_pauli_ideal).1
  estimate := (Classical.choose_spec WUP.PauliTomography.thm_main_pauli_ideal).2

/-- Compiled `PauliTomoCompiledOracle sk` instantiated directly from Main Theorem 1 — Compiled
    (`WUP.PauliTomography.thm_main_pauli_compiled sk`), sharing the exact same universal
    copy-bound constant across `estimate` and `estimateCompiled`. -/
def pauliTomoCompiledOracle (sk : SolovayKitaevSpec) : PauliTomoCompiledOracle sk :=
  let h0 := WUP.PauliTomography.thm_main_pauli_compiled sk
  let constC := Classical.choose h0
  let h1 := Classical.choose_spec h0
  let polyDeg := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let timeConst := Classical.choose h2
  let h3 := Classical.choose_spec h2
  { constC := constC
    constC_pos := h3.1
    estimate := fun n M hM P ε δ hε0 hε1 hδ0 hδ1 => by
      obtain ⟨B, liveQubits, _workOps, prot, hcp, hB, hlive, _hwork, hacc⟩ :=
        h3.2.2 n M hM P ε δ hε0 hε1 hδ0 hδ1
      exact ⟨B, liveQubits, prot, hcp, hB, hlive, hacc⟩
    polyDeg := polyDeg
    timeConst := timeConst
    timeConst_pos := h3.2.1
    estimateCompiled := h3.2.2 }

end MainTheoremWitnesses

/-! ## 2. Unconditional Table 3, Corollary L.1, Product-Formula & Proposition L.2 Theorems -/

section UnconditionalHeadlines

/-- **Table 3 Large-Batch Fermionic-Pool Gradient Upper Bound (`table3_large_batch_ub`):**
    100% UNCONDITIONAL (zero tomography oracles). Constructs ONE state-independent
    `AdaptiveBatchProtocol (QubitVec n) (FullExcPool n → ℝ) B` using
    `O(L^2 (paperLog n)^4 paperLog(n / δ))` trial copies in retained batches `O(L^2 (paperLog n)^4)`
    that simultaneously estimates every commutator derivative `⟨[H, F_e - F_e†]⟩_ρ` within `ε`
    with Born-rule probability `≥ 1 - δ` on EVERY unknown `n`-qubit state `ρ`. -/
theorem table3_large_batch_ub
    {n : ℕ} (hn : 2 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL_gt : 1 / 4 < H.lambdaH / ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let L := H.lambdaH / ε
    ∃ (B : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (FullExcPool n → ℝ) B),
      (∀ τ : P.Transcript,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          (268912 * generalTomoOracle.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ)) ∧
      (B : ℝ) ≤ (38416 * generalTomoOracle.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ e : FullExcPool n, |AdaptiveBatchProtocol.transcriptOut τ e - ρ.exp_val (poolCommOp H.mat e)| ≤ ε) :=
  table3_large_batch_ub_of_tomo generalTomoOracle hn H hlam hε hL_gt hδ0 hδ1

/-- **Common-Suffix Residual Amplification — Unconditional Pauli Pair-Query Driver
    (`cor_adapt_uccsd_core_pauli`, `app_extensions.tex:216–239`):**
    100% unconditional (zero tomography oracles). -/
theorem cor_adapt_uccsd_core_pauli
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
    let L := lamH * T / ε
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    ∃ P_prot : TwoStageGradProtocol n (Fin B_tied → ℝ),
      (∀ τ : P_prot.Transcript,
        P_prot.batchSize τ ≤ 2 ∧ P_prot.liveQubits τ ≤ 2 * (n + 1) + a_H) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (pauliHerm (P j)))))
        1 - δ ≤ probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_prot.totalQueries τ : ℝ) ≤ (25500000 * (1 + pauliTomoOracle.constC)) * β ^ 5 * L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
          (∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)) :=
  cor_adapt_uccsd_core_pauli_of_tomo pauliTomoOracle hM H hlam U_H hBE_H P p_suf V_suf hV_suf
    hT β_mat hβ hβ_row hε hδ0 hδ1

/-- **Common-Suffix Residual Amplification — Unconditional General Fresh-Batch Driver
    (`cor_adapt_uccsd_core_general_fresh`, `app_extensions.tex:216–239`):**
    100% unconditional (zero tomography oracles). -/
theorem cor_adapt_uccsd_core_general_fresh
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let L := lamH * T / ε
    ∃ P_prot : TwoStageGradProtocol n (Fin B_tied → ℝ),
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_prot.totalQueries τ : ℝ) ≤ (1500000 * (1 + generalTomoOracle.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
          (P_prot.batchSize τ : ℝ) ≤ (576 * generalTomoOracle.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (P_prot.liveQubits τ : ℝ) ≤ (576 * (1 + generalTomoOracle.constC)) *
            ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
          (∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)) :=
  cor_adapt_uccsd_core_general_fresh_of_tomo generalTomoOracle hM hSQ H hlam U_H hBE_H
    Q hQ U_Q hBE_Q p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1

/-- **Common-Suffix Residual Amplification — Unconditional General Retained-Batch Driver
    (`cor_adapt_uccsd_core_general_retained`, `app_extensions.tex:216–239`):**
    100% unconditional (zero tomography oracles). -/
theorem cor_adapt_uccsd_core_general_retained
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let L := lamH * T / ε
    ∃ P_prot : TwoStageGradProtocol n (Fin B_tied → ℝ),
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_prot.totalQueries τ : ℝ) ≤ (1500000 * (1 + generalTomoOracle.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
          (P_prot.batchSize τ : ℝ) ≤ (576 * generalTomoOracle.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          (∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)) :=
  cor_adapt_uccsd_core_general_retained_of_tomo generalTomoOracle hM hSQ H hlam U_H hBE_H
    Q hQ U_Q hBE_Q p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1

/-- **Corollary L.1 (`cor_adapt_uccsd`, `thm:adapt-uccsd`, `app_extensions.tex:86–260`):**
    100% UNCONDITIONAL (zero tomography oracles, zero `SolovayKitaevSpec`) residual-amplified
    gradient estimation for BOTH:
    1. **Appended gates (`T = 1`, `V_s = I`):** state-independent `TwoStageGradProtocol`s for
       Pauli pair-query, general fresh-batch, and general retained-batch branches;
    2. **Continuous evolution (`U(θ) = exp(-i T K(θ)) U_ref`, `T > 0`, `‖H₀‖ ≤ κ`):**
       exact Duhamel derivative (`HasDerivAt`) + dyadic grid discretization (`bias ≤ ε / 8`)
       for ALL THREE branches (Pauli pair-query, fresh-batch, and retained-batch). -/
theorem cor_adapt_uccsd
    {n M a_H B_tied : ℕ} (hM : 2 ≤ M)
    (H H₀ : HermitianMat (QubitVec n) ℂ) {lamH κ : ℝ} (hlam : 0 < lamH)
    (hκ : 0 ≤ κ) (hH0_norm : ‖H₀.mat‖ ≤ κ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (P : Fin M → PauliString n)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let hU0 : unitaryEvol H₀ T * U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (unitaryEvol_unitary H₀ T) hU_ref
    let L₁ := lamH / ε
    let L := lamH * T / ε
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    let hV_id : ∀ _ : Fin 1, (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      fun _ => Submonoid.one_mem _
    let m_grid : ℕ := Nat.clog 2 (max 1 (Nat.ceil (16 * β * T ^ 2 * lamH * κ / ε)))
    let N_grid : ℕ := 2 ^ m_grid
    let hN_grid : 0 < N_grid := Nat.pos_of_ne_zero (by positivity)
    let V_grid : Fin N_grid → Matrix (QubitVec n) (QubitVec n) ℂ := fun i =>
      unitaryEvol H₀ (T - (i.val : ℝ) * (T / (N_grid : ℝ)))
    let hV_grid : ∀ i : Fin N_grid, V_grid i ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      fun i => unitaryEvol_unitary H₀ _
    ((∃ P_pair : TwoStageGradProtocol n (Fin B_tied → ℝ),
        (∀ τ : P_pair.Transcript, P_pair.batchSize τ ≤ 2 ∧ P_pair.liveQubits τ ≤ 2 * (n + 1) + a_H) ∧
        ∀ (ψ_ref : Ket (QubitVec n)),
          let ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
          let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
          let x₁ := max 1 (Δ / ε)
          let appTarget : Fin B_tied → ℝ := fun b =>
            ∑ j : Fin M, β_mat b j * gradDir H (MState.pure ψ) (pauliHerm (P j))
          1 - δ ≤ probEvent (P_pair.runLaw U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id ψ) (fun τ =>
            (P_pair.totalQueries τ : ℝ) ≤ (25500000 * (1 + pauliTomoOracle.constC)) * β ^ 5 * L₁ * x₁ ^ 3 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
            (∀ b : Fin B_tied, |P_pair.output τ b - appTarget b| ≤ ε))) ∧
     (∃ P_fresh : TwoStageGradProtocol n (Fin B_tied → ℝ),
        ∀ (ψ_ref : Ket (QubitVec n)),
          let ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
          let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
          let x₁ := max 1 (Δ / ε)
          let appTarget : Fin B_tied → ℝ := fun b =>
            ∑ j : Fin M, β_mat b j * gradDir H (MState.pure ψ) (pauliHerm (P j))
          1 - δ ≤ probEvent (P_fresh.runLaw U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id ψ) (fun τ =>
            (P_fresh.totalQueries τ : ℝ) ≤ (1500000 * (1 + generalTomoOracle.constC)) * β ^ 3 * L₁ * x₁ *
              (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
            (P_fresh.batchSize τ : ℝ) ≤ (576 * generalTomoOracle.constC) * β ^ 2 * x₁ ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
            (P_fresh.liveQubits τ : ℝ) ≤ (576 * (1 + generalTomoOracle.constC)) *
              ((a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x₁ ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
            (∀ b : Fin B_tied, |P_fresh.output τ b - appTarget b| ≤ ε))) ∧
     (∃ P_ret : TwoStageGradProtocol n (Fin B_tied → ℝ),
        ∀ (ψ_ref : Ket (QubitVec n)),
          let ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
          let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
          let x₁ := max 1 (Δ / ε)
          let appTarget : Fin B_tied → ℝ := fun b =>
            ∑ j : Fin M, β_mat b j * gradDir H (MState.pure ψ) (pauliHerm (P j))
          1 - δ ≤ probEvent (P_ret.runLaw U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id ψ) (fun τ =>
            (P_ret.totalQueries τ : ℝ) ≤ (1500000 * (1 + generalTomoOracle.constC)) * β ^ 3 * L₁ * x₁ *
              (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
            (P_ret.batchSize τ : ℝ) ≤ (576 * generalTomoOracle.constC) * β ^ 2 * x₁ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
            (∀ b : Fin B_tied, |P_ret.output τ b - appTarget b| ≤ ε)))) ∧
    ((∀ (ψ_ref : Ket (QubitVec n)) (b : Fin B_tied),
        let ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
        let contTarget : ℝ := ∑ j : Fin M, β_mat b j * ∫ s in (0 : ℝ)..T,
          gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (pauliHerm (P j)))
        let Q_b : HermitianMat (QubitVec n) ℂ := ∑ j : Fin M, β_mat b j • pauliHerm (P j)
        let K_b : ℝ → HermitianMat (QubitVec n) ℂ := fun θ => H₀ + (θ / 2 : ℝ) • Q_b
        let U_b : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun θ => unitaryEvol (K_b θ) T * U_ref
        let hU_b : ∀ θ, U_b θ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun θ =>
          Submonoid.mul_mem _ (unitaryEvol_unitary (K_b θ) T) hU_ref
        HasDerivAt (fun θ : ℝ => (unitaryConjState (U_b θ) (hU_b θ) (MState.pure ψ_ref)).exp_val H)
          contTarget 0) ∧
     (∃ P_pair : TwoStageGradProtocol n (Fin B_tied → ℝ),
        (∀ τ : P_pair.Transcript, P_pair.batchSize τ ≤ 2 ∧ P_pair.liveQubits τ ≤ 2 * (n + 1) + a_H) ∧
        ∀ (ψ_ref : Ket (QubitVec n)),
          let ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
          let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
          let x := max 1 (Δ * T / ε)
          let contTarget : Fin B_tied → ℝ := fun b =>
            ∑ j : Fin M, β_mat b j * ∫ s in (0 : ℝ)..T,
              gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (pauliHerm (P j)))
          1 - δ ≤ probEvent (P_pair.runLaw U_H hBE_H.1 (finUniformDist N_grid hN_grid) V_grid hV_grid ψ) (fun τ =>
            (P_pair.totalQueries τ : ℝ) ≤ (25500000 * (1 + pauliTomoOracle.constC)) * β ^ 5 * L * x ^ 3 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
            (∀ b : Fin B_tied, |P_pair.output τ b - contTarget b| ≤ ε))) ∧
     (∃ P_fresh : TwoStageGradProtocol n (Fin B_tied → ℝ),
        ∀ (ψ_ref : Ket (QubitVec n)),
          let ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
          let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
          let x := max 1 (Δ * T / ε)
          let contTarget : Fin B_tied → ℝ := fun b =>
            ∑ j : Fin M, β_mat b j * ∫ s in (0 : ℝ)..T,
              gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (pauliHerm (P j)))
          1 - δ ≤ probEvent (P_fresh.runLaw U_H hBE_H.1 (finUniformDist N_grid hN_grid) V_grid hV_grid ψ) (fun τ =>
            (P_fresh.totalQueries τ : ℝ) ≤ (1500000 * (1 + generalTomoOracle.constC)) * β ^ 3 * L * x *
              (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
            (P_fresh.batchSize τ : ℝ) ≤ (576 * generalTomoOracle.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
            (P_fresh.liveQubits τ : ℝ) ≤ (576 * (1 + generalTomoOracle.constC)) *
              ((a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
            (∀ b : Fin B_tied, |P_fresh.output τ b - contTarget b| ≤ ε))) ∧
     (∃ P_ret : TwoStageGradProtocol n (Fin B_tied → ℝ),
        ∀ (ψ_ref : Ket (QubitVec n)),
          let ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
          let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
          let x := max 1 (Δ * T / ε)
          let contTarget : Fin B_tied → ℝ := fun b =>
            ∑ j : Fin M, β_mat b j * ∫ s in (0 : ℝ)..T,
              gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (pauliHerm (P j)))
          1 - δ ≤ probEvent (P_ret.runLaw U_H hBE_H.1 (finUniformDist N_grid hN_grid) V_grid hV_grid ψ) (fun τ =>
            (P_ret.totalQueries τ : ℝ) ≤ (1500000 * (1 + generalTomoOracle.constC)) * β ^ 3 * L * x *
              (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
            (P_ret.batchSize τ : ℝ) ≤ (576 * generalTomoOracle.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
            (∀ b : Fin B_tied, |P_ret.output τ b - contTarget b| ≤ ε)))) :=
  cor_adapt_uccsd_of_tomo pauliTomoOracle generalTomoOracle hM H H₀ hlam hκ hH0_norm
    U_H hBE_H U_ref hU_ref P hT β_mat hβ hβ_row hε hδ0 hδ1

/-- **Compiled Corollary L.1 — Pauli Pair-Query Branch (`cor_adapt_uccsd_compiled`):**
    Under `SolovayKitaevSpec` ONLY (zero tomography oracles!), constructs ONE state-independent
    `TwoStageGradProtocol` + full worst-case compiled work `workOps τ ≤ poly(S_base)` with
    TV synthesis robustness `≤ δ / 4`. -/
theorem cor_adapt_uccsd_compiled (sk : SolovayKitaevSpec)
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
    let ptomo := pauliTomoCompiledOracle sk
    let L := lamH * T / ε
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    let D_work : ℕ := max ptomo.polyDeg (sk.polyDeg + 8)
    let C_work : ℝ := 20000001 * (1 + ptomo.constC + ptomo.timeConst) *
      (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (M : ℝ) + (1 + β * L) + paperLog (1 / δ)
    ∃ (P_prot : TwoStageGradProtocol n (Fin B_tied → ℝ)) (workOps : P_prot.Transcript → ℕ),
      (∀ τ : P_prot.Transcript,
        P_prot.batchSize τ ≤ 2 ∧
        P_prot.liveQubits τ ≤ 2 * (n + 1) + a_H ∧
        (workOps τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)) (compDist : ProbDistribution P_prot.Transcript),
        tvDist compDist (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) ≤ δ / 4 →
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (pauliHerm (P j)))))
        1 - δ ≤ probEvent compDist (fun τ =>
          (P_prot.totalQueries τ : ℝ) ≤ (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
          (∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)) :=
  cor_adapt_uccsd_compiled_of_tomo sk (pauliTomoCompiledOracle sk) hM H hlam U_H hBE_H P
    p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1

/-- **Compiled Corollary L.1 — General Fresh & Retained Branches (`cor_adapt_uccsd_compiled_general`):**
    Under `SolovayKitaevSpec` ONLY (zero tomography oracles!), constructs state-independent
    `TwoStageGradProtocol`s + full worst-case compiled work `workOps τ ≤ poly(S_base)` with
    TV synthesis robustness `≤ δ / 4` for BOTH the fresh-batch and retained-batch branches. -/
theorem cor_adapt_uccsd_compiled_general (sk : SolovayKitaevSpec)
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let gtomo := generalTomoCompiledOracle sk
    let L := lamH * T / ε
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 3000001 * (1 + gtomo.constC + gtomo.timeConst) *
      (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (1 + β * L) + paperLog (1 / δ)
    (∃ (P_fresh : TwoStageGradProtocol n (Fin B_tied → ℝ)) (workOps : P_fresh.Transcript → ℕ),
      (∀ τ : P_fresh.Transcript, (workOps τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)) (compDist : ProbDistribution P_fresh.Transcript),
        tvDist compDist (P_fresh.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) ≤ δ / 4 →
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent compDist (fun τ =>
          (P_fresh.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
          (P_fresh.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (P_fresh.liveQubits τ : ℝ) ≤ (576 * (1 + gtomo.constC)) *
            ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
          (∀ b : Fin B_tied, |P_fresh.output τ b - target b| ≤ ε / 2))) ∧
    (∃ (P_ret : TwoStageGradProtocol n (Fin B_tied → ℝ)) (workOps : P_ret.Transcript → ℕ),
      (∀ τ : P_ret.Transcript, (workOps τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)) (compDist : ProbDistribution P_ret.Transcript),
        tvDist compDist (P_ret.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) ≤ δ / 4 →
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent compDist (fun τ =>
          (P_ret.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
          (P_ret.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          (∀ b : Fin B_tied, |P_ret.output τ b - target b| ≤ ε / 2))) :=
  cor_adapt_uccsd_compiled_general_of_tomo sk (generalTomoCompiledOracle sk) hM hSQ H hlam U_H hBE_H
    Q hQ U_Q hBE_Q p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1

/-- **Product-Formula Pauli Path Query Companion (`cor_product_formula_pauli_queries_uncond`,
    `app_extensions.tex:278–320`):**
    100% UNCONDITIONAL (zero tomography oracles) companion uniting exact product-formula
    differentiation (`HasDerivAt`), commutation-rank preservation (`≤ 2 d₀` with or without
    the `-Y` flag), and a state-independent pair-query `TwoStageGradProtocol` (`B ≤ 2`,
    `≤ 2(n+1) + a_H` live qubits, `O(L x^3 log(2 + d₀) log(K / δ))` queries). -/
theorem cor_product_formula_pauli_queries_uncond
    {n M K R a_H : ℕ} (hK : 2 ≤ K) (hR : 0 < R)
    (H H₀ : HermitianMat (QubitVec n) ℂ) {lamH T : ℝ} (hlam : 0 < lamH) (hT : 0 < T)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ (T / (R : ℝ)) r ℓ ≤ r i)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (R_list : Fin K → PauliString n)
    (hR_paths : ∀ a : Fin K, ∃ (j : Fin M) (b : Fin (M - 1 - j.val) → Bool),
      R_list a = (pauliPathEval Q θ (T / (R : ℝ)) r j (M - 1 - j.val) (by omega) b).pauli)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let h := T / (R : ℝ)
    let S₀ := unitaryEvol H₀ h * pauliRotProd Q θ h 0 M
    let hU0 : S₀ ^ R * U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
        (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q θ h 0 M)) R) hU_ref
    let L := lamH * T / ε
    let d₀ : ℕ := (pauliCommMatrix Q).rank / 2
    let V_s : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun s =>
      S₀ ^ (R - 1 - s.val) * unitaryEvol H₀ h
    let hV_s_u : ∀ s : Fin R, V_s s ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun s =>
      Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
        (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q θ h 0 M)) _) (unitaryEvol_unitary H₀ h)
    (∀ (ψ_ref : Ket (QubitVec n)) (j : Fin M),
      let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU0 ψ_ref
      let ev := pauliPathEval Q θ h r j (M - 1 - j.val) (by omega)
      ∃ jointDist : ProbDistribution ((Fin (M - 1 - j.val) → Bool) × Bool),
        let S : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t =>
          unitaryEvol H₀ h * pauliRotProd Q (Function.update θ j t) h 0 M
        let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t => S t ^ R * U_ref
        let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun t =>
          Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
            (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q (Function.update θ j t) h 0 M)) R) hU_ref
        HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) (MState.pure ψ_ref)).exp_val H)
          (probExpect jointDist (fun bc =>
            (3 * (if bc.2 then (ev bc.1).sign else -(ev bc.1).sign)) *
              (T * probExpect (finUniformDist R hR) (fun s =>
                gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (pauliHerm (ev bc.1).pauli))))))
          (θ j)) ∧
    ((pauliCommMatrix R_list).rank ≤ (pauliCommMatrix Q).rank ∧
     (pauliCommMatrix (fun a : Fin K => Fin.cons Pauli1.Y (R_list a))).rank ≤ (pauliCommMatrix Q).rank) ∧
    (∃ P_prot : TwoStageGradProtocol n (Fin K → ℝ),
      (∀ τ : P_prot.Transcript, P_prot.batchSize τ ≤ 2 ∧ P_prot.liveQubits τ ≤ 2 * (n + 1) + a_H) ∧
      ∀ (ψ_ref : Ket (QubitVec n)),
        let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU0 ψ_ref
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        1 - δ ≤ probEvent (P_prot.runLaw U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u ψ) (fun τ =>
          (P_prot.totalQueries τ : ℝ) ≤ (6200000000 * (1 + pauliTomoOracle.constC)) * L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((K : ℝ) / δ) ∧
          (∀ a : Fin K, |P_prot.output τ a - 3 * (T * probExpect (finUniformDist R hR) (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (pauliHerm (R_list a)))))| ≤ ε))) :=
  cor_product_formula_pauli_queries pauliTomoOracle hK hR H H₀ hlam hT U_H hBE_H Q θ r
    hr_lo hr_hi hr_prod U_ref hU_ref R_list hR_paths hε hδ0 hδ1

/-- **Unconditional Tomography Query Upper Bound for Proposition L.2 (`prop_gradient_cost_query_ub`):**
    100% UNCONDITIONAL (zero tomography oracles, zero `CoherentGradOracleSpec`). Constructs ONE
    state-independent `TwoStageGradProtocol n (FullExcPool n → ℝ)` with deterministic worst-case
    query count `O(L (d / ε) (paperLog n)^5)` achieving simultaneous `≤ ε` error across the entire
    fermionic excitation pool with Born-rule probability `≥ 2 / 3` on EVERY pure state `ψ` with
    `Δ_H(ψ) ≤ d`. -/
theorem prop_gradient_cost_query_ub
    {n a_H : ℕ} (hn : 2 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((H.lambdaH⁻¹ : ℝ) : ℂ) • H.mat.mat) 1 0)
    {d ε : ℝ} (hε : 0 < ε) (hd_gt : ε / 2 < d) :
    let L := H.lambdaH / ε
    let hV_id : ∀ _ : Fin 1, (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      fun _ => Submonoid.one_mem _
    ∃ P_prot : TwoStageGradProtocol n (FullExcPool n → ℝ),
      (∀ τ : P_prot.Transcript,
        (P_prot.totalQueries τ : ℝ) ≤ (518616000000 * (1 + generalTomoOracle.constC)) * L * (d / ε) * (paperLog (n : ℝ)) ^ 5) ∧
      ∀ (ψ : Ket (QubitVec n)),
        vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
        (2 / 3 : ℝ) ≤ probEvent (P_prot.runLaw U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id ψ) (fun τ =>
          ∀ e : FullExcPool n, |P_prot.output τ e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) :=
  prop_gradient_cost_query_ub_tomo generalTomoOracle hn H hlam U_H hBE_H hε hd_gt

/-- **Proposition L.2 (`prop_gradient_cost`, `prop:gradient-cost`, `app_extensions.tex:125–141, 389–464`):**
    Complete tight characterization of both trial-copy (`Θ̃(L^2)`) and coherent-query
    (`Θ̃(L min(d / ε, n^{3/2}))`) complexity for estimating all signed derivatives of `FullExcPool n`
    under variance promise `Δ_H ≤ d`, with **ZERO tomography-oracle premises** (taking ONLY
    `coh : CoherentGradOracleSpec` for the `d / ε > n^{3/2}` coherent-gradient branch). -/
theorem prop_gradient_cost (coh : CoherentGradOracleSpec)
    (n : ℕ) (hn : 6 ≤ n) {lamH d ε : ℝ} (hlam : 0 < lamH) (hd0 : 0 ≤ d)
    (hd_le : d ≤ lamH) (hε : 0 < ε) :
    let hn0 : 0 < n := by omega
    let L := lamH / ε
    let H_lb : HermitianMat (QubitVec n) ℂ := lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z)
    (d ≤ ε / 2 →
      ∀ (H : FermionicObjective n) (ψ : Ket (QubitVec n)),
        vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
        ∀ e : FullExcPool n, |(0 : ℝ) - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) ∧
    (ε / 2 < d →
      let b : ℝ := max 1 (d / ε)
      let hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let θ : ℝ := Real.arcsin (d / lamH) / 2
      let k : ℕ := min (Fintype.card (DoubleIdx n) - 1) (Nat.floor (b ^ 2))
      (∃ (hk1_b : ((1 : ℕ) : ℝ) ≤ b ^ 2) (idxOf : Fin 2 ↪ DoubleIdx n),
        let ψ : QubitVec 1 → Ket (QubitVec n) := fun s => varFamKet n (by omega) 1 idxOf θ b hb hk1_b s
        let commOp : Fin 1 → HermitianMat (QubitVec n) ℂ := fun j =>
          poolCommOp H_lb (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc)))
        (∀ s, vecNorm ((H_lb.mat - ((MState.pure (ψ s)).exp_val H_lb : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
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
              (268912 * generalTomoOracle.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog (3 * (n : ℝ))) ∧
          (B : ℝ) ≤ (38416 * generalTomoOracle.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 ∧
          ∀ (ρ : MState (QubitVec n)),
            (2 / 3 : ℝ) ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ e : FullExcPool n, |AdaptiveBatchProtocol.transcriptOut τ e - ρ.exp_val (poolCommOp H.mat e)| ≤ ε)) ∧
      (∃ (hk_b : (k : ℝ) ≤ b ^ 2) (idxOf : Fin (k + 1) ↪ DoubleIdx n),
        let ψ : QubitVec k → Ket (QubitVec n) := fun s => varFamKet n (by omega) k idxOf θ b hb hk_b s
        let 𝒰 := advOracleU (basisKet (0 : QubitVec n)) ψ
        (∀ s, vecNorm ((H_lb.mat - ((MState.pure (ψ s)).exp_val H_lb : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
        (𝒰 ∈ Matrix.unitaryGroup (QubitVec k × QubitVec n) ℂ ∧
          ∀ s, 𝒰 *ᵥ (ketTensor (basisKet s) (basisKet 0)).vec = (ketTensor (basisKet s) (ψ s)).vec) ∧
        ∀ {w : Type} [Fintype w] [DecidableEq w] (Q : ℕ) (φ₀ : Ket (QubitVec n × w))
          (ctrl : Fin Q → w → Bool)
          (Vloc : Fin (Q + 1) → Matrix (QubitVec n × w) (QubitVec n × w) ℂ)
          (hV_u : ∀ t, Vloc t ∈ Matrix.unitaryGroup _ ℂ)
          (B : Fin k → HermitianMat (QubitVec n × w) ℂ),
          (∀ j, ‖(B j).mat‖ ≤ 1) →
          let O : Fin Q → Matrix (QubitVec k × (QubitVec n × w)) (QubitVec k × (QubitVec n × w)) ℂ :=
            fun t => advControlledOracle (basisKet (0 : QubitVec n)) ψ (ctrl t)
          ∃ hO_u : ∀ t, O t ∈ Matrix.unitaryGroup _ ℂ,
            let Ψ_final := unitaryMulKet (advCircuitUnitary Q O Vloc)
              (advCircuitUnitary_mem Q O Vloc hO_u hV_u) (ketTensor (advPlusKet k) φ₀)
            (∀ j : Fin k, (1 / 3 : ℝ) ≤ (MState.pure Ψ_final).exp_val
              ((pauliHerm (singleQubitPauli j .Z)).kronecker (B j))) →
            ((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
              min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ (Q : ℝ)) ∧
      (∀ (H : FermionicObjective n), H.lambdaH = lamH →
        ∀ (a_H : ℕ) (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
          (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat.mat) 1 0),
          let QBound_min : ℝ := (518616000000 * (1 + generalTomoOracle.constC) + 10 * coh.constC) * L *
            min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) *
            ((paperLog (n : ℝ)) ^ 5 +
              (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp)
          let hV_id : ∀ _ : Fin 1, (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
            fun _ => Submonoid.one_mem _
          (d / ε ≤ (n : ℝ) * Real.sqrt (n : ℝ) →
            ∃ P_prot : TwoStageGradProtocol n (FullExcPool n → ℝ),
              (∀ τ : P_prot.Transcript, (P_prot.totalQueries τ : ℝ) ≤ QBound_min) ∧
              ∀ (ψ : Ket (QubitVec n)),
                vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
                (2 / 3 : ℝ) ≤ probEvent (P_prot.runLaw U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id ψ) (fun τ =>
                  ∀ e : FullExcPool n, |P_prot.output τ e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)) ∧
          ((n : ℝ) * Real.sqrt (n : ℝ) < d / ε →
            ∀ (ψ : Ket (QubitVec n)),
              vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
              ∃ (Q Out : ℕ) (dist : ProbDistribution (Fin Out)) (est : Fin Out → FullExcPool n → ℝ),
                (Q : ℝ) ≤ QBound_min ∧
                (2 / 3 : ℝ) ≤ probEvent dist (fun z =>
                  ∀ e : FullExcPool n, |est z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)))) :=
  prop_gradient_cost_of_tomo generalTomoOracle coh n hn hlam hd0 hd_le hε

end UnconditionalHeadlines

end WUP.ADAPTGradients
