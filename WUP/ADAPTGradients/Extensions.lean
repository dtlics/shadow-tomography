import WUP.Foundations
import WUP.FermionicPool.UpperCore
import WUP.ADAPTGradients.Core

/-!
# Appendix L Top-Level Extensions & Gradient Cost (`WUP.ADAPTGradients.Extensions`)

Completes Appendix L (`app_extensions.tex` + `app_gradients.tex` + Table 3):
1. Clean, faithful Main-Theorem interface structures `PauliTomoOracle`,
   `PauliTomoCompiledOracle`, `GeneralTomoOracle`, and `GeneralTomoCompiledOracle`
   matching `thm:main-pauli` (Theorem 1) and `thm:main-general` (Theorem 2) so
   `WUP.ADAPTGradients` instantiates them directly once Main Theorems 1 & 2 land.
2. `table3_large_batch_ub_of_tomo`: `O(L^2 log^4 n log(n/δ))` copies in large
   retained batches for full fermionic excitation pool gradient estimation via
   `direct_reverse_shift_identity`, `excitation_pauli_expansion`, and `GeneralTomoOracle`.
3. `cor_adapt_uccsd_of_tomo` (**Corollary L.1**, `thm:adapt-uccsd`, `app_extensions.tex:86–260`):
   residual-amplified gradient estimation for BOTH appended gates (`T = 1`, `V_s = I`)
   and continuous evolution (`U = exp(-i T K) U_ref`, `T > 0`, with proved Riemann-grid
   bias `≤ 2 β T^2 Λ κ / N ≤ ε / 8`), giving unconditional pair-query (`Õ(L x^3 log(1/δ))`
   with `2(n+1) + a` live qubits), fresh-batch (`Õ(L x log(1/δ))` in batches `O(x^2 log^2 M)`),
   and retained-batch query bounds, plus compiled polynomial-time bounds under `SolovayKitaevSpec`
   and a product-formula Pauli-path companion `cor_product_formula_pauli_queries`.
4. `prop_gradient_cost_of_tomo` (**Proposition L.2**, `prop:gradient-cost`,
   `app_extensions.tex:125, 389–464`):
   - `d ≤ ε / 2` zero-cost branch (`|⟨[H, F - F†]⟩| ≤ 2 Δ_H ≤ ε`),
   - Unconditional copy lower bound `Ω(L^2)` via `variance_promise_copy_lb` + copy upper bound
     `Õ(L^2)` via `table3_large_batch_ub_of_tomo`,
   - Unconditional query lower bound `Ω(L min(d/ε, n^{3/2}))` via `variance_promise_query_lb`
     with `k = min(r - 1, ⌊b^2⌋) = Θ(min(b^2, n^3))`,
   - Query upper bound `Õ(L min(d/ε, n^{3/2}))`: unconditional `Õ(L d/ε)` branch via
     `cor_adapt_uccsd_of_tomo` + `Õ(L n^{3/2})` branch via `CoherentGradOracleSpec` with
     `‖μ‖_2 ≤ 10 n √n λ_H` **proved from scratch** from Jordan-Wigner excitation pool structure
     (`WUP.FermionicPool.UpperCore`).
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.FermionicPool
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

section InterfacesAndHelpers

/-! ### 1. Faithful Main-Theorem Tomography Interfaces (`thm:main-pauli` & `thm:main-general`) -/

/-- Exact Main Theorem 1 (`thm:main-pauli`, `sec_intro.tex:97`) non-vacuous ideal
    protocol interface for arbitrary Pauli lists `P : Fin M → PauliString n` (`M ≥ 2`,
    `0 < ε < 1`, `0 < δ < 1/2`), with commutation rank `2 d₀ = (pauliCommMatrix P).rank`.
    Quantifier order is strictly `∃ protocol, ∀ ρ`: a single state-independent
    `AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B` is constructed before seeing `ρ`. -/
structure PauliTomoOracle : Type 1 where
  /-- Universal constant prefactor in the copy bound. -/
  constC : ℝ
  constC_pos : 0 < constC
  /-- Given `M ≥ 2` Pauli strings on `n` qubits, accuracy `0 < ε < 1`, and failure probability
      `0 < δ < 1/2`, returns ONE state-independent adaptive batch protocol using at most
      `constC * ε⁻⁴ * paperLog(2 + d₀) * paperLog(M / δ)` copies along every transcript in
      batches `B ≤ 2` and `liveQubits ≤ 2 * n` live qubits achieving simultaneous error `≤ ε`
      with Born-rule probability `≥ 1 - δ` on EVERY unknown `n`-qubit state `ρ`. -/
  estimate : ∀ (n M : ℕ) (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    ∃ (B liveQubits : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
      (∀ τ : prot.Transcript,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
      B ≤ 2 ∧
      liveQubits ≤ 2 * n ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε)

/-- Compiled polynomial-time extension of `PauliTomoOracle` under `SolovayKitaevSpec`
    (matching `thm_main_pauli_compiled`), with state-independent `∃ prot, ∀ ρ`. -/
structure PauliTomoCompiledOracle (sk : SolovayKitaevSpec) : Type 1 extends PauliTomoOracle where
  /-- Polynomial exponent in `(n, M, 1/ε, log(1/δ))` for total classical + Clifford+T work. -/
  polyDeg : ℕ
  /-- Constant prefactor for total compiled work. -/
  timeConst : ℝ
  timeConst_pos : 0 < timeConst
  /-- Compiled Pauli shadow tomography with worst-case work `poly(n, M, 1/ε, log(1/δ))`. -/
  estimateCompiled : ∀ (n M : ℕ) (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    ∃ (B liveQubits workOps : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
      (∀ τ : prot.Transcript,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
      B ≤ 2 ∧
      liveQubits ≤ 2 * n ∧
      (workOps : ℝ) ≤ timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε)

/-- Exact Main Theorem 2 (`thm:main-general`, `sec_intro.tex:185`) non-vacuous ideal
    protocol interface for general Hermitian contractions `O_i` (`‖O_i‖ ≤ 1`) specified as
    exact zero-block encodings on `a ≤ S` ancillas (`M ≥ 2`, `0 < ε < 1`, `0 < δ < 1/2`),
    exposing BOTH the retained-batch and fresh-batch branches with strict `∃ prot, ∀ ρ`. -/
structure GeneralTomoOracle : Type 1 where
  /-- Universal constant prefactor in copy, batch, and live-qubit bounds. -/
  constC : ℝ
  constC_pos : 0 < constC
  /-- Retained-batch branch: `O(ε⁻² log⁴ M log(M/δ))` copies in batches `O(ε⁻² log⁴ M)`. -/
  estimateRetained : ∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (_hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
    (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
    ∃ (B : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
      (∀ τ : prot.Transcript,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          constC * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) ∧
      (B : ℝ) ≤ constC * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)
  /-- Fresh-batch branch (`thm:probe-space`): `O(ε⁻² log⁵ M log(M/δ))` copies in fresh
      batches `O(ε⁻² log² M)` using `O(S + n ε⁻² log² M)` live qubits. -/
  estimateFresh : ∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (_hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
    (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
    ∃ (B liveQubits : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
      (∀ τ : prot.Transcript,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          constC * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) ∧
      (B : ℝ) ≤ constC * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
      (liveQubits : ℝ) ≤ constC * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)

/-- Compiled polynomial-time extension of `GeneralTomoOracle` under `SolovayKitaevSpec`
    (matching `thm_main_general_compiled`), with state-independent `∃ prot, ∀ ρ`. -/
structure GeneralTomoCompiledOracle (sk : SolovayKitaevSpec) : Type 1 extends GeneralTomoOracle where
  /-- Polynomial exponent in `(n, M, S, 1/ε, log(1/δ))` for total compiled work. -/
  polyDeg : ℕ
  /-- Constant prefactor for compiled work. -/
  timeConst : ℝ
  timeConst_pos : 0 < timeConst
  /-- Compiled retained-batch shadow tomography with polynomial gate/time complexity. -/
  estimateRetainedCompiled : ∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (_hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
    (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
    ∃ (B workOps : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
      (∀ τ : prot.Transcript,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          constC * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) ∧
      (B : ℝ) ≤ constC * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
      (workOps : ℝ) ≤ timeConst * ((n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)
  /-- Compiled fresh-batch shadow tomography with polynomial gate/time complexity. -/
  estimateFreshCompiled : ∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (_hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
    (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
    ∃ (B liveQubits workOps : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
      (∀ τ : prot.Transcript,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          constC * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) ∧
      (B : ℝ) ≤ constC * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
      (liveQubits : ℝ) ≤ constC * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
      (workOps : ℝ) ≤ timeConst * ((n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)

/-! ### 2. Register Lifting, Ancilla Partial Trace, Block-Encoding & Majorana-Pauli Helpers -/

/-- Canonical equivalence `Qubit × QubitVec n ≃ QubitVec (n + 1)` prepending the flag qubit. -/
def qubitProdEquiv (n : ℕ) : Qubit × QubitVec n ≃ QubitVec (n + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, fun i => v i.succ)
  left_inv p := by
    rcases p with ⟨b, v⟩
    apply Prod.ext
    · simp
    · funext i; simp
  right_inv v := by
    funext k
    refine Fin.cases ?_ ?_ k <;> simp

/-- Lift a flagged state on `Qubit × QubitVec n` to `MState (QubitVec (n + 1))`. -/
def liftFlagState {n : ℕ} (σ : MState (Qubit × QubitVec n)) : MState (QubitVec (n + 1)) :=
  σ.relabel (qubitProdEquiv n).symm

/-- Lift a Hermitian operator on `Qubit × QubitVec n` to `HermitianMat (QubitVec (n + 1)) ℂ`. -/
def liftFlagHerm {n : ℕ} (A : HermitianMat (Qubit × QubitVec n) ℂ) :
    HermitianMat (QubitVec (n + 1)) ℂ :=
  ⟨Matrix.of fun x y => A.mat ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y), by
    change (Matrix.of fun x y => A.mat ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y))ᴴ = _
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    have hA := congrFun₂ A.H.eq ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y)
    simpa [Matrix.conjTranspose_apply] using hA⟩

lemma liftFlagState_exp_val {n : ℕ} (σ : MState (Qubit × QubitVec n))
    (A : HermitianMat (Qubit × QubitVec n) ℂ) :
    (liftFlagState σ).exp_val (liftFlagHerm A) = σ.exp_val A := by
  rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace,
    HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, RCLike.re_to_complex,
    MState.mat_M, MState.mat_M]
  congr 1
  change ∑ x : QubitVec (n + 1), ∑ y : QubitVec (n + 1),
      (liftFlagState σ).m x y * (liftFlagHerm A).mat y x =
    ∑ p : Qubit × QubitVec n, ∑ q : Qubit × QubitVec n, σ.m p q * A.mat q p
  have hent : ∀ x y : QubitVec (n + 1),
      (liftFlagState σ).m x y * (liftFlagHerm A).mat y x =
      σ.m ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y) *
        A.mat ((qubitProdEquiv n).symm y) ((qubitProdEquiv n).symm x) := by
    intro x y
    have hm : (liftFlagState σ).m x y = σ.m ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y) := by
      dsimp only [liftFlagState]; rw [MState.relabel_m, Matrix.submatrix_apply]
    rw [hm]; rfl
  simp_rw [hent]
  have h1 : ∀ x : QubitVec (n + 1),
      ∑ y : QubitVec (n + 1),
        σ.m ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y) *
          A.mat ((qubitProdEquiv n).symm y) ((qubitProdEquiv n).symm x) =
      ∑ q : Qubit × QubitVec n,
        σ.m ((qubitProdEquiv n).symm x) q * A.mat q ((qubitProdEquiv n).symm x) := by
    intro x
    exact Equiv.sum_comp (qubitProdEquiv n).symm
      (fun q => σ.m ((qubitProdEquiv n).symm x) q * A.mat q ((qubitProdEquiv n).symm x))
  simp_rw [h1]
  exact Equiv.sum_comp (qubitProdEquiv n).symm
    (fun p => ∑ q : Qubit × QubitVec n, σ.m p q * A.mat q p)

lemma liftFlagHerm_negY_pauli {n : ℕ} (P : PauliString n) :
    liftFlagHerm (negYFlagOp (pauliHerm P)) = -(pauliHerm (Fin.cons Pauli1.Y P)) := by
  apply HermitianMat.ext_iff.mpr
  ext x y
  simp only [liftFlagHerm, negYFlagOp, HermitianMat.kronecker_mat, flagNegY_mat, pauliHerm_mat,
    HermitianMat.mat_neg, Matrix.kroneckerMap_apply, Matrix.neg_apply,
    qubitProdEquiv, pauliMat_apply]
  change (-pauli1Mat Pauli1.Y (x 0) (y 0)) * ∏ i : Fin n, pauli1Mat (P i) (x i.succ) (y i.succ) =
    -∏ k : Fin (n + 1), pauli1Mat (Fin.cons (α := fun _ => Pauli1) Pauli1.Y P k) (x k) (y k)
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

lemma liftFlagHerm_norm_le {n : ℕ} (A : HermitianMat (Qubit × QubitVec n) ℂ) :
    ‖(liftFlagHerm A).mat‖ ≤ ‖A.mat‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A.mat) fun u => ?_
  let e := (qubitProdEquiv n).symm
  let u' : Qubit × QubitVec n → ℂ := fun p => u.ofLp (e.symm p)
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftFlagHerm A).mat u‖ ^ 2 ≤ (‖A.mat‖ * ‖u‖) ^ 2 := by
    have hL : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftFlagHerm A).mat u‖ ^ 2 =
        vecNormSq (A.mat *ᵥ u') := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ x : QubitVec (n + 1), ‖((liftFlagHerm A).mat *ᵥ u.ofLp) x‖ ^ 2 =
        ∑ p : Qubit × QubitVec n, ‖(A.mat *ᵥ u') p‖ ^ 2
      have hmv : ∀ x : QubitVec (n + 1), ((liftFlagHerm A).mat *ᵥ u.ofLp) x = (A.mat *ᵥ u') (e x) := by
        intro x
        simp only [Matrix.mulVec, dotProduct, liftFlagHerm, u']
        have hcomp := Equiv.sum_comp e (fun q => A.mat (e x) q * u.ofLp (e.symm q))
        simpa [e] using hcomp
      simp_rw [hmv]
      exact Equiv.sum_comp e (fun p => ‖(A.mat *ᵥ u') p‖ ^ 2)
    have hR : ‖u‖ ^ 2 = vecNormSq u' := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ x : QubitVec (n + 1), ‖u.ofLp x‖ ^ 2 = ∑ p : Qubit × QubitVec n, ‖u' p‖ ^ 2
      have h1 : ∀ x : QubitVec (n + 1), ‖u.ofLp x‖ ^ 2 = ‖u' (e x)‖ ^ 2 := by
        intro x; simp [u', e]
      simp_rw [h1]
      exact Equiv.sum_comp e (fun p => ‖u' p‖ ^ 2)
    rw [hL, mul_pow, hR, ← vecNorm_sq, ← vecNorm_sq]
    have hle := vecNorm_mulVec_le A.mat u'
    have hnn1 : 0 ≤ vecNorm (A.mat *ᵥ u') := vecNorm_nonneg _
    have hnn2 : 0 ≤ ‖A.mat‖ * vecNorm u' := mul_nonneg (norm_nonneg _) (vecNorm_nonneg _)
    nlinarith only [hle, hnn1, hnn2]
  have hle_n : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftFlagHerm A).mat u‖ ≤ ‖A.mat‖ * ‖u‖ := by
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftFlagHerm A).mat u),
      mul_nonneg (norm_nonneg A.mat) (norm_nonneg u)]
  exact hle_n

lemma negYFlagOp_norm_le {d : Type} [Fintype d] [DecidableEq d] (D : HermitianMat d ℂ) :
    ‖(negYFlagOp D).mat‖ ≤ ‖D.mat‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D.mat) fun u => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (negYFlagOp D).mat u‖ ^ 2 ≤ (‖D.mat‖ * ‖u‖) ^ 2 := by
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (negYFlagOp D).mat u‖ ^ 2 =
        vecNormSq ((negYFlagOp D).mat *ᵥ u.ofLp) := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have h2 : ‖u‖ ^ 2 = vecNormSq u.ofLp := by rw [EuclideanSpace.norm_sq_eq]; rfl
    rw [h1, mul_pow, h2]
    unfold vecNormSq
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    have hY00 : (-pauli1Mat Pauli1.Y) (0 : Qubit) (0 : Qubit) = 0 := by simp [pauli1Mat, Qubit.Y]
    have hY01 : (-pauli1Mat Pauli1.Y) (0 : Qubit) (1 : Qubit) = Complex.I := by simp [pauli1Mat, Qubit.Y]
    have hY10 : (-pauli1Mat Pauli1.Y) (1 : Qubit) (0 : Qubit) = -Complex.I := by simp [pauli1Mat, Qubit.Y]
    have hY11 : (-pauli1Mat Pauli1.Y) (1 : Qubit) (1 : Qubit) = 0 := by simp [pauli1Mat, Qubit.Y]
    have h0 : ∀ x : d, ((negYFlagOp D).mat *ᵥ u.ofLp) ((0 : Qubit), x) =
        Complex.I * (D.mat *ᵥ fun y => u.ofLp ((1 : Qubit), y)) x := by
      intro x
      simp only [Matrix.mulVec, dotProduct, negYFlagOp, HermitianMat.kronecker_mat, flagNegY_mat,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hY00, hY01,
        zero_mul, Finset.sum_const_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have h1' : ∀ x : d, ((negYFlagOp D).mat *ᵥ u.ofLp) ((1 : Qubit), x) =
        (-Complex.I) * (D.mat *ᵥ fun y => u.ofLp ((0 : Qubit), y)) x := by
      intro x
      simp only [Matrix.mulVec, dotProduct, negYFlagOp, HermitianMat.kronecker_mat, flagNegY_mat,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hY10, hY11,
        zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [h0, h1', norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hb0 : ∑ x : d, ‖(D.mat *ᵥ fun y => u.ofLp (1, y)) x‖ ^ 2 ≤
        ‖D.mat‖ ^ 2 * ∑ y : d, ‖u.ofLp (1, y)‖ ^ 2 := by
      change vecNormSq (D.mat *ᵥ fun y => u.ofLp (1, y)) ≤ ‖D.mat‖ ^ 2 * vecNormSq (fun y => u.ofLp (1, y))
      rw [← vecNorm_sq, ← vecNorm_sq]
      have hle := vecNorm_mulVec_le D.mat (fun y => u.ofLp (1, y))
      nlinarith only [hle, vecNorm_nonneg (D.mat *ᵥ fun y => u.ofLp (1, y)),
        mul_nonneg (norm_nonneg D.mat) (vecNorm_nonneg (fun y => u.ofLp (1, y)))]
    have hb1 : ∑ x : d, ‖(D.mat *ᵥ fun y => u.ofLp (0, y)) x‖ ^ 2 ≤
        ‖D.mat‖ ^ 2 * ∑ y : d, ‖u.ofLp (0, y)‖ ^ 2 := by
      change vecNormSq (D.mat *ᵥ fun y => u.ofLp (0, y)) ≤ ‖D.mat‖ ^ 2 * vecNormSq (fun y => u.ofLp (0, y))
      rw [← vecNorm_sq, ← vecNorm_sq]
      have hle := vecNorm_mulVec_le D.mat (fun y => u.ofLp (0, y))
      nlinarith only [hle, vecNorm_nonneg (D.mat *ᵥ fun y => u.ofLp (0, y)),
        mul_nonneg (norm_nonneg D.mat) (vecNorm_nonneg (fun y => u.ofLp (0, y)))]
    linarith
  have hle_n : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (negYFlagOp D).mat u‖ ≤ ‖D.mat‖ * ‖u‖ := by
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (negYFlagOp D).mat u),
      mul_nonneg (norm_nonneg D.mat) (norm_nonneg u)]
  exact hle_n

/-- Exact block encoding of `liftFlagHerm (negYFlagOp O)` on `QubitVec a × QubitVec (n + 1)`
    obtained by tensoring the unitary `-Y` on the flag qubit with `U` on `(a, n)`. -/
def liftFlagBlockEnc {n a : ℕ}
    (U : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ) :
    Matrix (QubitVec a × QubitVec (n + 1)) (QubitVec a × QubitVec (n + 1)) ℂ :=
  Matrix.of fun p q =>
    (-pauli1Mat Pauli1.Y) (p.2 0) (q.2 0) *
      U (p.1, fun i => p.2 i.succ) (q.1, fun i => q.2 i.succ)

lemma liftFlagBlockEnc_isBlockEncoding {n a : ℕ}
    (O : HermitianMat (QubitVec n) ℂ)
    (U : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U O.mat 1 0) :
    IsBlockEncoding (liftFlagBlockEnc U) (liftFlagHerm (negYFlagOp O)).mat 1 0 := by
  have hnegY_u : (-pauli1Mat Pauli1.Y) * (-pauli1Mat Pauli1.Y)ᴴ = 1 := by
    rw [Matrix.conjTranspose_neg, pauli1Mat_hermitian, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      pauli1Mat_sq_one]
  have hU_u : U * Uᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hBE.1
    rwa [Matrix.star_eq_conjTranspose] at h
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨w₁, v₁⟩ ⟨w₂, v₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftFlagBlockEnc, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    have hsplit : ∀ w : QubitVec a,
        ∑ v : QubitVec (n + 1),
          ((-pauli1Mat Pauli1.Y) (v₁ 0) (v 0) * U (w₁, fun i => v₁ i.succ) (w, fun i => v i.succ)) *
          star ((-pauli1Mat Pauli1.Y) (v₂ 0) (v 0) * U (w₂, fun i => v₂ i.succ) (w, fun i => v i.succ)) =
        (∑ b : Qubit, (-pauli1Mat Pauli1.Y) (v₁ 0) b * star ((-pauli1Mat Pauli1.Y) (v₂ 0) b)) *
        (∑ u : QubitVec n, U (w₁, fun i => v₁ i.succ) (w, u) * star (U (w₂, fun i => v₂ i.succ) (w, u))) := by
      intro w
      rw [← Equiv.sum_comp (qubitProdEquiv n), Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [qubitProdEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, star_mul]
      ring
    simp_rw [hsplit, ← Finset.mul_sum]
    have hY_ent : ∑ b : Qubit, (-pauli1Mat Pauli1.Y) (v₁ 0) b * star ((-pauli1Mat Pauli1.Y) (v₂ 0) b) =
        if v₁ 0 = v₂ 0 then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun₂ hnegY_u (v₁ 0) (v₂ 0)
    have hU_ent : ∑ w : QubitVec a, ∑ u : QubitVec n,
          U (w₁, fun i : Fin n => v₁ i.succ) (w, u) * star (U (w₂, fun i : Fin n => v₂ i.succ) (w, u)) =
        if (w₁, fun i : Fin n => v₁ i.succ) = (w₂, fun i : Fin n => v₂ i.succ) then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] using
        congrFun₂ hU_u (w₁, fun i : Fin n => v₁ i.succ) (w₂, fun i : Fin n => v₂ i.succ)
    rw [hY_ent, hU_ent]
    by_cases hEq : (w₁, v₁) = (w₂, v₂)
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simp
    · simp only [hEq, ↓reduceIte]
      by_cases hb : v₁ 0 = v₂ 0
      · have hne : (w₁, fun i : Fin n => v₁ i.succ) ≠ (w₂, fun i : Fin n => v₂ i.succ) := by
          intro h
          apply hEq
          rcases Prod.mk.inj h with ⟨rfl, htail⟩
          congr 1
          funext k
          refine Fin.cases hb (fun i => congrFun htail i) k
        simp [hb, hne]
      · simp [hb]
  · have hzb : zeroBlock U = O.mat := by
      have h0 : ‖O.mat - (1 : ℂ) • zeroBlock U‖ ≤ 0 := by simpa using hBE.2
      have heq := norm_le_zero_iff.mp h0
      rw [one_smul, sub_eq_zero] at heq
      exact heq.symm
    have hzb_eq : (liftFlagHerm (negYFlagOp O)).mat - (1 : ℂ) • zeroBlock (liftFlagBlockEnc U) = 0 := by
      ext v₁ v₂
      simp only [Matrix.sub_apply, Matrix.zero_apply, one_smul,
        liftFlagHerm, negYFlagOp, HermitianMat.kronecker_mat, flagNegY_mat, Matrix.of_apply,
        Matrix.kroneckerMap_apply, qubitProdEquiv,
        zeroBlock_apply, liftFlagBlockEnc]
      have hu := congrFun₂ hzb (fun i => v₁ i.succ) (fun i => v₂ i.succ)
      simp only [zeroBlock_apply] at hu
      change (-pauli1Mat Pauli1.Y) (v₁ 0) (v₂ 0) * O.mat (fun i => v₁ i.succ) (fun i => v₂ i.succ) -
        (-pauli1Mat Pauli1.Y) (v₁ 0) (v₂ 0) * U (0, fun i => v₁ i.succ) (0, fun i => v₂ i.succ) = 0
      rw [hu, sub_self]
    rw [show ((1 : ℝ) : ℂ) = 1 by simp, hzb_eq, norm_zero]

/-- Exact 0-ancilla block encoding of any unitary Hermitian matrix `M` on `QubitVec n`. -/
def unitaryZeroAncBlockEnc {n : ℕ} (M : Matrix (QubitVec n) (QubitVec n) ℂ) :
    Matrix (QubitVec 0 × QubitVec n) (QubitVec 0 × QubitVec n) ℂ :=
  (1 : Matrix (QubitVec 0) (QubitVec 0) ℂ) ⊗ₖ M

lemma unitaryZeroAncBlockEnc_isBlockEncoding {n : ℕ} (A : HermitianMat (QubitVec n) ℂ)
    (hsq : A.mat * A.mat = 1) :
    IsBlockEncoding (unitaryZeroAncBlockEnc A.mat) A.mat 1 0 := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    dsimp only [unitaryZeroAncBlockEnc]
    rw [Matrix.conjTranspose_kronecker (1 : Matrix (QubitVec 0) (QubitVec 0) ℂ) A.mat,
      Matrix.conjTranspose_one, A.H.eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hsq,
      Matrix.one_kronecker_one]
  · have hzb : A.mat - (1 : ℂ) • zeroBlock (unitaryZeroAncBlockEnc A.mat) = 0 := by
      ext x y
      simp [zeroBlock_apply, unitaryZeroAncBlockEnc, Matrix.kroneckerMap_apply]
    rw [show ((1 : ℝ) : ℂ) = 1 by simp, hzb, norm_zero]

/-- Partial trace over the middle ancilla register `a` on `Qubit × (a × d)`, discarding
    workspace qubits after residual amplitude amplification (`app_extensions.tex:233`). -/
def partialTraceAncillaMat {a d : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
    (ρ : MState (Qubit × (a × d))) : Matrix (Qubit × d) (Qubit × d) ℂ :=
  fun p q => ∑ y : a, ρ.m (p.1, y, p.2) (q.1, y, q.2)

lemma partialTraceAncillaMat_isHermitian {a d : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
    (ρ : MState (Qubit × (a × d))) : (partialTraceAncillaMat ρ).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, partialTraceAncillaMat, star_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hH := congrFun₂ ρ.Hermitian.eq (p.1, y, p.2) (q.1, y, q.2)
  simpa only [Matrix.conjTranspose_apply] using hH

def partialTraceAncilla {a d : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
    (ρ : MState (Qubit × (a × d))) : MState (Qubit × d) where
  M := ⟨partialTraceAncillaMat ρ, partialTraceAncillaMat_isHermitian ρ⟩
  nonneg := by
    let M0 : HermitianMat (Qubit × d) ℂ := ⟨partialTraceAncillaMat ρ, partialTraceAncillaMat_isHermitian ρ⟩
    change 0 ≤ M0
    rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨partialTraceAncillaMat_isHermitian ρ, fun v => ?_⟩
    have hsum : star v ⬝ᵥ partialTraceAncillaMat ρ *ᵥ v =
        ∑ y : a, star (fun r : Qubit × (a × d) => if r.2.1 = y then v (r.1, r.2.2) else 0) ⬝ᵥ
          (ρ.m *ᵥ fun r : Qubit × (a × d) => if r.2.1 = y then v (r.1, r.2.2) else 0) := by
      have hL : star v ⬝ᵥ partialTraceAncillaMat ρ *ᵥ v =
          ∑ p : Qubit × d, ∑ q : Qubit × d, ∑ y : a,
            star (v p) * (ρ.m (p.1, y, p.2) (q.1, y, q.2) * v q) := by
        simp only [dotProduct, Matrix.mulVec, partialTraceAncillaMat, Pi.star_apply,
          Finset.sum_mul, Finset.mul_sum]
      have hR : ∀ y : a,
          star (fun r : Qubit × (a × d) => if r.2.1 = y then v (r.1, r.2.2) else 0) ⬝ᵥ
            (ρ.m *ᵥ fun r : Qubit × (a × d) => if r.2.1 = y then v (r.1, r.2.2) else 0) =
          ∑ p : Qubit × d, ∑ q : Qubit × d, star (v p) * (ρ.m (p.1, y, p.2) (q.1, y, q.2) * v q) := by
        intro y
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
        · refine Finset.sum_congr rfl fun x₁ _ => ?_
          simp only [↓reduceIte, Finset.mul_sum]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
          · refine Finset.sum_congr rfl fun x₂ _ => by simp
          · intro y₂ _ hy₂; refine Finset.sum_eq_zero fun x₂ _ => by simp [hy₂]
          · simp
        · intro y₁ _ hy₁; refine Finset.sum_eq_zero fun x₁ _ => by simp [hy₁]
        · simp
      calc star v ⬝ᵥ partialTraceAncillaMat ρ *ᵥ v
          = ∑ p : Qubit × d, ∑ q : Qubit × d, ∑ y : a,
              star (v p) * (ρ.m (p.1, y, p.2) (q.1, y, q.2) * v q) := hL
        _ = ∑ p : Qubit × d, ∑ y : a, ∑ q : Qubit × d,
              star (v p) * (ρ.m (p.1, y, p.2) (q.1, y, q.2) * v q) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ y : a, ∑ p : Qubit × d, ∑ q : Qubit × d,
              star (v p) * (ρ.m (p.1, y, p.2) (q.1, y, q.2) * v q) := Finset.sum_comm
        _ = ∑ y : a, star (fun r : Qubit × (a × d) => if r.2.1 = y then v (r.1, r.2.2) else 0) ⬝ᵥ
              (ρ.m *ᵥ fun r : Qubit × (a × d) => if r.2.1 = y then v (r.1, r.2.2) else 0) :=
            Finset.sum_congr rfl fun y _ => (hR y).symm
    change 0 ≤ star v ⬝ᵥ partialTraceAncillaMat ρ *ᵥ v
    rw [hsum]
    exact Finset.sum_nonneg fun y _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.psd).2 _
  tr := by
    let M0 : HermitianMat (Qubit × d) ℂ := ⟨partialTraceAncillaMat ρ, partialTraceAncillaMat_isHermitian ρ⟩
    change M0.trace = 1
    rw [HermitianMat.trace_eq_re_trace, RCLike.re_to_complex]
    have htr : (partialTraceAncillaMat ρ).trace = ρ.m.trace := by
      simp only [Matrix.trace, Matrix.diag, partialTraceAncillaMat, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
    change ((partialTraceAncillaMat ρ).trace).re = 1
    rw [htr, ρ.tr']
    simp

lemma partialTraceAncilla_exp_val {a d : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
    (ρ : MState (Qubit × (a × d))) (D : HermitianMat d ℂ) :
    (partialTraceAncilla ρ).exp_val (negYFlagOp D) =
      ρ.exp_val (flagNegY.kronecker ((1 : HermitianMat a ℂ).kronecker D)) := by
  rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace,
    HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, RCLike.re_to_complex,
    MState.mat_M, MState.mat_M]
  congr 1
  change ∑ p : Qubit × d, ∑ q : Qubit × d,
      (∑ y : a, ρ.m (p.1, y, p.2) (q.1, y, q.2)) * (flagNegY.mat q.1 p.1 * D.mat q.2 p.2) =
    ∑ r₁ : Qubit × (a × d), ∑ r₂ : Qubit × (a × d),
      ρ.m r₁ r₂ * (flagNegY.mat r₂.1 r₁.1 * ((if r₂.2.1 = r₁.2.1 then (1 : ℂ) else 0) * D.mat r₂.2.2 r₁.2.2))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Fintype.sum_prod_type]
  symm
  trans ∑ y₁ : a, ∑ x₁ : d, ∑ b₂ : Qubit, ∑ x₂ : d,
      ρ.m (b₁, y₁, x₁) (b₂, y₁, x₂) * (flagNegY.mat b₂ b₁ * D.mat x₂ x₁)
  · refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y₁]
    · refine Finset.sum_congr rfl fun x₂ _ => by simp
    · intro y₂ _ hy₂; refine Finset.sum_eq_zero fun x₂ _ => by simp [hy₂]
    · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_mul]

/-- Every canonical Majorana word `majoranaWord n S` equals `σ • pauliMat P` for a real sign
    `σ ∈ {1, -1}` and an explicit Pauli string `P : PauliString n`. -/
theorem majoranaWord_eq_sign_pauliMat (n : ℕ) (S : Finset (Fin (2 * n))) :
    ∃ (σ : ℝ) (P : PauliString n), (σ = 1 ∨ σ = -1) ∧
      majoranaWord n S = (σ : ℂ) • pauliMat P := by
  have hlist : ∀ L : List (Fin (2 * n)),
      ∃ (c : ℂ) (P : PauliString n), majoranaListProd n L = c • pauliMat P := by
    intro L
    induction L with
    | nil =>
        refine ⟨1, fun _ => Pauli1.I, ?_⟩
        ext x y
        simp only [majoranaListProd, one_smul, pauliMat_apply, pauli1Mat, Matrix.one_apply]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp only [hxy, ↓reduceIte]
          have hex : ∃ i, x i ≠ y i := by by_contra h; push Not at h; exact hxy (funext h)
          rcases hex with ⟨i, hi⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    | cons a rest ih =>
        rcases ih with ⟨c, P, hrest⟩
        refine ⟨c * pauliMulPhase (majoranaPauli n a) P, pauliMul (majoranaPauli n a) P, ?_⟩
        change majoranaMat n a * majoranaListProd n rest = _
        rw [hrest, Matrix.mul_smul, show majoranaMat n a = pauliMat (majoranaPauli n a) from rfl,
          pauliMat_mul_eq, smul_smul]
  rcases hlist (S.sort (· ≤ ·)) with ⟨c₀, P, hL⟩
  let c : ℂ := majoranaPhase S.card * c₀
  have hW : majoranaWord n S = c • pauliMat P := by
    unfold majoranaWord
    rw [hL, smul_smul]
  -- `W^2 = 1` forces `c^2 = 1`.
  have hc2 : c * c = 1 := by
    have hsq := majoranaWord_sq_one n S
    rw [hW, Matrix.smul_mul, Matrix.mul_smul, pauliMat_sq_one, smul_smul] at hsq
    have h00 := congrFun₂ hsq (0 : QubitVec n) (0 : QubitVec n)
    simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h00
  -- Hermiticity of `W` and `pauliMat P` forces `star c = c`.
  have hc_real : star c = c := by
    have hH := majoranaWord_hermitian n S
    change (majoranaWord n S)ᴴ = majoranaWord n S at hH
    rw [hW, Matrix.conjTranspose_smul, pauliMat_hermitian P] at hH
    have hex : ∃ y : QubitVec n, pauliMat P 0 y ≠ 0 := by
      have hu := pauliMat_sq_one P
      have h00 := congrFun₂ hu (0 : QubitVec n) (0 : QubitVec n)
      simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte] at h00
      by_contra hall
      push Not at hall
      have h0 : ∑ y : QubitVec n, pauliMat P 0 y * pauliMat P y 0 = 0 :=
        Finset.sum_eq_zero fun y _ => by rw [hall y, zero_mul]
      rw [h0] at h00
      exact zero_ne_one h00
    rcases hex with ⟨y, hy⟩
    have hent := congrFun₂ hH 0 y
    simp only [Matrix.smul_apply, smul_eq_mul] at hent
    exact mul_right_cancel₀ hy hent
  have him : c.im = 0 := by
    have h := congrArg Complex.im hc_real
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hre_sq : c.re ^ 2 = 1 := by
    have h := congrArg Complex.re hc2
    simp only [Complex.mul_re, him, mul_zero, sub_zero, Complex.one_re] at h
    linarith
  have hre_cases : c.re = 1 ∨ c.re = -1 := sq_eq_one_iff.mp hre_sq
  refine ⟨c.re, P, hre_cases, ?_⟩
  have hc_eq : (c.re : ℂ) = c := Complex.ext rfl (by simp [him])
  rwa [hc_eq]

/-- Union bound on a `probBind` joint distribution when a good prefix event fails with
    probability `≤ δ₁` and conditional on every good prefix the bad event fails with
    probability `≤ δ₂` (`0 ≤ δ₂`). -/
lemma probEvent_bind_le {α β : Type*} [Fintype α] [Fintype β]
    (p : ProbDistribution α) (K : α → ProbDistribution β)
    (Good : α → Prop) [DecidablePred Good]
    (Bad : α × β → Prop) [DecidablePred Bad] {δ₁ δ₂ : ℝ}
    (hδ₂ : 0 ≤ δ₂)
    (h1 : probEvent p (fun x => ¬ Good x) ≤ δ₁)
    (h2 : ∀ x, Good x → probEvent (K x) (fun y => Bad (x, y)) ≤ δ₂) :
    probEvent (probBind p K) Bad ≤ δ₁ + δ₂ := by
  rw [probEvent_eq_expect, probExpect_bind]
  have hsum_eq :
      probExpect p (fun x => probExpect (K x) (fun y => if Bad (x, y) then (1 : ℝ) else 0)) =
      (∑ x ∈ Finset.univ.filter (fun x => ¬ Good x),
        (p x : ℝ) * probEvent (K x) (fun y => Bad (x, y))) +
      (∑ x ∈ Finset.univ.filter Good,
        (p x : ℝ) * probEvent (K x) (fun y => Bad (x, y))) := by
    have hcongr : ∀ x : α,
        probExpect (K x) (fun y => if Bad (x, y) then (1 : ℝ) else 0) =
        probEvent (K x) (fun y => Bad (x, y)) := fun x => (probEvent_eq_expect _ _).symm
    simp_rw [hcongr]
    unfold probExpect
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  rw [hsum_eq]
  have ha : (∑ x ∈ Finset.univ.filter (fun x => ¬ Good x),
        (p x : ℝ) * probEvent (K x) (fun y => Bad (x, y))) ≤
      probEvent p (fun x => ¬ Good x) := by
    unfold probEvent
    refine Finset.sum_le_sum fun x _ => ?_
    exact mul_le_of_le_one_right (prob_nonneg p x) (probEvent_le_one _ _)
  have hb : (∑ x ∈ Finset.univ.filter Good,
        (p x : ℝ) * probEvent (K x) (fun y => Bad (x, y))) ≤
      (∑ x ∈ Finset.univ.filter Good, (p x : ℝ)) * δ₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    exact mul_le_mul_of_nonneg_left (h2 x (Finset.mem_filter.mp hx).2) (prob_nonneg p x)
  have hgood_le_one : ∑ x ∈ Finset.univ.filter Good, (p x : ℝ) ≤ 1 := by
    simpa [probEvent] using probEvent_le_one p Good
  nlinarith [ha, hb, h1, hgood_le_one, hδ₂]

/-- Dependent-type (Sigma) conditional joint distribution `Σ a : α, β a` for a two-stage
    adaptive protocol whose Stage 2 transcript space `β a` depends on Stage 1 outcome `a`. -/
def probBindSigma {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    (p : ProbDistribution α) (K : (a : α) → ProbDistribution (β a)) :
    ProbDistribution (Σ a : α, β a) :=
  ProbDistribution.mk'
    (fun xy => (p xy.1 : ℝ) * (K xy.1 xy.2 : ℝ))
    (fun xy => mul_nonneg (prob_nonneg p xy.1) (prob_nonneg (K xy.1) xy.2))
    (by
      rw [Fintype.sum_sigma]
      simp_rw [← Finset.mul_sum, (K _).normalized, mul_one]
      exact p.normalized)

lemma probEvent_bindSigma_le {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    (p : ProbDistribution α) (K : (a : α) → ProbDistribution (β a))
    (Good : α → Prop) [DecidablePred Good]
    (Bad : (Σ a : α, β a) → Prop) [DecidablePred Bad] {δ₁ δ₂ : ℝ}
    (hδ₂ : 0 ≤ δ₂)
    (h1 : probEvent p (fun x => ¬ Good x) ≤ δ₁)
    (h2 : ∀ x, Good x → probEvent (K x) (fun y => Bad ⟨x, y⟩) ≤ δ₂) :
    probEvent (probBindSigma p K) Bad ≤ δ₁ + δ₂ := by
  have hsum : probEvent (probBindSigma p K) Bad =
      ∑ x : α, (p x : ℝ) * probEvent (K x) (fun y => Bad ⟨x, y⟩) := by
    rw [probEvent_eq_expect, probExpect, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    change ((p x : ℝ) * (K x y : ℝ)) * (if Bad ⟨x, y⟩ then (1 : ℝ) else 0) = _
    ring
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := Good)]
  have ha : ∑ x ∈ Finset.univ.filter (fun x => ¬ Good x),
        (p x : ℝ) * probEvent (K x) (fun y => Bad ⟨x, y⟩) ≤
      probEvent p (fun x => ¬ Good x) := by
    unfold probEvent
    refine Finset.sum_le_sum fun x _ =>
      mul_le_of_le_one_right (prob_nonneg p x) (probEvent_le_one _ _)
  have hb : ∑ x ∈ Finset.univ.filter Good,
        (p x : ℝ) * probEvent (K x) (fun y => Bad ⟨x, y⟩) ≤
      (∑ x ∈ Finset.univ.filter Good, (p x : ℝ)) * δ₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (h2 x (Finset.mem_filter.mp hx).2) (prob_nonneg p x)
  have hgood_le_one : ∑ x ∈ Finset.univ.filter Good, (p x : ℝ) ≤ 1 := by
    simpa [probEvent] using probEvent_le_one p Good
  nlinarith [ha, hb, h1, hgood_le_one, hδ₂]

/-- Elementary bound `Real.logb 2 x ≤ x` and `paperLog x ≤ x` for all `x ≥ 1`. -/
lemma logb_two_le_self {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ x := by
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp1_lt4 : Real.exp 1 < 4 := by
      have h1 : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8) := by
        have := Real.add_one_le_exp (-1 / 8 : ℝ); linarith
      have h2 : Real.exp (1 / 8) ≤ 8 / 7 := by
        rw [show (1 / 8 : ℝ) = -(-1 / 8) by ring, Real.exp_neg]
        exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
      have h3 : Real.exp 1 = Real.exp (1 / 8) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 8).trans_lt (by norm_num)
    have hexphalf_lt2 : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2), hsq, hexp1_lt4]
    exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hexphalf_lt2).le
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsqx : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have h1' : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    conv_lhs => rw [← h1', Real.log_pow]
    ring
  have hrt : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
  have ham : 2 * (Real.sqrt x - 1) ≤ x / 2 := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    nlinarith [sq_nonneg (Real.sqrt x - 2), hsq]
  have hln_half : Real.log x ≤ x / 2 := by linarith
  have hmul : x / 2 ≤ x * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hln2 hx0.le
    linarith
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith

lemma paperLog_le_self {x : ℝ} (hx : 1 ≤ x) : paperLog x ≤ x := by
  unfold paperLog
  exact max_le hx (logb_two_le_self hx)

/-! #### 1.1 Adaptive Batch Protocol Combinators: Post-Processing, Truncation & CPTP Pullback -/

/-- Born-rule probability that an `AdaptiveBatchProtocol` produces an output satisfying `E`
    on i.i.d. copies of `ρ`. -/
def protocolEventProb {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (ρ : MState d) (E : Out → Prop) [DecidablePred E] : ℝ :=
  probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
    (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ))

lemma protocolEventProb_halt {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (out : Out) (ρ : MState d) (E : Out → Prop) [DecidablePred E] :
    protocolEventProb (.halt out : AdaptiveBatchProtocol d Out B) ρ E =
      if E out then 1 else 0 := by
  unfold protocolEventProb
  rw [probEvent_eq_expect, probExpect]
  change ∑ x : PUnit, ((ProbDistribution.constant PUnit.unit x : ℝ) * (if E out then 1 else 0)) = _
  rw [Fintype.sum_unique]
  simp [ProbDistribution.constant]

lemma protocolEventProb_step {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → d)) (next : Fin m → AdaptiveBatchProtocol d Out B)
    (ρ : MState d) (E : Out → Prop) [DecidablePred E] :
    protocolEventProb (.step k hk m hm Λ next) ρ E =
      probExpect (Λ.measure (ρ ⊗ᴹ^ k)) (fun y => protocolEventProb (next y) ρ E) := by
  simp only [protocolEventProb, probEvent_eq_expect, probExpect]
  rw [AdaptiveBatchProtocol.sum_transcript_step (hm := hm)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ((Λ.measure (ρ ⊗ᴹ^ k) y : ℝ) *
      (AdaptiveBatchProtocol.transcriptLaw (next y) (AdaptiveBatchProtocol.iidSupply ρ) t : ℝ)) *
      (if E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) = _
  ring

lemma protocol_transcript_nonempty {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ P : AdaptiveBatchProtocol d Out B, Nonempty P.Transcript
  | .halt _ => ⟨PUnit.unit⟩
  | .step _ _ _ hm _ next =>
      let ⟨t⟩ := protocol_transcript_nonempty (next ⟨0, hm⟩)
      ⟨⟨⟨0, hm⟩, t⟩⟩

/-- Classical post-processing of the output of an `AdaptiveBatchProtocol`, leaving all
    quantum measurements, batch sizes, and copy counts unchanged. -/
def extMapProtocolOut {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) : AdaptiveBatchProtocol d Out₁ B → AdaptiveBatchProtocol d Out₂ B
  | .halt out => .halt (f out)
  | .step k hk m hm Λ next => .step k hk m hm Λ (fun y => extMapProtocolOut f (next y))

lemma extMapProtocolOut_copies {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) : ∀ (P : AdaptiveBatchProtocol d Out₁ B)
      (τ : (extMapProtocolOut f P).Transcript),
      ∃ τ₀ : P.Transcript,
        AdaptiveBatchProtocol.transcriptCopies τ = AdaptiveBatchProtocol.transcriptCopies τ₀
  | .halt _, _ => ⟨PUnit.unit, rfl⟩
  | .step k _ _ _ _ next, ⟨y, t⟩ =>
      let ⟨t₀, ht⟩ := extMapProtocolOut_copies f (next y) t
      ⟨⟨y, t₀⟩, by
        change k + AdaptiveBatchProtocol.transcriptCopies t =
          k + AdaptiveBatchProtocol.transcriptCopies t₀
        rw [ht]⟩

lemma extMapProtocolOut_event_prob {d Out₁ Out₂ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (f : Out₁ → Out₂) (P : AdaptiveBatchProtocol d Out₁ B) (ρ : MState d)
    (E : Out₂ → Prop) [DecidablePred E] :
    protocolEventProb (extMapProtocolOut f P) ρ E = protocolEventProb P ρ (fun out => E (f out)) := by
  induction P with
  | halt out => simp only [extMapProtocolOut, protocolEventProb_halt]
  | step k hk m hm Λ next ih =>
      simp only [extMapProtocolOut, protocolEventProb_step]
      unfold probExpect
      refine Finset.sum_congr rfl fun y _ => congrArg (_ * ·) (ih y)

/-- Deterministic copy-budget truncation of an `AdaptiveBatchProtocol`: halts with `fallback`
    before executing any step whose batch size `k` exceeds the remaining `budget`. -/
def truncateProtocol {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (budget : ℕ) (fallback : Out) :
    AdaptiveBatchProtocol d Out B → AdaptiveBatchProtocol d Out B
  | .halt out => .halt out
  | .step k hk m hm Λ next =>
      if k ≤ budget then
        .step k hk m hm Λ (fun y => truncateProtocol (budget - k) fallback (next y))
      else
        .halt fallback

lemma truncateProtocol_copies_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (fallback : Out) : ∀ (P : AdaptiveBatchProtocol d Out B) (budget : ℕ)
      (τ : (truncateProtocol budget fallback P).Transcript),
      AdaptiveBatchProtocol.transcriptCopies τ ≤ budget
  | .halt _, _, _ => Nat.zero_le _
  | .step k hk m hm Λ next, budget, τ => by
      by_cases hkb : k ≤ budget
      · have hQ : truncateProtocol budget fallback (.step k hk m hm Λ next) =
            .step k hk m hm Λ (fun y => truncateProtocol (budget - k) fallback (next y)) := by
          simp only [truncateProtocol, hkb, ↓reduceIte]
        revert τ; rw [hQ]; rintro ⟨y, t⟩
        have hih := truncateProtocol_copies_le fallback (next y) (budget - k) t
        change k + AdaptiveBatchProtocol.transcriptCopies t ≤ budget
        omega
      · have hQ : truncateProtocol budget fallback (.step k hk m hm Λ next) = .halt fallback := by
          simp only [truncateProtocol, hkb, ↓reduceIte]
        revert τ; rw [hQ]; intro τ
        exact Nat.zero_le _

lemma truncateProtocol_event_prob_of_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (fallback : Out) (P : AdaptiveBatchProtocol d Out B) (budget : ℕ)
    (hle : ∀ τ : P.Transcript, AdaptiveBatchProtocol.transcriptCopies τ ≤ budget)
    (ρ : MState d) (E : Out → Prop) [DecidablePred E] :
    protocolEventProb (truncateProtocol budget fallback P) ρ E = protocolEventProb P ρ E := by
  induction P generalizing budget with
  | halt out => rfl
  | step k hk m hm Λ next ih =>
      have ⟨t₀⟩ := protocol_transcript_nonempty (next ⟨0, hm⟩)
      have hkb : k ≤ budget := by
        have h := hle ⟨⟨0, hm⟩, t₀⟩
        change k + AdaptiveBatchProtocol.transcriptCopies t₀ ≤ budget at h
        omega
      dsimp only [truncateProtocol]
      simp only [hkb, ↓reduceIte]
      rw [protocolEventProb_step, protocolEventProb_step]
      unfold probExpect
      refine Finset.sum_congr rfl fun y _ => congrArg (_ * ·) ?_
      refine ih y (budget - k) (fun t => ?_)
      have h := hle ⟨y, t⟩
      change k + AdaptiveBatchProtocol.transcriptCopies t ≤ budget at h
      omega

/-- Convex mixture of pure-isometry quantum channels `Φ(ρ) = ∑ α, p(α) K_α ρ K_α†`
    where `K_α : d₁ → d₂` obeys `K_α† K_α = 1`. -/
def isoMixtureMat {ι d₁ d₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (ρ : MState d₁) : Matrix d₂ d₂ ℂ :=
  ∑ α : ι, ((p α : ℝ) : ℂ) • (K α * ρ.m * (K α)ᴴ)

lemma isoMixtureMat_posSemidef {ι d₁ d₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (ρ : MState d₁) :
    (isoMixtureMat p K ρ).PosSemidef := by
  unfold isoMixtureMat
  refine Finset.sum_induction _ (fun M : Matrix d₂ d₂ ℂ => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun α _ => ?_
  have hp : (0 : ℂ) ≤ ((p α : ℝ) : ℂ) := by exact_mod_cast prob_nonneg p α
  have hpsd : (K α * ρ.m * (K α)ᴴ).PosSemidef := by
    have h1 := ρ.psd.conjTranspose_mul_mul_same (K α)ᴴ
    simpa only [Matrix.conjTranspose_conjTranspose] using h1
  exact hpsd.smul hp

def isoMixtureState {ι d₁ d₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ)
    (hK : ∀ α, (K α)ᴴ * K α = 1) (ρ : MState d₁) : MState d₂ where
  M := ⟨isoMixtureMat p K ρ, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact (isoMixtureMat_posSemidef p K ρ).isHermitian.eq⟩
  nonneg := HermitianMat.zero_le_iff.mpr (isoMixtureMat_posSemidef p K ρ)
  tr := by
    have htr : (isoMixtureMat p K ρ).trace = 1 := by
      unfold isoMixtureMat
      rw [Matrix.trace_sum]
      have hterm : ∀ α : ι, (((p α : ℝ) : ℂ) • (K α * ρ.m * (K α)ᴴ)).trace = ((p α : ℝ) : ℂ) := by
        intro α
        rw [Matrix.trace_smul, smul_eq_mul]
        have hcyc : (K α * ρ.m * (K α)ᴴ).trace = ρ.m.trace := by
          calc (K α * ρ.m * (K α)ᴴ).trace
              = ((K α)ᴴ * (K α * ρ.m)).trace := Matrix.trace_mul_comm _ _
            _ = (((K α)ᴴ * K α) * ρ.m).trace := by rw [Matrix.mul_assoc]
            _ = ρ.m.trace := by rw [hK α, Matrix.one_mul]
        rw [hcyc, ρ.tr', mul_one]
      simp_rw [hterm]
      exact_mod_cast p.normalized
    change (isoMixtureMat p K ρ).trace.re = 1
    rw [htr]; simp

/-- `k`-fold tensor product of isometries `K (f 0) ⊗ ⋯ ⊗ K (f (k-1))`. -/
def isoTensorMat {ι d₁ d₂ : Type} {k : ℕ} (K : ι → Matrix d₂ d₁ ℂ) (f : Fin k → ι) :
    Matrix (Fin k → d₂) (Fin k → d₁) ℂ :=
  fun x y => ∏ j : Fin k, K (f j) (x j) (y j)

lemma isoTensorMat_isometry {ι d₁ d₂ : Type} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {k : ℕ} (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1) (f : Fin k → ι) :
    (isoTensorMat K f)ᴴ * isoTensorMat K f = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoTensorMat, star_prod]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j u => star (K (f j) u (x j)) * K (f j) u (y j))]
  have hent : ∀ j : Fin k,
      ∑ u : d₂, star (K (f j) u (x j)) * K (f j) u (y j) =
      (1 : Matrix d₁ d₁ ℂ) (x j) (y j) := fun j => by
    have h := congrFun₂ (hK (f j)) (x j) (y j)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  simp_rw [hent, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ j, x j ≠ y j := by by_contra h; push Not at h; exact hxy (funext h)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma isoMixtureState_npow_m {ι d₁ d₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ)
    (hK : ∀ α, (K α)ᴴ * K α = 1) (ρ : MState d₁) (k : ℕ) :
    ((isoMixtureState p K hK ρ) ⊗ᴹ^ k).m =
      ∑ f : Fin k → ι, ((probProdPi (fun _ : Fin k => p) f : ℝ) : ℂ) •
        (isoTensorMat K f * (ρ ⊗ᴹ^ k).m * (isoTensorMat K f)ᴴ) := by
  ext x y
  rw [show ((isoMixtureState p K hK ρ) ⊗ᴹ^ k).m x y =
    ∏ j : Fin k, (isoMixtureMat p K ρ) (x j) (y j) from rfl]
  simp only [isoMixtureMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]
  have hp_prod : ∏ j : Fin k, ((p (f j) : ℝ) : ℂ) = ((probProdPi (fun _ : Fin k => p) f : ℝ) : ℂ) := by
    simp only [probProdPi_apply, Complex.ofReal_prod]
  rw [hp_prod]
  congr 1
  have hsingle : ∀ j : Fin k,
      (K (f j) * ρ.m * (K (f j))ᴴ) (x j) (y j) =
      ∑ a : d₁, ∑ b : d₁, K (f j) (x j) a * ρ.m a b * star (K (f j) (y j) b) := fun j => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [hsingle, Fintype.prod_sum]
  have hrhs : (isoTensorMat K f * (ρ ⊗ᴹ^ k).m * (isoTensorMat K f)ᴴ) x y =
      ∑ a : Fin k → d₁, ∑ b : Fin k → d₁,
        (∏ j : Fin k, K (f j) (x j) (a j)) * (∏ j : Fin k, ρ.m (a j) (b j)) *
          (∏ j : Fin k, star (K (f j) (y j) (b j))) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoTensorMat, star_prod, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.prod_mul_distrib]

/-- Exact Heisenberg-picture `k`-copy POVM pullback through `Φ^{⊗k}` for any convex mixture
    of isometries `Φ(ρ) = ∑ α, p(α) K_α ρ K_α†`. -/
def pullbackPOVMMat {ι d₁ d₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    {k : ℕ} (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ)
    (E : Matrix (Fin k → d₂) (Fin k → d₂) ℂ) : Matrix (Fin k → d₁) (Fin k → d₁) ℂ :=
  ∑ f : Fin k → ι, ((probProdPi (fun _ : Fin k => p) f : ℝ) : ℂ) •
    ((isoTensorMat K f)ᴴ * E * isoTensorMat K f)

lemma pullbackPOVMMat_posSemidef {ι d₁ d₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {k : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ)
    {E : Matrix (Fin k → d₂) (Fin k → d₂) ℂ} (hE : E.PosSemidef) :
    (pullbackPOVMMat p K E).PosSemidef := by
  unfold pullbackPOVMMat
  refine Finset.sum_induction _ (fun M : Matrix (Fin k → d₁) (Fin k → d₁) ℂ => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun f _ => ?_
  have hp : (0 : ℂ) ≤ ((probProdPi (fun _ : Fin k => p) f : ℝ) : ℂ) := by
    exact_mod_cast prob_nonneg (probProdPi (fun _ : Fin k => p)) f
  exact (hE.conjTranspose_mul_mul_same (isoTensorMat K f)).smul hp

def pullbackPOVMElem {ι d₁ d₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {k : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ)
    {E : HermitianMat (Fin k → d₂) ℂ} (hE : 0 ≤ E) : HermitianMat (Fin k → d₁) ℂ :=
  ⟨pullbackPOVMMat p K E.mat, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact (pullbackPOVMMat_posSemidef p K (HermitianMat.zero_le_iff.mp hE)).isHermitian.eq⟩

def pullbackPOVM {X ι d₁ d₂ : Type} [Fintype X] [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {k : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (Λ : POVM X (Fin k → d₂)) : POVM X (Fin k → d₁) where
  mats x := pullbackPOVMElem p K (Λ.nonneg x)
  nonneg x := HermitianMat.zero_le_iff.mpr
    (pullbackPOVMMat_posSemidef p K (HermitianMat.zero_le_iff.mp (Λ.nonneg x)))
  normalized := by
    apply HermitianMat.ext_iff.mpr
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    change ∑ x : X, pullbackPOVMMat p K (Λ.mats x).mat = 1
    unfold pullbackPOVMMat
    rw [Finset.sum_comm]
    have hsumΛ : ∑ x : X, (Λ.mats x).mat = 1 := by
      have h := congrArg HermitianMat.mat Λ.normalized
      simpa only [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using h
    have hterm : ∀ f : Fin k → ι,
        ∑ x : X, ((probProdPi (fun _ : Fin k => p) f : ℝ) : ℂ) •
          ((isoTensorMat K f)ᴴ * (Λ.mats x).mat * isoTensorMat K f) =
        ((probProdPi (fun _ : Fin k => p) f : ℝ) : ℂ) • (1 : Matrix (Fin k → d₁) (Fin k → d₁) ℂ) := by
      intro f
      rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hsumΛ, Matrix.mul_one,
        isoTensorMat_isometry K hK f]
    simp_rw [hterm, ← Finset.sum_smul]
    have hnorm : (∑ f : Fin k → ι, ((probProdPi (fun _ : Fin k => p) f : ℝ) : ℂ)) = 1 := by
      exact_mod_cast (probProdPi (fun _ : Fin k => p)).normalized
    rw [hnorm, one_smul]

lemma pullbackPOVM_measure {X ι d₁ d₂ : Type} [Fintype X] [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {k : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (Λ : POVM X (Fin k → d₂)) (ρ : MState d₁) :
    (pullbackPOVM p K hK Λ).measure (ρ ⊗ᴹ^ k) =
      Λ.measure ((isoMixtureState p K hK ρ) ⊗ᴹ^ k) := by
  ext y
  change ⟪(pullbackPOVM p K hK Λ).mats y, (ρ ⊗ᴹ^ k).M⟫ =
    ⟪Λ.mats y, ((isoMixtureState p K hK ρ) ⊗ᴹ^ k).M⟫
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace,
    RCLike.re_to_complex, RCLike.re_to_complex, MState.mat_M, MState.mat_M]
  congr 1
  change (pullbackPOVMMat p K (Λ.mats y).mat * (ρ ⊗ᴹ^ k).m).trace =
    ((Λ.mats y).mat * ((isoMixtureState p K hK ρ) ⊗ᴹ^ k).m).trace
  rw [isoMixtureState_npow_m, pullbackPOVMMat, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  calc ((isoTensorMat K f)ᴴ * (Λ.mats y).mat * isoTensorMat K f * (ρ ⊗ᴹ^ k).m).trace
      = ((isoTensorMat K f)ᴴ * ((Λ.mats y).mat * isoTensorMat K f * (ρ ⊗ᴹ^ k).m)).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((Λ.mats y).mat * isoTensorMat K f * (ρ ⊗ᴹ^ k).m * (isoTensorMat K f)ᴴ).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((Λ.mats y).mat * (isoTensorMat K f * (ρ ⊗ᴹ^ k).m * (isoTensorMat K f)ᴴ)).trace := by
          simp only [Matrix.mul_assoc]

/-- Exact batch- and copy-preserving pullback of an `AdaptiveBatchProtocol` on `d₂` through
    a convex mixture of isometries `Φ : d₁ → d₂`, combined with classical post-processing `fOut`. -/
def pullbackProtocol {ι d₁ d₂ Out₁ Out₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (fOut : Out₁ → Out₂) :
    AdaptiveBatchProtocol d₂ Out₁ B → AdaptiveBatchProtocol d₁ Out₂ B
  | .halt out => .halt (fOut out)
  | .step k hk m hm Λ next =>
      .step k hk m hm (pullbackPOVM p K hK Λ) (fun y => pullbackProtocol p K hK fOut (next y))

lemma pullbackProtocol_copies {ι d₁ d₂ Out₁ Out₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (fOut : Out₁ → Out₂) : ∀ (P : AdaptiveBatchProtocol d₂ Out₁ B)
      (τ : (pullbackProtocol p K hK fOut P).Transcript),
      ∃ τ₀ : P.Transcript,
        AdaptiveBatchProtocol.transcriptCopies τ = AdaptiveBatchProtocol.transcriptCopies τ₀
  | .halt _, _ => ⟨PUnit.unit, rfl⟩
  | .step k _ _ _ _ next, ⟨y, t⟩ =>
      let ⟨t₀, ht⟩ := pullbackProtocol_copies p K hK fOut (next y) t
      ⟨⟨y, t₀⟩, by
        change k + AdaptiveBatchProtocol.transcriptCopies t =
          k + AdaptiveBatchProtocol.transcriptCopies t₀
        rw [ht]⟩

lemma pullbackProtocol_event_prob {ι d₁ d₂ Out₁ Out₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (fOut : Out₁ → Out₂) (P : AdaptiveBatchProtocol d₂ Out₁ B) (ρ : MState d₁)
    (E : Out₂ → Prop) [DecidablePred E] :
    protocolEventProb (pullbackProtocol p K hK fOut P) ρ E =
      protocolEventProb P (isoMixtureState p K hK ρ) (fun out => E (fOut out)) := by
  induction P with
  | halt out => simp only [pullbackProtocol, protocolEventProb_halt]
  | step k hk m hm Λ next ih =>
      simp only [pullbackProtocol, protocolEventProb_step, pullbackPOVM_measure]
      unfold probExpect
      refine Finset.sum_congr rfl fun y _ => congrArg (_ * ·) (ih y)

/-- Reversed-shift flag channel as an explicit convex mixture of `(n → n+1)` isometries. -/
def revShiftJointDist {T_H : ℕ} (c : Fin T_H → ℝ) (hlam : 0 < ∑ l : Fin T_H, |c l|) :
    ProbDistribution (Bool × Fin T_H) :=
  probBind (ProbDistribution.uniform (α := Bool)) (fun _ => revShiftDist c hlam)

def revShiftFlagIso {n T_H : ℕ} (c : Fin T_H → ℝ) (P : Fin T_H → PauliString n)
    (bl : Bool × Fin T_H) : Matrix (QubitVec (n + 1)) (QubitVec n) ℂ :=
  Matrix.of fun v y =>
    (if bl.1 then ketNegY else ketPosY).vec (v 0) *
      revShiftUnit (c bl.2) (P bl.2) bl.1 (fun i => v i.succ) y

lemma revShiftFlagIso_isometry {n T_H : ℕ} (c : Fin T_H → ℝ) (P : Fin T_H → PauliString n)
    (bl : Bool × Fin T_H) :
    (revShiftFlagIso c P bl)ᴴ * revShiftFlagIso c P bl = 1 := by
  let φ : Ket Qubit := if bl.1 then ketNegY else ketPosY
  let U : Matrix (QubitVec n) (QubitVec n) ℂ := revShiftUnit (c bl.2) (P bl.2) bl.1
  have hU_u : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp (revShiftUnit_mem_unitary (c bl.2) (P bl.2) bl.1)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hφ_norm : ∑ q : Qubit, star (φ.vec q) * φ.vec q = 1 := by
    have h := (MState.pure φ).tr'
    simp only [Matrix.trace, Matrix.diag, MState.pure_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    change star (φ.vec q) * φ.vec q = φ.vec q * (starRingEnd ℂ) (φ.vec q)
    rw [Complex.star_def, mul_comm]
  ext y₁ y₂
  rw [Matrix.mul_apply]
  change ∑ v : QubitVec (n + 1),
      star (φ.vec (v 0) * U (fun i => v i.succ) y₁) *
        (φ.vec (v 0) * U (fun i => v i.succ) y₂) =
      (1 : Matrix (QubitVec n) (QubitVec n) ℂ) y₁ y₂
  rw [← Equiv.sum_comp (qubitProdEquiv n), Fintype.sum_prod_type]
  have hterm : ∀ (q : Qubit) (x : QubitVec n),
      star (φ.vec ((qubitProdEquiv n (q, x)) 0) * U (fun i => (qubitProdEquiv n (q, x)) i.succ) y₁) *
        (φ.vec ((qubitProdEquiv n (q, x)) 0) * U (fun i => (qubitProdEquiv n (q, x)) i.succ) y₂) =
      (star (φ.vec q) * φ.vec q) * (star (U x y₁) * U x y₂) := fun q x => by
    simp only [qubitProdEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, star_mul']
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hφ_norm, one_mul]
  have h := congrFun₂ hU_u y₁ y₂
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h

lemma liftFlagState_revShiftFlagState_eq_isoMixture {n T_H : ℕ}
    (c : Fin T_H → ℝ) (P : Fin T_H → PauliString n) (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (ρ : MState (QubitVec n)) :
    liftFlagState (revShiftFlagState c P hlam ρ) =
      isoMixtureState (revShiftJointDist c hlam) (revShiftFlagIso c P)
        (revShiftFlagIso_isometry c P) ρ := by
  apply MState.ext_m
  ext v₁ v₂
  change (revShiftFlagState c P hlam ρ).m (v₁ 0, fun i => v₁ i.succ) (v₂ 0, fun i => v₂ i.succ) =
    (isoMixtureMat (revShiftJointDist c hlam) (revShiftFlagIso c P) ρ) v₁ v₂
  unfold revShiftFlagState isoMixtureMat revShiftJointDist
  rw [Fintype.sum_prod_type]
  simp only [mixMState_m, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, probBind_apply,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases b <;>
  · simp only [↓reduceIte, Bool.false_eq_true, MState.prod, MState.m, HermitianMat.kronecker_mat,
      Matrix.kroneckerMap_apply]
    simp only [MState.mat_M, MState.pure_apply, revShiftRho, mixMState_m, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [unitaryConjState_m, Matrix.mul_apply, Matrix.conjTranspose_apply, revShiftFlagIso,
      Matrix.of_apply, ↓reduceIte, Bool.false_eq_true, star_mul', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
      have hφ : ∀ (φ : Ket Qubit) (q : Qubit), φ q = φ.vec q := fun _ _ => rfl
      simp only [hφ, ← Complex.star_def]
      ring

/-- Clipping an estimate to `[-1, 1]` never increases distance to any target `μ ∈ [-1, 1]`. -/
lemma abs_clip_sub_le {μ x : ℝ} (hμ : |μ| ≤ 1) :
    |max (-1) (min 1 x) - μ| ≤ |x - μ| := by
  have hlo : -1 ≤ μ := (abs_le.mp hμ).1
  have hhi : μ ≤ 1 := (abs_le.mp hμ).2
  by_cases h1 : x ≤ 1
  · rw [min_eq_right h1]
    by_cases h2 : -1 ≤ x
    · rw [max_eq_right h2]
    · push Not at h2
      rw [max_eq_left h2.le, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · push Not at h1
    rw [min_eq_left h1.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

lemma exp_val_abs_le_opNorm {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A : HermitianMat d ℂ) :
    |ρ.exp_val A| ≤ ‖A.mat‖ := by
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]
  have htn1 : ρ.m.traceNorm = 1 := by
    have h : (ρ.m.traceNorm : ℂ) = (1 : ℂ) := by
      rw [← ρ.tr']; exact ρ.psd.traceNorm_eq_trace
    exact Complex.ofReal_injective h
  calc |((ρ.m * A.mat).trace).re|
      ≤ ‖(ρ.m * A.mat).trace‖ := Complex.abs_re_le_norm _
    _ ≤ (ρ.m * A.mat).traceNorm := Matrix.abs_trace_le_traceNorm (ρ.m * A.mat)
    _ ≤ ρ.m.traceNorm * ‖A.mat‖ := Matrix.traceNorm_mul_le_traceNorm_opNorm ρ.m A.mat
    _ = ‖A.mat‖ := by rw [htn1, one_mul]

lemma paperLog_pow_le {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    paperLog (x ^ k) ≤ max 1 (k : ℝ) * paperLog x := by
  unfold paperLog
  have hlog : Real.logb 2 (x ^ k) = (k : ℝ) * Real.logb 2 x := by
    rw [Real.logb_pow]
  rw [hlog]
  have hx_ge : 1 ≤ max 1 (Real.logb 2 x) := le_max_left _ _
  have hk_ge : 1 ≤ max 1 (k : ℝ) := le_max_left _ _
  apply max_le
  · nlinarith
  · have h1 : (k : ℝ) ≤ max 1 (k : ℝ) := le_max_right _ _
    have h2 : Real.logb 2 x ≤ max 1 (Real.logb 2 x) := le_max_right _ _
    have hlog_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

lemma paperLog_mul_const_le {c x : ℝ} (hc : 1 ≤ c) (hx : 1 ≤ x) :
    paperLog (c * x) ≤ (paperLog c + 1) * paperLog x := by
  have h := paperLog_mul_le hc hx
  have h1 : 1 ≤ paperLog x := paperLog_ge_one x
  have h2 : 1 ≤ paperLog c := paperLog_ge_one c
  nlinarith

end InterfacesAndHelpers

section FullPoolAndTable3

/-! ### 3. Full Fermionic Excitation Pool, `‖μ‖_2 = O(n^{3/2} λ_H)` Proof & Table 3 Large-Batch UB -/

/-- Index set of individual single excitations `c_{a}† c_{i}` on distinct modes `i < a`. -/
def SingleExcIdx (n : ℕ) : Type :=
  { p : Fin n × Fin n // p.1 < p.2 }

/-- Index set of individual double excitations `c_{a₁}† c_{a₂}† c_{i₂} c_{i₁}` on four
    pairwise distinct modes with `i₁ < i₂` and `a₁ < a₂`. -/
def DoubleExcIdx (n : ℕ) : Type :=
  { t : (Fin n × Fin n) × (Fin n × Fin n) //
    t.1.1 < t.1.2 ∧ t.2.1 < t.2.2 ∧
    t.1.1 ≠ t.2.1 ∧ t.1.1 ≠ t.2.2 ∧ t.1.2 ≠ t.2.1 ∧ t.1.2 ≠ t.2.2 }

/-- Full pool of individual single and double fermionic excitations on `n` spin-orbitals. -/
abbrev FullExcPool (n : ℕ) : Type := SingleExcIdx n ⊕ DoubleExcIdx n

instance (n : ℕ) : DecidableEq (SingleExcIdx n) := by unfold SingleExcIdx; infer_instance
instance (n : ℕ) : Fintype (SingleExcIdx n) := by unfold SingleExcIdx; infer_instance
instance (n : ℕ) : DecidableEq (DoubleExcIdx n) := by unfold DoubleExcIdx; infer_instance
instance (n : ℕ) : Fintype (DoubleExcIdx n) := by unfold DoubleExcIdx; infer_instance

/-- Mode map for a single excitation (`p = 1`: creation on `a`, annihilation on `i`). -/
def singleModes {n : ℕ} (e : SingleExcIdx n) : Fin 2 → Fin n :=
  ![e.1.2, e.1.1]

/-- Mode map for a double excitation (`p = 2`: `c_{a₁}† c_{a₂}† c_{i₂} c_{i₁}`). -/
def doubleModes {n : ℕ} (e : DoubleExcIdx n) : Fin 4 → Fin n :=
  ![e.1.2.1, e.1.2.2, e.1.1.2, e.1.1.1]

lemma singleModes_injective {n : ℕ} (e : SingleExcIdx n) : Function.Injective (singleModes e) := by
  intro k₁ k₂ h
  fin_cases k₁ <;> fin_cases k₂
  · rfl
  · exfalso; simp [singleModes] at h; exact ne_of_gt e.2 h
  · exfalso; simp [singleModes] at h; exact ne_of_lt e.2 h
  · rfl

lemma doubleModes_injective {n : ℕ} (e : DoubleExcIdx n) : Function.Injective (doubleModes e) := by
  rcases e with ⟨⟨⟨i₁, i₂⟩, ⟨a₁, a₂⟩⟩, hi, ha, h11, h12, h21, h22⟩
  intro k₁ k₂ h
  fin_cases k₁ <;> fin_cases k₂ <;> simp [doubleModes] at h ⊢
  · exact (ne_of_lt ha h).elim
  · exact (h21 h.symm).elim
  · exact (h11 h.symm).elim
  · exact (ne_of_gt ha h).elim
  · exact (h22 h.symm).elim
  · exact (h12 h.symm).elim
  · exact (h21 h).elim
  · exact (h22 h).elim
  · exact (ne_of_gt hi h).elim
  · exact (h11 h).elim
  · exact (h12 h).elim
  · exact (ne_of_lt hi h).elim

/-- Concrete Jordan-Wigner excitation operator `F_e` for any `e : FullExcPool n`. -/
def poolExcOp {n : ℕ} : FullExcPool n → Matrix (QubitVec n) (QubitVec n) ℂ
  | Sum.inl e => excitationOp n 1 (singleModes e) ![true, false]
  | Sum.inr e => excitationOp n 2 (doubleModes e) ![true, true, false, false]

/-- Mode support `suppModes e : Finset (Fin n)` of a pool excitation `e`. -/
def poolSuppModes {n : ℕ} : FullExcPool n → Finset (Fin n)
  | Sum.inl e => Finset.univ.image (singleModes e)
  | Sum.inr e => Finset.univ.image (doubleModes e)

/-- Exact Hermitian commutator gradient observable `[H, F_e - F_e†]` for `e : FullExcPool n`. -/
def poolCommOp {n : ℕ} (H : HermitianMat (QubitVec n) ℂ) (e : FullExcPool n) :
    HermitianMat (QubitVec n) ℂ :=
  let F := poolExcOp e
  let G := F - Fᴴ
  ⟨H.mat * G - G * H.mat, by
    change (H.mat * (F - Fᴴ) - (F - Fᴴ) * H.mat)ᴴ = H.mat * (F - Fᴴ) - (F - Fᴴ) * H.mat
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, H.H.eq,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub]
    abel⟩

/-- Embedding of a mode-0-emptying double `DoubleIdx n` into `DoubleExcIdx n`, preserving
    the exact Jordan-Wigner matrix `doubleExcOp n hn0 idx`. -/
def doubleIdxToPool {n : ℕ} (hn0 : 0 < n) (idx : DoubleIdx n) : DoubleExcIdx n :=
  ⟨((⟨0, hn0⟩, idx.1.1), (idx.1.2.1, idx.1.2.2)), by
    rcases idx.2 with ⟨h0, hi2, ha1, ha12⟩
    refine ⟨h0, ha12, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · intro h; have := congrArg Fin.val h; dsimp at this; omega⟩

lemma poolExcOp_doubleIdxToPool {n : ℕ} (hn0 : 0 < n) (idx : DoubleIdx n) :
    poolExcOp (Sum.inr (doubleIdxToPool hn0 idx)) = doubleExcOp n hn0 idx := by
  have hfr : List.finRange (2 * 2) = [0, 1, 2, 3] := by decide
  unfold poolExcOp excitationOp
  rw [hfr]
  change fermiCre n idx.1.2.1 * (fermiCre n idx.1.2.2 * (fermiAnn n idx.1.1 * (fermiAnn n ⟨0, hn0⟩ * 1))) =
    doubleExcOp n hn0 idx
  rw [Matrix.mul_one]
  unfold doubleExcOp
  simp only [Matrix.mul_assoc]

/-- Cardinality of `SingleExcIdx n` is at most `n * (n - 1) / 2` (in fact `n.choose 2`). -/
lemma card_singleExcIdx_le (n : ℕ) : Fintype.card (SingleExcIdx n) * 2 ≤ n * n := by
  -- Map `SingleExcIdx n ⊕ SingleExcIdx n` injectively into `Fin n × Fin n` via `(i, j)` and `(j, i)`.
  let f : SingleExcIdx n ⊕ SingleExcIdx n → Fin n × Fin n := fun s =>
    match s with
    | Sum.inl e => (e.1.1, e.1.2)
    | Sum.inr e => (e.1.2, e.1.1)
  have hfinj : Function.Injective f := by
    rintro (e₁ | e₁) (e₂ | e₂) h
    · rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact congrArg Sum.inl (Subtype.ext (Prod.ext h1 h2))
    · rcases Prod.mk.inj h with ⟨h1, h2⟩
      exfalso
      have : e₁.1.1 < e₁.1.2 := e₁.2
      have : e₂.1.1 < e₂.1.2 := e₂.2
      rw [h1, h2] at *
      omega
    · rcases Prod.mk.inj h with ⟨h1, h2⟩
      exfalso
      have : e₁.1.1 < e₁.1.2 := e₁.2
      have : e₂.1.1 < e₂.1.2 := e₂.2
      rw [h1, h2] at *
      omega
    · rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact congrArg Sum.inr (Subtype.ext (Prod.ext h2 h1))
  have hcard := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
  omega

/-- Cardinality of `FullExcPool n` is at most `n^4` for all `n ≥ 1`. -/
lemma card_fullExcPool_le (n : ℕ) (hn : 1 ≤ n) : Fintype.card (FullExcPool n) ≤ n ^ 4 := by
  let g : DoubleExcIdx n → SingleExcIdx n × SingleExcIdx n := fun e =>
    (⟨e.1.1, e.2.1⟩, ⟨e.1.2, e.2.2.1⟩)
  have hginj : Function.Injective g := by
    intro e₁ e₂ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
  have hd : Fintype.card (DoubleExcIdx n) ≤ Fintype.card (SingleExcIdx n) * Fintype.card (SingleExcIdx n) := by
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective g hginj
  have hs := card_singleExcIdx_le n
  have hs_le : Fintype.card (SingleExcIdx n) ≤ n * n / 2 := by omega
  have h4 : (n * n / 2) + (n * n / 2) * (n * n / 2) ≤ n ^ 4 := by
    have hnn : 1 ≤ n * n := Nat.mul_le_mul hn hn
    have h1 : 2 * (n * n / 2) ≤ n * n := Nat.mul_div_le (n * n) 2
    have h2 : 4 * ((n * n / 2) * (n * n / 2)) ≤ (n * n) * (n * n) := by
      calc 4 * ((n * n / 2) * (n * n / 2))
          = (2 * (n * n / 2)) * (2 * (n * n / 2)) := by ring
        _ ≤ (n * n) * (n * n) := Nat.mul_le_mul h1 h1
    have h3 : (n * n) * (n * n) = n ^ 4 := by ring
    have hle_sq : n * n ≤ (n * n) * (n * n) := Nat.le_mul_of_pos_left _ hnn
    nlinarith
  have hsum : Fintype.card (FullExcPool n) =
      Fintype.card (SingleExcIdx n) + Fintype.card (DoubleExcIdx n) := Fintype.card_sum
  have hd2 : Fintype.card (DoubleExcIdx n) ≤ (n * n / 2) * (n * n / 2) :=
    hd.trans (Nat.mul_le_mul hs_le hs_le)
  omega

/-- Every pool excitation `e : FullExcPool n` expands via `excitation_pauli_expansion` into
    `r ≤ 8` commuting Hermitian Majorana words of mode support `poolSuppModes e` with
    coefficient `ℓ₁` sum `2`. -/
lemma poolExcOp_expansion {n : ℕ} (e : FullExcPool n) :
    ∃ (r : ℕ) (β : Fin r → ℝ) (supp : Fin r → Finset (Fin (2 * n))),
      r ≤ 8 ∧
      poolExcOp e - (poolExcOp e)ᴴ =
        (-(Complex.I / 2 : ℂ)) • ∑ l : Fin r, (β l : ℂ) • majoranaWord n (supp l) ∧
      (∑ l : Fin r, |β l| = 2) ∧
      (∀ l, Even (supp l).card) ∧
      (∀ l, (supp l).image (fun m : Fin (2 * n) => (⟨m.val / 2, by omega⟩ : Fin n)) =
        poolSuppModes e) := by
  cases e with
  | inl s =>
      rcases (excitation_pauli_expansion (p := 1) le_rfl (singleModes s) (singleModes_injective s)
        ![true, false]).1 with ⟨β, supp, hexp, _, hsum, hcard, himg, _⟩
      exact ⟨2, β, supp, by omega, hexp, hsum, fun l => ⟨1, by have := hcard l; omega⟩, himg⟩
  | inr d =>
      rcases (excitation_pauli_expansion (p := 2) (by omega) (doubleModes d) (doubleModes_injective d)
        ![true, true, false, false]).1 with ⟨β, supp, hexp, _, hsum, hcard, himg, _⟩
      exact ⟨8, β, supp, le_rfl, hexp, hsum, fun l => ⟨2, by have := hcard l; omega⟩, himg⟩

/-- Exact relation `⟨[H, F_e - F_e†]⟩_ρ = ∑_l β_l g(Q_{S_l})` and residual bound
    `|⟨[H, F_e - F_e†]⟩_ψ| ≤ 2 Δ_H` for any pure state `ψ`. -/
lemma poolCommOp_exp_val_via_expansion {n : ℕ} (H : HermitianMat (QubitVec n) ℂ)
    (e : FullExcPool n) {r : ℕ} {β : Fin r → ℝ} {supp : Fin r → Finset (Fin (2 * n))}
    (hexp : poolExcOp e - (poolExcOp e)ᴴ =
      (-(Complex.I / 2 : ℂ)) • ∑ l : Fin r, (β l : ℂ) • majoranaWord n (supp l)) :
    poolCommOp H e = ∑ l : Fin r, β l • hermCommutator (majoranaWordHerm n (supp l)) H := by
  apply HermitianMat.ext_iff.mpr
  rw [HermitianMat.mat_finset_sum]
  change H.mat * (poolExcOp e - (poolExcOp e)ᴴ) - (poolExcOp e - (poolExcOp e)ᴴ) * H.mat = _
  rw [hexp, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_sum, Matrix.sum_mul,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [HermitianMat.mat_smul, hermCommutator_mat, majoranaWordHerm_mat,
    Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul]
  ext x y
  simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
  ring

lemma poolCommOp_pure_abs_le_two_Delta {n : ℕ} (H : HermitianMat (QubitVec n) ℂ)
    (ψ : Ket (QubitVec n)) (e : FullExcPool n) :
    let E := (MState.pure ψ).exp_val H
    let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
    |(MState.pure ψ).exp_val (poolCommOp H e)| ≤ 2 * Δ := by
  intro E Δ
  rcases poolExcOp_expansion e with ⟨r, β, supp, _, hexp, hsum, _, _⟩
  have hcomm := poolCommOp_exp_val_via_expansion H e hexp
  rw [hcomm, MState.exp_val, inner_sum]
  calc |∑ l : Fin r, ⟪(MState.pure ψ).M, β l • hermCommutator (majoranaWordHerm n (supp l)) H⟫|
      ≤ ∑ l : Fin r, |⟪(MState.pure ψ).M, β l • hermCommutator (majoranaWordHerm n (supp l)) H⟫| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin r, |β l| * |gradDir H (MState.pure ψ) (majoranaWordHerm n (supp l))| := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [real_inner_smul_right, abs_mul]; rfl
    _ ≤ ∑ l : Fin r, |β l| * (1 * Δ) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hres := (grad_residual_norm_identity H ψ).2.2.1.1 (majoranaWordHerm n (supp l))
        have hnorm1 : ‖(majoranaWordHerm n (supp l)).mat‖ ≤ 1 := by
          have hu : majoranaWord n (supp l) ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
              (majoranaWord_hermitian n (supp l)).eq, majoranaWord_sq_one]
          simpa [majoranaWordHerm_mat] using unitary_l2_opNorm_le_one hu
        have hle : |gradDir H (MState.pure ψ) (majoranaWordHerm n (supp l))| ≤ 1 * Δ :=
          hres.trans (mul_le_mul_of_nonneg_right hnorm1 (vecNorm_nonneg _))
        exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = (∑ l : Fin r, |β l|) * Δ := by simp only [one_mul, ← Finset.sum_mul]
    _ = 2 * Δ := by rw [hsum]

/-- Mode index `⌊k / 2⌋ : Fin n` of a Majorana index `k : Fin (2 * n)`. -/
def modeOfMaj {n : ℕ} (k : Fin (2 * n)) : Fin n := ⟨k.val / 2, by omega⟩

/-- Combinatorial incidence bound: any fixed spin-orbital mode `m : Fin n` belongs to at most
    `6 * n^3` excitations in `FullExcPool n` (`app_extensions.tex:391`). -/
lemma card_pool_containing_mode_le {n : ℕ} (hn : 1 ≤ n) (m : Fin n) :
    (Finset.univ.filter (fun e : FullExcPool n => m ∈ poolSuppModes e)).card ≤ 6 * n ^ 3 := by
  let S_sing := Finset.univ.filter (fun s : SingleExcIdx n => m ∈ poolSuppModes (Sum.inl s))
  let S_doub := Finset.univ.filter (fun d : DoubleExcIdx n => m ∈ poolSuppModes (Sum.inr d))
  have hsplit : (Finset.univ.filter (fun e : FullExcPool n => m ∈ poolSuppModes e)).card =
      S_sing.card + S_doub.card := by
    have hdisj : Disjoint (S_sing.image Sum.inl) (S_doub.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨s, _, hs⟩
      rcases Finset.mem_image.mp hx2 with ⟨d, _, hd⟩
      rw [← hs] at hd
      cases hd
    have hunion : Finset.univ.filter (fun e : FullExcPool n => m ∈ poolSuppModes e) =
        S_sing.image Sum.inl ∪ S_doub.image Sum.inr := by
      ext (s | d) <;> simp [S_sing, S_doub]
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  -- Bound `S_sing.card ≤ 2 * n`.
  have hs_le : S_sing.card ≤ 2 * n := by
    let f : { s : SingleExcIdx n // s ∈ S_sing } → Bool × Fin n := fun ⟨s, _⟩ =>
      if s.1.1 = m then (false, s.1.2) else (true, s.1.1)
    have hfinj : Function.Injective f := by
      intro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ h
      apply Subtype.ext; apply Subtype.ext
      have hm₁ : m = s₁.1.2 ∨ m = s₁.1.1 := by
        have hmem := (Finset.mem_filter.mp hs₁).2
        simp only [poolSuppModes, singleModes, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨k, hk⟩
        fin_cases k
        · exact Or.inl hk.symm
        · exact Or.inr hk.symm
      have hm₂ : m = s₂.1.2 ∨ m = s₂.1.1 := by
        have hmem := (Finset.mem_filter.mp hs₂).2
        simp only [poolSuppModes, singleModes, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨k, hk⟩
        fin_cases k
        · exact Or.inl hk.symm
        · exact Or.inr hk.symm
      dsimp only [f] at h
      split_ifs at h with h1 h2 h2
      · rcases Prod.mk.inj h with ⟨_, hb⟩
        exact Prod.ext (h1.trans h2.symm) hb
      · rcases Prod.mk.inj h with ⟨hf, _⟩; exact Bool.noConfusion hf
      · rcases Prod.mk.inj h with ⟨hf, _⟩; exact Bool.noConfusion hf
      · rcases Prod.mk.inj h with ⟨_, ha⟩
        have h1' : s₁.1.2 = m := by
          rcases hm₁ with h' | h'
          · exact h'.symm
          · exact (h1 h'.symm).elim
        have h2' : s₂.1.2 = m := by
          rcases hm₂ with h' | h'
          · exact h'.symm
          · exact (h2 h'.symm).elim
        exact Prod.ext ha (h1'.trans h2'.symm)
    have hc := Fintype.card_le_of_injective f hfinj
    simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using hc
  -- Bound `S_doub.card ≤ 4 * n^3`.
  have hd_le : S_doub.card ≤ 4 * n ^ 3 := by
    let g : { d : DoubleExcIdx n // d ∈ S_doub } → Fin 4 × Fin n × Fin n × Fin n := fun ⟨d, _⟩ =>
      if d.1.1.1 = m then (0, d.1.1.2, d.1.2.1, d.1.2.2)
      else if d.1.1.2 = m then (1, d.1.1.1, d.1.2.1, d.1.2.2)
      else if d.1.2.1 = m then (2, d.1.1.1, d.1.1.2, d.1.2.2)
      else (3, d.1.1.1, d.1.1.2, d.1.2.1)
    have hginj : Function.Injective g := by
      intro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ h
      apply Subtype.ext; apply Subtype.ext
      have hmem : ∀ (d : DoubleExcIdx n), d ∈ S_doub →
          d.1.1.1 = m ∨ d.1.1.2 = m ∨ d.1.2.1 = m ∨ d.1.2.2 = m := by
        intro d hd
        have hm := (Finset.mem_filter.mp hd).2
        simp only [poolSuppModes, doubleModes, Finset.mem_image, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨k, hk⟩
        fin_cases k
        · exact Or.inr (Or.inr (Or.inl hk))
        · exact Or.inr (Or.inr (Or.inr hk))
        · exact Or.inr (Or.inl hk)
        · exact Or.inl hk
      have hm₁ := hmem d₁ hd₁
      have hm₂ := hmem d₂ hd₂
      dsimp only [g] at h
      by_cases a1 : d₁.1.1.1 = m
      · simp only [a1, ↓reduceIte] at h
        by_cases a2 : d₂.1.1.1 = m
        · simp only [a2, ↓reduceIte] at h
          rcases Prod.mk.inj h with ⟨_, hrest⟩
          rcases Prod.mk.inj hrest with ⟨h2, hrest2⟩
          rcases Prod.mk.inj hrest2 with ⟨h3, h4⟩
          exact Prod.ext (Prod.ext (a1.trans a2.symm) h2) (Prod.ext h3 h4)
        · simp only [a2, ↓reduceIte] at h
          split_ifs at h <;> (rcases Prod.mk.inj h with ⟨hfin, _⟩; exact absurd hfin (by decide))
      · simp only [a1, ↓reduceIte] at h
        by_cases b1 : d₁.1.1.2 = m
        · simp only [b1, ↓reduceIte] at h
          by_cases a2 : d₂.1.1.1 = m
          · simp only [a2, ↓reduceIte] at h; rcases Prod.mk.inj h with ⟨hfin, _⟩; exact absurd hfin (by decide)
          · simp only [a2, ↓reduceIte] at h
            by_cases b2 : d₂.1.1.2 = m
            · simp only [b2, ↓reduceIte] at h
              rcases Prod.mk.inj h with ⟨_, hrest⟩
              rcases Prod.mk.inj hrest with ⟨h1, hrest2⟩
              rcases Prod.mk.inj hrest2 with ⟨h3, h4⟩
              exact Prod.ext (Prod.ext h1 (b1.trans b2.symm)) (Prod.ext h3 h4)
            · simp only [b2, ↓reduceIte] at h
              split_ifs at h <;> (rcases Prod.mk.inj h with ⟨hfin, _⟩; exact absurd hfin (by decide))
        · simp only [b1, ↓reduceIte] at h
          by_cases c1 : d₁.1.2.1 = m
          · simp only [c1, ↓reduceIte] at h
            by_cases a2 : d₂.1.1.1 = m
            · simp only [a2, ↓reduceIte] at h; rcases Prod.mk.inj h with ⟨hfin, _⟩; exact absurd hfin (by decide)
            · simp only [a2, ↓reduceIte] at h
              by_cases b2 : d₂.1.1.2 = m
              · simp only [b2, ↓reduceIte] at h; rcases Prod.mk.inj h with ⟨hfin, _⟩; exact absurd hfin (by decide)
              · simp only [b2, ↓reduceIte] at h
                by_cases c2 : d₂.1.2.1 = m
                · simp only [c2, ↓reduceIte] at h
                  rcases Prod.mk.inj h with ⟨_, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨h1, hrest2⟩
                  rcases Prod.mk.inj hrest2 with ⟨h2, h4⟩
                  exact Prod.ext (Prod.ext h1 h2) (Prod.ext (c1.trans c2.symm) h4)
                · simp only [c2, ↓reduceIte] at h; rcases Prod.mk.inj h with ⟨hfin, _⟩; exact absurd hfin (by decide)
          · simp only [c1, ↓reduceIte] at h
            by_cases a2 : d₂.1.1.1 = m
            · simp only [a2, ↓reduceIte] at h; rcases Prod.mk.inj h with ⟨hfin, _⟩; exact absurd hfin (by decide)
            · simp only [a2, ↓reduceIte] at h
              by_cases b2 : d₂.1.1.2 = m
              · simp only [b2, ↓reduceIte] at h; rcases Prod.mk.inj h with ⟨hfin, _⟩; exact absurd hfin (by decide)
              · simp only [b2, ↓reduceIte] at h
                by_cases c2 : d₂.1.2.1 = m
                · simp only [c2, ↓reduceIte] at h; rcases Prod.mk.inj h with ⟨hfin, _⟩; exact absurd hfin (by decide)
                · simp only [c2, ↓reduceIte] at h
                  rcases Prod.mk.inj h with ⟨_, hrest⟩
                  rcases Prod.mk.inj hrest with ⟨h1, hrest2⟩
                  rcases Prod.mk.inj hrest2 with ⟨h2, h3⟩
                  have h4₁ : d₁.1.2.2 = m := by
                    rcases hm₁ with h' | h' | h' | h'
                    · exact (a1 h').elim
                    · exact (b1 h').elim
                    · exact (c1 h').elim
                    · exact h'
                  have h4₂ : d₂.1.2.2 = m := by
                    rcases hm₂ with h' | h' | h' | h'
                    · exact (a2 h').elim
                    · exact (b2 h').elim
                    · exact (c2 h').elim
                    · exact h'
                  exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 (h4₁.trans h4₂.symm))
    have hc := Fintype.card_le_of_injective g hginj
    have hpow : 4 * (n * (n * n)) = 4 * n ^ 3 := by ring
    simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, hpow] using hc
  have hn_le_n3 : n ≤ n ^ 3 := by
    have h1 : 1 ≤ n ^ 2 := by nlinarith
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n h1
      _ = n ^ 3 := by ring
  omega

/-- Anticommuting/overlapping objective weight `μ_e` for excitation `e : FullExcPool n`
    with respect to an even ≤2-body `FermionicObjective n` (`app_extensions.tex:389-392`). -/
def poolAnticommWeight {n : ℕ} (H : FermionicObjective n) (e : FullExcPool n) : ℝ :=
  2 * ∑ a ∈ Finset.univ.filter (fun a : H.ι =>
    ¬ Disjoint ((H.supp a).image modeOfMaj) (poolSuppModes e)), |H.coeff a|

/-- **From-Scratch Jordan-Wigner `ℓ₂` Commutator-Norm Bound (`app_extensions.tex:389–392`):**
    For any even ≤2-body `FermionicObjective n` (`n ≥ 1`), the overlapping weights
    `μ_e = poolAnticommWeight H e` satisfy:
    1. `0 ≤ μ_e ≤ 2 λ_H` for every `e : FullExcPool n`;
    2. `‖(poolCommOp H.mat e).mat‖ ≤ μ_e` (exact operator norm bound on `[H, F_e - F_e†]`);
    3. `‖μ‖₁ = ∑_e μ_e ≤ 48 n^3 λ_H` and `‖μ‖₂² ≤ 2 λ_H ‖μ‖₁ ≤ 96 n^3 λ_H²`;
    4. `‖μ‖₂ = √(∑_e μ_e²) ≤ 10 n √n λ_H = O(n^{3/2} λ_H)`. -/
theorem fermionic_pool_mu_l2_bound {n : ℕ} (hn : 1 ≤ n) (H : FermionicObjective n) :
    (∀ e : FullExcPool n, 0 ≤ poolAnticommWeight H e ∧ poolAnticommWeight H e ≤ 2 * H.lambdaH) ∧
    (∀ e : FullExcPool n, ‖(poolCommOp H.mat e).mat‖ ≤ poolAnticommWeight H e) ∧
    (∑ e : FullExcPool n, poolAnticommWeight H e ≤ 48 * (n : ℝ) ^ 3 * H.lambdaH) ∧
    (∑ e : FullExcPool n, (poolAnticommWeight H e) ^ 2 ≤ 96 * (n : ℝ) ^ 3 * H.lambdaH ^ 2) ∧
    (Real.sqrt (∑ e : FullExcPool n, (poolAnticommWeight H e) ^ 2) ≤
      10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH) := by
  have hbd : ∀ e : FullExcPool n,
      0 ≤ poolAnticommWeight H e ∧ poolAnticommWeight H e ≤ 2 * H.lambdaH := by
    intro e
    unfold poolAnticommWeight FermionicObjective.lambdaH
    refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
    have hle : ∑ a ∈ Finset.univ.filter (fun a : H.ι =>
        ¬ Disjoint ((H.supp a).image modeOfMaj) (poolSuppModes e)), |H.coeff a| ≤
        ∑ a : H.ι, |H.coeff a| :=
      Finset.sum_le_univ_sum_of_nonneg fun a => abs_nonneg (H.coeff a)
    linarith
  have hop : ∀ e : FullExcPool n, ‖(poolCommOp H.mat e).mat‖ ≤ poolAnticommWeight H e := by
    intro e
    rcases poolExcOp_expansion e with ⟨r, β, supp, _, hexp, hsum, _, himg⟩
    have hF : poolCommOp H.mat e =
        ∑ l : Fin r, β l • hermCommutator (majoranaWordHerm n (supp l)) H.mat :=
      poolCommOp_exp_val_via_expansion H.mat e hexp
    have hHmat : H.mat.mat = ∑ a : H.ι, (H.coeff a : ℂ) • majoranaWord n (H.supp a) := by
      simp [FermionicObjective.mat, HermitianMat.mat_finset_sum]
    have hmat_eq : (poolCommOp H.mat e).mat =
        ∑ a : H.ι, (H.coeff a : ℂ) •
          ((-(Complex.I / 2 : ℂ)) •
            ∑ l : Fin r, (β l : ℂ) •
              (majoranaWord n (H.supp a) * majoranaWord n (supp l) -
               majoranaWord n (supp l) * majoranaWord n (H.supp a))) := by
      change H.mat.mat * (poolExcOp e - (poolExcOp e)ᴴ) - (poolExcOp e - (poolExcOp e)ᴴ) * H.mat.mat = _
      rw [hHmat, hexp, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_comm (-(Complex.I / 2 : ℂ)) (H.coeff a : ℂ), ← smul_sub, ← smul_sub]
      congr 2
      rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    rw [hmat_eq]
    have hterm_norm : ∀ a : H.ι,
        ‖(H.coeff a : ℂ) •
          ((-(Complex.I / 2 : ℂ)) •
            ∑ l : Fin r, (β l : ℂ) •
              (majoranaWord n (H.supp a) * majoranaWord n (supp l) -
               majoranaWord n (supp l) * majoranaWord n (H.supp a)))‖ ≤
        if ¬ Disjoint ((H.supp a).image modeOfMaj) (poolSuppModes e) then 2 * |H.coeff a| else 0 := by
      intro a
      by_cases hdisj : Disjoint ((H.supp a).image modeOfMaj) (poolSuppModes e)
      · simp only [hdisj, not_true_eq_false, ↓reduceIte]
        have hzero : ∀ l : Fin r,
            majoranaWord n (H.supp a) * majoranaWord n (supp l) -
              majoranaWord n (supp l) * majoranaWord n (H.supp a) = 0 := by
          intro l
          have hinter_empty : H.supp a ∩ supp l = ∅ := by
            ext k
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
            rintro ⟨hka, hkl⟩
            have hm1 : modeOfMaj k ∈ (H.supp a).image modeOfMaj := Finset.mem_image_of_mem _ hka
            have hm2 : modeOfMaj k ∈ poolSuppModes e := by
              rw [← himg l]; exact Finset.mem_image_of_mem _ hkl
            exact Finset.disjoint_left.mp hdisj hm1 hm2
          have hcomm := majoranaWord_even_comm (Or.inl (H.supp_even a))
            (by rw [hinter_empty]; exact ⟨0, rfl⟩)
          rw [hcomm, sub_self]
        simp [hzero]
      · simp only [hdisj, not_false_eq_true, ↓reduceIte]
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_neg, norm_div,
          Complex.norm_I, Complex.norm_ofNat]
        have hsum_le : ‖∑ l : Fin r, (β l : ℂ) •
            (majoranaWord n (H.supp a) * majoranaWord n (supp l) -
             majoranaWord n (supp l) * majoranaWord n (H.supp a))‖ ≤ 4 := by
          calc ‖∑ l : Fin r, (β l : ℂ) •
                  (majoranaWord n (H.supp a) * majoranaWord n (supp l) -
                   majoranaWord n (supp l) * majoranaWord n (H.supp a))‖
              ≤ ∑ l : Fin r, ‖(β l : ℂ) •
                  (majoranaWord n (H.supp a) * majoranaWord n (supp l) -
                   majoranaWord n (supp l) * majoranaWord n (H.supp a))‖ := norm_sum_le _ _
            _ ≤ ∑ l : Fin r, |β l| * 2 := by
                refine Finset.sum_le_sum fun l _ => ?_
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
                have hW1 : ‖majoranaWord n (H.supp a)‖ ≤ 1 := by
                  have hu : majoranaWord n (H.supp a) ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
                    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
                      (majoranaWord_hermitian n _).eq, majoranaWord_sq_one]
                  exact unitary_l2_opNorm_le_one hu
                have hW2 : ‖majoranaWord n (supp l)‖ ≤ 1 := by
                  have hu : majoranaWord n (supp l) ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
                    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
                      (majoranaWord_hermitian n _).eq, majoranaWord_sq_one]
                  exact unitary_l2_opNorm_le_one hu
                have hcomm_bd : ‖majoranaWord n (H.supp a) * majoranaWord n (supp l) -
                    majoranaWord n (supp l) * majoranaWord n (H.supp a)‖ ≤ 2 := by
                  have h1 : ‖majoranaWord n (H.supp a) * majoranaWord n (supp l)‖ ≤ 1 :=
                    (Matrix.l2_opNorm_mul _ _).trans (by
                      nlinarith [norm_nonneg (majoranaWord n (H.supp a)),
                        norm_nonneg (majoranaWord n (supp l))])
                  have h2 : ‖majoranaWord n (supp l) * majoranaWord n (H.supp a)‖ ≤ 1 :=
                    (Matrix.l2_opNorm_mul _ _).trans (by
                      nlinarith [norm_nonneg (majoranaWord n (H.supp a)),
                        norm_nonneg (majoranaWord n (supp l))])
                  exact (norm_sub_le _ _).trans (by linarith)
                exact mul_le_mul_of_nonneg_left hcomm_bd (abs_nonneg _)
            _ = (∑ l : Fin r, |β l|) * 2 := (Finset.sum_mul _ _ _).symm
            _ = 4 := by rw [hsum]; norm_num
        nlinarith [abs_nonneg (H.coeff a)]
    calc ‖∑ a : H.ι, (H.coeff a : ℂ) •
            ((-(Complex.I / 2 : ℂ)) •
              ∑ l : Fin r, (β l : ℂ) •
                (majoranaWord n (H.supp a) * majoranaWord n (supp l) -
                 majoranaWord n (supp l) * majoranaWord n (H.supp a)))‖
        ≤ ∑ a : H.ι, ‖(H.coeff a : ℂ) •
            ((-(Complex.I / 2 : ℂ)) •
              ∑ l : Fin r, (β l : ℂ) •
                (majoranaWord n (H.supp a) * majoranaWord n (supp l) -
                 majoranaWord n (supp l) * majoranaWord n (H.supp a)))‖ := norm_sum_le _ _
      _ ≤ ∑ a : H.ι, (if ¬ Disjoint ((H.supp a).image modeOfMaj) (poolSuppModes e)
            then 2 * |H.coeff a| else 0) := Finset.sum_le_sum fun a _ => hterm_norm a
      _ = poolAnticommWeight H e := by
          unfold poolAnticommWeight
          rw [Finset.mul_sum, Finset.sum_filter]
  have hl1 : ∑ e : FullExcPool n, poolAnticommWeight H e ≤ 48 * (n : ℝ) ^ 3 * H.lambdaH := by
    unfold poolAnticommWeight FermionicObjective.lambdaH
    simp_rw [← Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    calc 2 * ∑ a : H.ι, ∑ e : FullExcPool n,
            (if ¬ Disjoint ((H.supp a).image modeOfMaj) (poolSuppModes e) then |H.coeff a| else 0)
        = 2 * ∑ a : H.ι,
            ((Finset.univ.filter (fun e : FullExcPool n =>
              ¬ Disjoint ((H.supp a).image modeOfMaj) (poolSuppModes e))).card : ℝ) * |H.coeff a| := by
          congr 1; refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ∑ a : H.ι, (24 * (n : ℝ) ^ 3) * |H.coeff a| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
          have hcard_meet :
              (Finset.univ.filter (fun e : FullExcPool n =>
                ¬ Disjoint ((H.supp a).image modeOfMaj) (poolSuppModes e))).card ≤ 24 * n ^ 3 := by
            have hsub : Finset.univ.filter (fun e : FullExcPool n =>
                ¬ Disjoint ((H.supp a).image modeOfMaj) (poolSuppModes e)) ⊆
                ((H.supp a).image modeOfMaj).biUnion
                  (fun m => Finset.univ.filter (fun e : FullExcPool n => m ∈ poolSuppModes e)) := by
              intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at he
              rcases he with ⟨m, hm1, hm2⟩
              exact Finset.mem_biUnion.mpr ⟨m, hm1, by simp [hm2]⟩
            calc _ ≤ (((H.supp a).image modeOfMaj).biUnion
                    (fun m => Finset.univ.filter (fun e : FullExcPool n => m ∈ poolSuppModes e))).card :=
                  Finset.card_le_card hsub
              _ ≤ ∑ m ∈ (H.supp a).image modeOfMaj,
                    (Finset.univ.filter (fun e : FullExcPool n => m ∈ poolSuppModes e)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _m ∈ (H.supp a).image modeOfMaj, (6 * n ^ 3) :=
                  Finset.sum_le_sum fun m _ => card_pool_containing_mode_le hn m
              _ = ((H.supp a).image modeOfMaj).card * (6 * n ^ 3) := by simp
              _ ≤ (H.supp a).card * (6 * n ^ 3) :=
                  Nat.mul_le_mul_right _ Finset.card_image_le
              _ ≤ 4 * (6 * n ^ 3) := Nat.mul_le_mul_right _ (H.supp_card_le a)
              _ = 24 * n ^ 3 := by ring
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_meet) (abs_nonneg _)
      _ = 48 * (n : ℝ) ^ 3 * ∑ a : H.ι, |H.coeff a| := by
          rw [← Finset.mul_sum]; ring
  have hl2_sq : ∑ e : FullExcPool n, (poolAnticommWeight H e) ^ 2 ≤
      96 * (n : ℝ) ^ 3 * H.lambdaH ^ 2 := by
    calc ∑ e : FullExcPool n, (poolAnticommWeight H e) ^ 2
        ≤ ∑ e : FullExcPool n, (2 * H.lambdaH) * poolAnticommWeight H e := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hbd e).2 (hbd e).1
      _ = (2 * H.lambdaH) * ∑ e : FullExcPool n, poolAnticommWeight H e :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * H.lambdaH) * (48 * (n : ℝ) ^ 3 * H.lambdaH) :=
          mul_le_mul_of_nonneg_left hl1 (mul_nonneg (by norm_num) H.lambdaH_nonneg)
      _ = 96 * (n : ℝ) ^ 3 * H.lambdaH ^ 2 := by ring
  have hl2 : Real.sqrt (∑ e : FullExcPool n, (poolAnticommWeight H e) ^ 2) ≤
      10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH := by
    have hrhs_sq : (10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH) ^ 2 =
        100 * (n : ℝ) ^ 3 * H.lambdaH ^ 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      calc (10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH) ^ 2
          = 100 * (n : ℝ) ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 * H.lambdaH ^ 2 := by ring
        _ = 100 * (n : ℝ) ^ 2 * (n : ℝ) * H.lambdaH ^ 2 := by rw [Real.sq_sqrt hn0]
        _ = 100 * (n : ℝ) ^ 3 * H.lambdaH ^ 2 := by ring
    have hle100 : ∑ e : FullExcPool n, (poolAnticommWeight H e) ^ 2 ≤
        (10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH) ^ 2 := by
      rw [hrhs_sq]
      have hnn : 0 ≤ (n : ℝ) ^ 3 * H.lambdaH ^ 2 := by positivity
      linarith [hl2_sq]
    calc Real.sqrt (∑ e : FullExcPool n, (poolAnticommWeight H e) ^ 2)
        ≤ Real.sqrt ((10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH) ^ 2) := Real.sqrt_le_sqrt hle100
      _ = 10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH :=
          Real.sqrt_sq (by have := H.lambdaH_nonneg; positivity)
  exact ⟨hbd, hop, hl1, hl2_sq, hl2⟩

/-- **Table 3 Large-Batch Upper Bound (`table3_large_batch_ub_of_tomo`, `app_gradients.tex:120–127`,
    `app_extensions.tex:370`):**
    For any `n ≥ 2`, any even ≤2-body `FermionicObjective n` with `λ_H > 0`, accuracy `ε > 0`
    with `L = λ_H / ε > 1/4`, and failure probability `0 < δ < 1/2`, pulling back
    `GeneralTomoOracle.estimateRetained` through the concrete reversed-shift flag isometry
    mixture (`revShiftFlagIso`, `direct_reverse_shift_identity`) yields ONE state-independent
    `AdaptiveBatchProtocol (QubitVec n) (FullExcPool n → ℝ) B` using at most
    `O(L^2 log^4 n log(n / δ))` trial copies along every transcript in batches `O(L^2 log^4 n)`
    that simultaneously estimates every commutator derivative `⟨[H, F_e - F_e†]⟩_ρ` within `ε`
    with Born-rule probability `≥ 1 - δ` on EVERY unknown `n`-qubit state `ρ`. -/
theorem table3_large_batch_ub_of_tomo (gtomo : GeneralTomoOracle)
    {n : ℕ} (hn : 2 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL_gt : 1 / 4 < H.lambdaH / ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let L := H.lambdaH / ε
    ∃ (B : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (FullExcPool n → ℝ) B),
      (∀ τ : P.Transcript,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
          (268912 * gtomo.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ)) ∧
      (B : ℝ) ≤ (38416 * gtomo.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ e : FullExcPool n, |AdaptiveBatchProtocol.transcriptOut τ e - ρ.exp_val (poolCommOp H.mat e)| ≤ ε) := by
  intro L
  -- Step 1: Express `H.mat` as a Pauli sum with exact same `ℓ₁` norm `H.lambdaH` to invoke `direct_reverse_shift_identity`.
  have hH_terms : ∀ a : H.ι, ∃ (σ : ℝ) (P : PauliString n),
      (σ = 1 ∨ σ = -1) ∧ majoranaWord n (H.supp a) = (σ : ℂ) • pauliMat P :=
    fun a => majoranaWord_eq_sign_pauliMat n (H.supp a)
  choose σH PH hσH hWH using hH_terms
  let T_H := Fintype.card H.ι
  let eι : Fin T_H ≃ H.ι := (Fintype.equivFin H.ι).symm
  let cP : Fin T_H → ℝ := fun k => H.coeff (eι k) * σH (eι k)
  let PP : Fin T_H → PauliString n := fun k => PH (eι k)
  have hlam_eq : ∑ k : Fin T_H, |cP k| = H.lambdaH := by
    unfold cP FermionicObjective.lambdaH
    have habs : ∀ k : Fin T_H, |H.coeff (eι k) * σH (eι k)| = |H.coeff (eι k)| := fun k => by
      rw [abs_mul]
      rcases hσH (eι k) with h1 | h1 <;> simp [h1]
    simp_rw [habs]
    exact Equiv.sum_comp eι (fun a => |H.coeff a|)
  have hlam_pos : 0 < ∑ k : Fin T_H, |cP k| := by rwa [hlam_eq]
  have hH_eq : (0 : ℝ) • (1 : HermitianMat (QubitVec n) ℂ) +
      ∑ k : Fin T_H, cP k • pauliHerm (PP k) = H.mat := by
    rw [zero_smul, zero_add]
    apply HermitianMat.ext_iff.mpr
    rw [HermitianMat.mat_finset_sum]
    simp only [FermionicObjective.mat, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
      pauliHerm_mat, majoranaWordHerm_mat]
    rw [← Equiv.sum_comp eι (fun a => H.coeff a • majoranaWord n (H.supp a))]
    refine Finset.sum_congr rfl fun k _ => ?_
    ext x y
    simp only [cP, PP, hWH (eι k), Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  -- Step 2: Expand every `e : FullExcPool n` into `r_e ≤ 8` Majorana words and flatten into `M_tot = 8 * K`.
  choose rE βE suppE hrE hexpE hsumE _ _ using fun e : FullExcPool n => poolExcOp_expansion e
  let K := Fintype.card (FullExcPool n)
  let ePool : Fin K ≃ FullExcPool n := (Fintype.equivFin (FullExcPool n)).symm
  let slotSupp : Fin K → Fin 8 → Finset (Fin (2 * n)) := fun j t =>
    if ht : t.val < rE (ePool j) then suppE (ePool j) ⟨t.val, ht⟩ else ∅
  let slotBeta : Fin K → Fin 8 → ℝ := fun j t =>
    if ht : t.val < rE (ePool j) then βE (ePool j) ⟨t.val, ht⟩ else 0
  have hK_pos : 1 ≤ K := by
    have hs0 : SingleExcIdx n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    have : Nonempty (FullExcPool n) := ⟨Sum.inl hs0⟩
    exact Fintype.card_pos
  let M_tot := K * 8
  have hM_ge2 : 2 ≤ M_tot := by dsimp only [M_tot]; omega
  let eFlat : Fin M_tot ≃ Fin K × Fin 8 := finProdFinEquiv.symm
  let baseObs : Fin M_tot → HermitianMat (QubitVec n) ℂ := fun idx =>
    majoranaWordHerm n (slotSupp (eFlat idx).1 (eFlat idx).2)
  let liftedObs : Fin M_tot → HermitianMat (QubitVec (n + 1)) ℂ := fun idx =>
    liftFlagHerm (negYFlagOp (baseObs idx))
  let liftedBE : Fin M_tot → Matrix (QubitVec 0 × QubitVec (n + 1)) (QubitVec 0 × QubitVec (n + 1)) ℂ :=
    fun idx => liftFlagBlockEnc (unitaryZeroAncBlockEnc (baseObs idx).mat)
  have hlifted_norm : ∀ idx : Fin M_tot, ‖(liftedObs idx).mat‖ ≤ 1 := fun idx => by
    have hbase_u : (baseObs idx).mat ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (baseObs idx).H.eq]
      exact majoranaWord_sq_one n _
    exact ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (unitary_l2_opNorm_le_one hbase_u)
  have hlifted_BE : ∀ idx : Fin M_tot, IsBlockEncoding (liftedBE idx) (liftedObs idx).mat 1 0 := fun idx =>
    liftFlagBlockEnc_isBlockEncoding (baseObs idx) _
      (unitaryZeroAncBlockEnc_isBlockEncoding (baseObs idx) (majoranaWord_sq_one n _))
  -- Step 3: Obtain ONE state-independent tomography protocol on `n + 1` qubits at precision `η = 1 / (4 L)`,
  -- and pull it back through the concrete reversed-shift isometry mixture + linear post-processing!
  let η : ℝ := 1 / (4 * L)
  have hL_pos : 0 < L := div_pos hlam hε
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η < 1 := by
    dsimp only [η]
    rw [div_lt_one (by positivity : 0 < 4 * L)]
    linarith [hL_gt]
  rcases gtomo.estimateRetained (n + 1) M_tot 0 0 hM_ge2 le_rfl liftedObs hlifted_norm
      liftedBE hlifted_BE η δ hη0 hη1 hδ0 hδ1 with
    ⟨B, rawProt, hN_bd, hB_bd, hacc⟩
  let postProc : (Fin M_tot → ℝ) → FullExcPool n → ℝ := fun raw e =>
    let j := ePool.symm e
    ∑ t : Fin 8, slotBeta j t * (H.lambdaH * raw (eFlat.symm (j, t)))
  let P_tot : AdaptiveBatchProtocol (QubitVec n) (FullExcPool n → ℝ) B :=
    pullbackProtocol (revShiftJointDist cP hlam_pos) (revShiftFlagIso cP PP)
      (revShiftFlagIso_isometry cP PP) postProc rawProt
  -- Bound `paperLog M_tot ≤ 7 * paperLog n` and `paperLog (M_tot / δ) ≤ 7 * paperLog (n / δ)`.
  have hM_le : (M_tot : ℝ) ≤ 8 * (n : ℝ) ^ 4 := by
    have hK_le : K ≤ n ^ 4 := card_fullExcPool_le n (by omega)
    have : M_tot ≤ 8 * n ^ 4 := by dsimp only [M_tot]; omega
    exact_mod_cast this
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_n : 1 ≤ paperLog (n : ℝ) := paperLog_ge_one _
  have hlog_M : paperLog (M_tot : ℝ) ≤ 7 * paperLog (n : ℝ) := by
    have h1 : paperLog (M_tot : ℝ) ≤ paperLog (8 * (n : ℝ) ^ 4) :=
      paperLog_mono (by positivity) hM_le
    have h2 : paperLog (8 * (n : ℝ) ^ 4) ≤ paperLog 8 + paperLog ((n : ℝ) ^ 4) :=
      paperLog_mul_le (by norm_num) (by have h1 : (1 : ℝ) ≤ (n : ℝ) := (by linarith); exact one_le_pow₀ h1)
    have hlog8 : paperLog 8 = 3 := by
      rw [paperLog_eq_logb (by norm_num), show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have hlog_n4 : paperLog ((n : ℝ) ^ 4) ≤ 4 * paperLog (n : ℝ) := by
      simpa using paperLog_pow_le (by linarith : (1 : ℝ) ≤ (n : ℝ)) 4
    linarith
  have hlog_Mδ : paperLog ((M_tot : ℝ) / δ) ≤ 7 * paperLog ((n : ℝ) / δ) := by
    have hdiv_le : (M_tot : ℝ) / δ ≤ 8 * (n : ℝ) ^ 3 * ((n : ℝ) / δ) := by
      have : 8 * (n : ℝ) ^ 3 * ((n : ℝ) / δ) = 8 * (n : ℝ) ^ 4 / δ := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hM_le hδ0.le
    have h1 : paperLog ((M_tot : ℝ) / δ) ≤ paperLog (8 * (n : ℝ) ^ 3 * ((n : ℝ) / δ)) :=
      paperLog_mono (by positivity) hdiv_le
    have hn_div_ge : (1 : ℝ) ≤ (n : ℝ) / δ := by
      rw [one_le_div hδ0]; linarith
    have h8n3_ge : (1 : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    have h2 : paperLog (8 * (n : ℝ) ^ 3 * ((n : ℝ) / δ)) ≤
        paperLog (8 * (n : ℝ) ^ 3) + paperLog ((n : ℝ) / δ) :=
      paperLog_mul_le h8n3_ge hn_div_ge
    have h3 : paperLog (8 * (n : ℝ) ^ 3) ≤ paperLog 8 + paperLog ((n : ℝ) ^ 3) :=
      paperLog_mul_le (by norm_num) (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (n : ℝ)))
    have hlog8 : paperLog 8 = 3 := by
      rw [paperLog_eq_logb (by norm_num), show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have hlog_n3 : paperLog ((n : ℝ) ^ 3) ≤ 3 * paperLog (n : ℝ) := by
      simpa using paperLog_pow_le (by linarith : (1 : ℝ) ≤ (n : ℝ)) 3
    have hmono_n : paperLog (n : ℝ) ≤ paperLog ((n : ℝ) / δ) :=
      paperLog_mono (by linarith) (by
        rw [le_div_iff₀ hδ0]
        nlinarith)
    have hlog_nd_ge : 1 ≤ paperLog ((n : ℝ) / δ) := paperLog_ge_one _
    linarith
  have hη_inv : η⁻¹ = 4 * L := by dsimp only [η]; simp
  refine ⟨B, P_tot, ?_, ?_, ?_⟩
  · -- Copy bound along every transcript: `16 * 7^4 * 7 = 268912`.
    intro τ
    rcases pullbackProtocol_copies (revShiftJointDist cP hlam_pos) (revShiftFlagIso cP PP)
      (revShiftFlagIso_isometry cP PP) postProc rawProt τ with ⟨τ₀, hτ_eq⟩
    rw [hτ_eq]
    have hpow4 : (paperLog (M_tot : ℝ)) ^ 4 ≤ (7 * paperLog (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (paperLog_pos _).le hlog_M 4
    have hC := gtomo.constC_pos.le
    have hL0 : 0 ≤ L := hL_pos.le
    have h4L : 0 ≤ gtomo.constC * (4 * L) ^ 2 := by positivity
    have hlogM0 : 0 ≤ (paperLog (M_tot : ℝ)) ^ 4 := pow_nonneg (paperLog_pos _).le 4
    calc (AdaptiveBatchProtocol.transcriptCopies τ₀ : ℝ)
        ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M_tot : ℝ)) ^ 4 * paperLog ((M_tot : ℝ) / δ) := hN_bd τ₀
      _ = gtomo.constC * (4 * L) ^ 2 * (paperLog (M_tot : ℝ)) ^ 4 * paperLog ((M_tot : ℝ) / δ) := by
          rw [hη_inv]
      _ ≤ gtomo.constC * (4 * L) ^ 2 * (7 * paperLog (n : ℝ)) ^ 4 * (7 * paperLog ((n : ℝ) / δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow4 h4L) hlog_Mδ (paperLog_pos _).le (by positivity)
      _ = (268912 * gtomo.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) := by ring
  · -- Batch bound: `16 * 7^4 = 38416`.
    have hpow4 : (paperLog (M_tot : ℝ)) ^ 4 ≤ (7 * paperLog (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (paperLog_pos _).le hlog_M 4
    have hC := gtomo.constC_pos.le
    calc (B : ℝ)
        ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M_tot : ℝ)) ^ 4 := hB_bd
      _ = gtomo.constC * (4 * L) ^ 2 * (paperLog (M_tot : ℝ)) ^ 4 := by rw [hη_inv]
      _ ≤ gtomo.constC * (4 * L) ^ 2 * (7 * paperLog (n : ℝ)) ^ 4 := by gcongr
      _ = (38416 * gtomo.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 := by ring
  · -- Simultaneous Born-rule accuracy `≥ 1 - δ` for EVERY `ρ : MState (QubitVec n)`.
    intro ρ
    have hrev := direct_reverse_shift_identity (0 : ℝ) cP PP hlam_pos ρ
    let sigmaFlag : MState (Qubit × QubitVec n) := revShiftFlagState cP PP hlam_pos ρ
    have hSigma_exp : ∀ D : HermitianMat (QubitVec n) ℂ,
        sigmaFlag.exp_val (negYFlagOp D) = gradDir H.mat ρ D / H.lambdaH := by
      intro D
      have h2 := hrev.2.1 D
      rwa [hH_eq, hlam_eq] at h2
    let E_ρ : (FullExcPool n → ℝ) → Prop := fun est =>
      ∀ e : FullExcPool n, |est e - ρ.exp_val (poolCommOp H.mat e)| ≤ ε
    have hpb : protocolEventProb P_tot ρ E_ρ =
        protocolEventProb rawProt (liftFlagState sigmaFlag) (fun raw => E_ρ (postProc raw)) := by
      have h1 := pullbackProtocol_event_prob (revShiftJointDist cP hlam_pos) (revShiftFlagIso cP PP)
        (revShiftFlagIso_isometry cP PP) postProc rawProt ρ E_ρ
      rwa [← liftFlagState_revShiftFlagState_eq_isoMixture cP PP hlam_pos ρ] at h1
    change 1 - δ ≤ protocolEventProb P_tot ρ E_ρ
    rw [hpb]
    unfold protocolEventProb
    refine (hacc (liftFlagState sigmaFlag)).trans (probEvent_mono _ fun τ hx e => ?_)
    let j := ePool.symm e
    have he_eq : ePool j = e := ePool.apply_symm_apply e
    have htrue : ρ.exp_val (poolCommOp H.mat e) =
        ∑ t : Fin 8, slotBeta j t * (H.lambdaH * (liftFlagState sigmaFlag).exp_val (liftedObs (eFlat.symm (j, t)))) := by
      have hcomm := poolCommOp_exp_val_via_expansion H.mat e (hexpE e)
      rw [hcomm, MState.exp_val, inner_sum]
      have hsum8 : ∑ t : Fin 8, slotBeta j t *
            (H.lambdaH * (liftFlagState sigmaFlag).exp_val (liftedObs (eFlat.symm (j, t)))) =
          ∑ t : Fin 8, if ht : t.val < rE e then
            βE e ⟨t.val, ht⟩ * gradDir H.mat ρ (majoranaWordHerm n (suppE e ⟨t.val, ht⟩)) else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [liftedObs, baseObs]
        rw [Equiv.apply_symm_apply, liftFlagState_exp_val]
        dsimp only [slotBeta, slotSupp]
        rw [he_eq]
        by_cases ht : t.val < rE e
        · simp only [ht, ↓reduceDIte]
          have h1 : sigmaFlag.exp_val (negYFlagOp (majoranaWordHerm n (suppE e ⟨t.val, ht⟩))) =
              gradDir H.mat ρ (majoranaWordHerm n (suppE e ⟨t.val, ht⟩)) / H.lambdaH := hSigma_exp _
          rw [h1, mul_div_cancel₀ _ hlam.ne']
        · simp only [ht, ↓reduceDIte, zero_mul]
      rw [hsum8]
      symm
      have hflt : (∑ t : Fin 8, if ht : t.val < rE e then
            βE e ⟨t.val, ht⟩ * gradDir H.mat ρ (majoranaWordHerm n (suppE e ⟨t.val, ht⟩)) else 0) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin 8 => t.val < rE e),
            (if ht : t.val < rE e then
              βE e ⟨t.val, ht⟩ * gradDir H.mat ρ (majoranaWordHerm n (suppE e ⟨t.val, ht⟩)) else 0) :=
        (Finset.sum_filter_of_ne fun t _ hne => by by_contra h; exact hne (by simp [h])).symm
      rw [hflt]
      have hbij : ∑ t ∈ Finset.univ.filter (fun t : Fin 8 => t.val < rE e),
            (if ht : t.val < rE e then
              βE e ⟨t.val, ht⟩ * gradDir H.mat ρ (majoranaWordHerm n (suppE e ⟨t.val, ht⟩)) else 0) =
          ∑ l : Fin (rE e), βE e l * gradDir H.mat ρ (majoranaWordHerm n (suppE e l)) := by
        refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin (rE e)))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun l _ => ⟨⟨l.val, lt_of_lt_of_le l.isLt (hrE e)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, Fin.ext rfl⟩)
          (fun t ht => by simp only [(Finset.mem_filter.mp ht).2, ↓reduceDIte])
      rw [hbij]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_smul_right]; rfl
    have hbeta_sum : ∑ t : Fin 8, |slotBeta j t| = 2 := by
      have h1 : ∑ t : Fin 8, |slotBeta j t| =
          ∑ t ∈ Finset.univ.filter (fun t : Fin 8 => t.val < rE e),
            (if ht : t.val < rE e then |βE e ⟨t.val, ht⟩| else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [slotBeta]
        rw [he_eq]
        by_cases ht : t.val < rE e <;> simp [ht]
      rw [h1]
      have hbij : ∑ t ∈ Finset.univ.filter (fun t : Fin 8 => t.val < rE e),
            (if ht : t.val < rE e then |βE e ⟨t.val, ht⟩| else 0) =
          ∑ l : Fin (rE e), |βE e l| := by
        refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin (rE e)))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun l _ => ⟨⟨l.val, lt_of_lt_of_le l.isLt (hrE e)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, Fin.ext rfl⟩)
          (fun t ht => by simp only [(Finset.mem_filter.mp ht).2, ↓reduceDIte])
      rw [hbij, hsumE e]
    have hdiff : postProc (AdaptiveBatchProtocol.transcriptOut τ) e - ρ.exp_val (poolCommOp H.mat e) =
        ∑ t : Fin 8, slotBeta j t * H.lambdaH *
          (AdaptiveBatchProtocol.transcriptOut τ (eFlat.symm (j, t)) -
            (liftFlagState sigmaFlag).exp_val (liftedObs (eFlat.symm (j, t)))) := by
      rw [htrue]
      dsimp only [postProc, j]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hdiff]
    calc |∑ t : Fin 8, slotBeta j t * H.lambdaH *
            (AdaptiveBatchProtocol.transcriptOut τ (eFlat.symm (j, t)) -
              (liftFlagState sigmaFlag).exp_val (liftedObs (eFlat.symm (j, t))))|
        ≤ ∑ t : Fin 8, |slotBeta j t * H.lambdaH *
            (AdaptiveBatchProtocol.transcriptOut τ (eFlat.symm (j, t)) -
              (liftFlagState sigmaFlag).exp_val (liftedObs (eFlat.symm (j, t))))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin 8, |slotBeta j t| * H.lambdaH * η := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos hlam]
          exact mul_le_mul_of_nonneg_left (hx (eFlat.symm (j, t))) (mul_nonneg (abs_nonneg _) hlam.le)
      _ = (∑ t : Fin 8, |slotBeta j t|) * (H.lambdaH * η) := by
          simp_rw [mul_assoc, ← Finset.sum_mul]
      _ = 2 * (H.lambdaH * η) := by rw [hbeta_sum]
      _ = ε / 2 := by
          dsimp only [η, L]
          have hlam_ne : H.lambdaH ≠ 0 := hlam.ne'
          have hε_ne : ε ≠ 0 := hε.ne'
          field_simp [hlam_ne, hε_ne]
          ring
      _ ≤ ε := by linarith

end FullPoolAndTable3

/-! ### 3. Corollary L.1: Residual-Amplified Gradient Estimation & Product-Formula Pauli Paths
    (`thm:adapt-uccsd`, `app_extensions.tex:86–320`) -/

section CorollaryL1

/-! #### 3.1 Distribution, Logarithm, Calibration & Continuous-Grid Helpers -/

lemma probEvent_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (p : ProbDistribution α) (E : β → Prop) [DecidablePred E]
    [DecidablePred (fun x => E (g x))] :
    probEvent (probMap g p) E = probEvent p (fun x => E (g x)) := by
  rw [probEvent_eq_expect, probExpect_map, probEvent_eq_expect]
  unfold probExpect
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : E (g x) <;> simp [h]

lemma unitaryConjState_pure {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (ψ : Ket d) :
    unitaryConjState U hU (MState.pure ψ) = MState.pure (unitaryMulKet U hU ψ) := by
  apply MState.ext
  apply HermitianMat.ext_iff.mpr
  ext a b
  have hL : (unitaryConjState U hU (MState.pure ψ)).m a b =
      ∑ k : d, (∑ l : d, U a l * (ψ l * star (ψ k))) * star (U b k) := by
    simp only [unitaryConjState_m, Matrix.mul_apply, Matrix.conjTranspose_apply, MState.pure_apply,
      Complex.star_def]
  have hR : (MState.pure (unitaryMulKet U hU ψ)).m a b =
      (∑ l : d, U a l * ψ l) * star (∑ k : d, U b k * ψ k) := by
    simp only [MState.pure_apply, Complex.star_def]
    rfl
  change (unitaryConjState U hU (MState.pure ψ)).m a b = (MState.pure (unitaryMulKet U hU ψ)).m a b
  rw [hL, hR, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [star_mul]; ring

private lemma add_le_one_add_bound {a b c₁ c₂ C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x)
    (h1 : a ≤ c₁ * x) (h2 : b ≤ c₂ * C * x) {K : ℝ} (hK1 : c₁ ≤ K) (hK2 : c₂ ≤ K) :
    a + b ≤ K * (1 + C) * x := by
  have hL : c₁ * x + c₂ * C * x ≤ K * x + K * C * x :=
    add_le_add (mul_le_mul_of_nonneg_right hK1 hx)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 hC) hx)
  linarith

private lemma le_one_add_bound {a c₁ C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x)
    (h1 : a ≤ c₁ * x) {K : ℝ} (hK1 : c₁ ≤ K) (hK0 : 0 ≤ K) :
    a ≤ K * (1 + C) * x := by
  have h2 : c₁ * x ≤ K * x := mul_le_mul_of_nonneg_right hK1 hx
  have h3 : 0 ≤ K * C * x := mul_nonneg (mul_nonneg hK0 hC) hx
  linarith

/-- Point mass on `Fin 1`. -/
def finDirac0 : ProbDistribution (Fin 1) :=
  ProbDistribution.mk' (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (by simp)

/-- Uniform distribution on `Fin N` for `0 < N`. -/
def finUniformDist (N : ℕ) (hN : 0 < N) : ProbDistribution (Fin N) :=
  ProbDistribution.mk' (fun _ => ((N : ℝ)⁻¹)) (fun _ => by positivity) (by
    simp [mul_inv_cancel₀ (Nat.cast_pos (α := ℝ).mpr hN).ne'])

lemma finUniformDist_apply {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (finUniformDist N hN i : ℝ) = (N : ℝ)⁻¹ := rfl

lemma nat_clog_le_one_add_logb {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ 1 + Real.logb 2 (m : ℝ) := by
  by_cases h1 : m = 1
  · subst h1; simp
  · have hm_gt1 : 1 < m := by omega
    have hc_pos : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) hm_gt1
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hm_gt1
    have hltR : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ) := by exact_mod_cast hlt
    have hlog_lt : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.logb 2 (m : ℝ) := by
      have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hltR
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    linarith

lemma two_mul_clog_ceil_four_div_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ((2 * Nat.clog 2 (Nat.ceil (4 / δ)) + 1 : ℕ) : ℝ) ≤ 11 * paperLog (1 / δ) := by
  have h4δ_pos : (0 : ℝ) < 4 / δ := by positivity
  have h4δ_ge1 : (1 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hceil_pos : 1 ≤ Nat.ceil (4 / δ) := by
    exact_mod_cast h4δ_ge1.trans (Nat.le_ceil _)
  have hceil_le : (Nat.ceil (4 / δ) : ℝ) ≤ 8 / δ := by
    have hlt := Nat.ceil_lt_add_one h4δ_pos.le
    have h8 : 4 / δ + 4 / δ = 8 / δ := by ring
    linarith
  have hclog := nat_clog_le_one_add_logb hceil_pos
  have hlog_le : Real.logb 2 (Nat.ceil (4 / δ) : ℝ) ≤ 3 + Real.logb 2 (1 / δ) := by
    have h1 : Real.logb 2 (Nat.ceil (4 / δ) : ℝ) ≤ Real.logb 2 (8 * (1 / δ)) := by
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      have h8eq : 8 * (1 / δ) = 8 / δ := by ring
      rw [h8eq]; exact hceil_le
    rw [Real.logb_mul (by norm_num) (by positivity)] at h1
    have hlog8 : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    linarith
  have hpl_ge : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
  have hlog_le_pl : Real.logb 2 (1 / δ) ≤ paperLog (1 / δ) := le_max_right _ _
  push_cast
  linarith

lemma paperLog_four_mul_le {x : ℝ} (hx : 1 ≤ x) :
    paperLog (4 * x) ≤ 3 * paperLog x := by
  have h1 : paperLog (4 * x) ≤ paperLog 4 + paperLog x := paperLog_mul_le (by norm_num) hx
  have hlog4 : paperLog 4 = 2 := by
    rw [paperLog_eq_logb (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  have hge := paperLog_ge_one x
  linarith

lemma abs_clip0_half_sub_le {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |max 0 (min (1 / 2) u) - t| ≤ |u - t| := by
  by_cases h1 : u ≤ 1 / 2
  · rw [min_eq_right h1]
    by_cases h2 : 0 ≤ u
    · rw [max_eq_right h2]
    · push Not at h2
      rw [max_eq_left h2.le, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · push Not at h1
    rw [min_eq_left h1.le, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

lemma unitaryConjHerm_norm_le {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (Q : HermitianMat d ℂ) :
    ‖(unitaryConjHerm U Q).mat‖ ≤ ‖Q.mat‖ := by
  rw [unitaryConjHerm_mat]
  have hU_n : ‖U‖ ≤ 1 := unitary_l2_opNorm_le_one hU
  have hUd_u : Uᴴ ∈ Matrix.unitaryGroup d ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU
  have hUd_n : ‖Uᴴ‖ ≤ 1 := unitary_l2_opNorm_le_one hUd_u
  calc ‖U * Q.mat * Uᴴ‖
      ≤ ‖U * Q.mat‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖Q.mat‖) * ‖Uᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖Q.mat‖) * 1 := by gcongr
    _ = ‖Q.mat‖ := by ring

lemma gradDir_abs_le_Delta_of_norm_le_one {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ψ : Ket d) (Q : HermitianMat d ℂ) (hQ : ‖Q.mat‖ ≤ 1) :
    |gradDir H (MState.pure ψ) Q| ≤
      vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) := by
  have hres := (grad_residual_norm_identity H ψ).2.2.1.1 Q
  exact hres.trans (mul_le_of_le_one_left (vecNorm_nonneg _) hQ)

lemma tied_grad_abs_le_of_Delta {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι] {M : ℕ}
    (H : HermitianMat d ℂ) (ψ : Ket d) (Q : Fin M → HermitianMat d ℂ)
    (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1) (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix d d ℂ) (hV : ∀ s, V_suf s ∈ Matrix.unitaryGroup d ℂ)
    {T β : ℝ} (hT : 0 < T) (β_row : Fin M → ℝ) (hβ_row : ∑ j : Fin M, |β_row j| ≤ β) :
    |∑ j : Fin M, β_row j * (T * probExpect p_suf (fun s =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))| ≤
      β * T * vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) := by
  set Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  have hterm : ∀ j : Fin M,
      |probExpect p_suf (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j)))| ≤ Δ := by
    intro j
    unfold probExpect
    calc |∑ s : ι, (p_suf s : ℝ) * gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))|
        ≤ ∑ s : ι, |(p_suf s : ℝ) * gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : ι, (p_suf s : ℝ) * Δ := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul, abs_of_nonneg (prob_nonneg p_suf s)]
          exact mul_le_mul_of_nonneg_left
            (gradDir_abs_le_Delta_of_norm_le_one H ψ _ ((unitaryConjHerm_norm_le _ (hV s) _).trans (hQ j)))
            (prob_nonneg p_suf s)
      _ = Δ := by rw [← Finset.sum_mul, p_suf.normalized, one_mul]
  calc |∑ j : Fin M, β_row j * (T * probExpect p_suf (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))|
      ≤ ∑ j : Fin M, |β_row j * (T * probExpect p_suf (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin M, |β_row j| * (T * Δ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_pos hT]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hterm j) hT.le) (abs_nonneg _)
    _ = (∑ j : Fin M, |β_row j|) * (T * Δ) := by rw [← Finset.sum_mul]
    _ ≤ β * (T * Δ) := mul_le_mul_of_nonneg_right hβ_row (by positivity)
    _ = β * T * Δ := by ring

/-- Unified unconditional AND good-calibration properties of the least odd amplification order
    `k = 2 r + 1` and clamped scale estimate `f̃` (`app_extensions.tex:207–226, 255`). -/
lemma calib_least_odd_props {ε T β lamH Δ t_hat : ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hβ : 1 ≤ β) (hlam : 0 < lamH)
    (hΔ0 : 0 ≤ Δ) (hΔ_le : Δ ≤ lamH)
    (hA_gt : 1 < lamH / (ε / (2 * β * T)))
    (_ht_lo : 0 ≤ t_hat) (ht_hi : t_hat ≤ 1 / 2)
    (hbig : 1 / 4 < (lamH / (ε / (2 * β * T))) * t_hat) :
    let τ := ε / (2 * β * T)
    let A := lamH / τ
    let L := lamH * T / ε
    let x := max 1 (Δ * T / ε)
    let t := Real.arcsin (Δ / lamH) / Real.pi
    let r := Nat.ceil ((1 / (4 * t_hat) - 1) / 2)
    let k := 2 * r + 1
    let f_tilde := max (τ / 4) (min (2 * lamH) (lamH * calibRatio k t_hat))
    let y := Nat.ceil (f_tilde / τ)
    -- Unconditional bounds (valid even on calibration failure!):
    ((1 / 4 ≤ (k : ℝ) * t_hat ∧ (k : ℝ) * t_hat ≤ 3 / 4) ∧
     ((k : ℝ) < 3 * A) ∧
     (τ / 4 ≤ f_tilde ∧ f_tilde ≤ 2 * lamH) ∧
     (1 ≤ y ∧ (y : ℝ) ≤ 2 * A + 1)) ∧
    -- Sharper bounds on the good calibration event `|t_hat - t| ≤ 1 / (1024 * A)`:
    (|t_hat - t| ≤ 1 / (1024 * A) →
      (0 < Δ ∧ τ / 3 < Δ) ∧
      ((k : ℝ) ≤ 6 * β * (L / x)) ∧
      (1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t)) ∧
      (Δ ≤ lamH * calibRatio k t ∧ lamH * calibRatio k t ≤ 2 * Δ) ∧
      (f_tilde = lamH * calibRatio k t_hat ∧ |f_tilde - lamH * calibRatio k t| ≤ τ / 16) ∧
      ((y : ℝ) ≤ 6 * β * x)) := by
  intro τ A L x t r k f_tilde y
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  change 1 < A at hA_gt
  change 1 / 4 < A * t_hat at hbig
  have hA_pos : 0 < A := lt_trans zero_lt_one hA_gt
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ, L]
    have hβ0 : β ≠ 0 := by linarith
    field_simp [hε.ne', hT.ne', hβ0]
  have ht_pos : 0 < t_hat := by
    by_contra h
    push Not at h
    have : A * t_hat ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA_pos.le h
    linarith [hbig]
  have ht_gt : 1 / (4 * A) < t_hat := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * A)]
    linarith [hbig]
  -- Unconditional bounds on `r` and `k = 2 * r + 1`.
  have hk_lo : 1 / 4 ≤ (k : ℝ) * t_hat := by
    have hr_ge : (1 / (4 * t_hat) - 1) / 2 ≤ (r : ℝ) := Nat.le_ceil _
    have hk_ge : 1 / (4 * t_hat) ≤ (k : ℝ) := by
      dsimp only [k]; push_cast; linarith
    have h1 := mul_le_mul_of_nonneg_right hk_ge ht_pos.le
    have h2 : 1 / (4 * t_hat) * t_hat = 1 / 4 := by field_simp [ht_pos.ne']
    linarith
  have hr_min : ∀ r' < r, ((2 * r' + 1 : ℕ) : ℝ) * t_hat < 1 / 4 := by
    intro r' hr'
    have hlt : (r' : ℝ) < (1 / (4 * t_hat) - 1) / 2 := by
      by_contra hge
      push Not at hge
      have hceil : r ≤ r' := Nat.ceil_le.mpr hge
      omega
    have hk' : ((2 * r' + 1 : ℕ) : ℝ) < 1 / (4 * t_hat) := by
      push_cast; linarith
    have h1 := mul_lt_mul_of_pos_right hk' ht_pos
    have h2 : 1 / (4 * t_hat) * t_hat = 1 / 4 := by field_simp [ht_pos.ne']
    linarith
  have hk_hi : (k : ℝ) * t_hat ≤ 3 / 4 := by
    by_cases hr0 : r = 0
    · dsimp only [k]; rw [hr0]; simp; linarith [ht_hi]
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have h0 : ((2 * 0 + 1 : ℕ) : ℝ) * t_hat < 1 / 4 := hr_min 0 hr_pos
      have hp : ((2 * (r - 1) + 1 : ℕ) : ℝ) * t_hat < 1 / 4 := hr_min (r - 1) (by omega)
      have hcast : (k : ℝ) = ((2 * (r - 1) + 1 : ℕ) : ℝ) + 2 := by
        dsimp only [k]
        have : 2 * r + 1 = (2 * (r - 1) + 1) + 2 := by omega
        exact_mod_cast this
      rw [hcast]
      simp only [mul_zero, zero_add, Nat.cast_one, one_mul] at h0
      nlinarith
  have hk_lt_3A : (k : ℝ) < 3 * A := by
    have hinv : 1 / (4 * t_hat) < A := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * t_hat)]
      linarith [hbig]
    have hr_lt : (r : ℝ) < (A + 1) / 2 := by
      by_cases hnonpos : (1 / (4 * t_hat) - 1) / 2 ≤ 0
      · have hr0 : r = 0 := Nat.ceil_eq_zero.mpr hnonpos
        rw [hr0, Nat.cast_zero]; linarith
      · push Not at hnonpos
        have hlt := Nat.ceil_lt_add_one hnonpos.le
        linarith
    dsimp only [k]; push_cast; linarith [hA_gt]
  have hsin_kthat : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t_hat) := by
    have harg : Real.pi * (k : ℝ) * t_hat = Real.pi * ((k : ℝ) * t_hat) := by ring
    rw [harg]
    exact sin_pi_ge_half_of_mem (by linarith) (by linarith)
  have hR_le2 : calibRatio k t_hat ≤ 2 := by
    unfold calibRatio
    rw [div_le_iff₀ (by linarith : 0 < Real.sin (Real.pi * (k : ℝ) * t_hat))]
    have hsin_le1 : Real.sin (Real.pi * t_hat) ≤ 1 := Real.sin_le_one _
    linarith
  have hft_lo : τ / 4 ≤ f_tilde := le_max_left _ _
  have hft_hi : f_tilde ≤ 2 * lamH := by
    apply max_le
    · have : τ < lamH := (one_lt_div hτ).mp hA_gt
      linarith
    · exact min_le_left _ _
  have hy_ge1 : 1 ≤ y := by
    have : 0 < f_tilde / τ := by positivity
    exact Nat.ceil_pos.mpr this
  have hy_le : (y : ℝ) ≤ 2 * A + 1 := by
    have hdiv : f_tilde / τ ≤ 2 * A := by
      dsimp only [A]
      rw [show 2 * (lamH / τ) = 2 * lamH / τ by ring]
      exact div_le_div_of_nonneg_right hft_hi hτ.le
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ f_tilde / τ by positivity)
    linarith
  refine ⟨⟨⟨hk_lo, hk_hi⟩, hk_lt_3A, ⟨hft_lo, hft_hi⟩, ⟨hy_ge1, hy_le⟩⟩, ?_⟩
  -- Good calibration event bounds.
  intro hgood
  have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith) hA_gt hΔ0 hΔ_le hgood).2 hbig
  rcases hcal with ⟨hΔ_ge, h2lt, r₀, ⟨hr₀_ge, hr₀_min⟩, _, huIcc, hf_range, hft_err⟩
  -- Uniqueness of the least odd index: `r = r₀`.
  have hr_eq : r = r₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hr₀_min r hlt
      exact not_lt_of_ge hk_lo h1
    · have h1 := hr_min r₀ hgt
      exact not_lt_of_ge hr₀_ge h1
  subst hr_eq
  have hΔ_gt : τ / 3 < Δ := lt_of_lt_of_le h2lt hΔ_ge
  have hΔ_pos : 0 < Δ := lt_trans (by positivity) hΔ_gt
  have hsin_kt : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) :=
    (huIcc t Set.left_mem_uIcc).1
  -- Show `f_tilde = lamH * calibRatio k t_hat`.
  have hft_close : |lamH * calibRatio k t_hat - lamH * calibRatio k t| ≤ τ / 16 :=
    hft_err (lamH * calibRatio k t_hat) (by rw [sub_self, abs_zero]; positivity)
  have hft_ge_lo : τ / 4 ≤ lamH * calibRatio k t_hat := by
    have h1 := (abs_le.mp hft_close).1
    linarith [hf_range.1, hΔ_gt]
  have hft_le_hi : lamH * calibRatio k t_hat ≤ 2 * lamH := by
    have h1 := mul_le_mul_of_nonneg_left hR_le2 hlam.le
    linarith
  have hft_eq : f_tilde = lamH * calibRatio k t_hat := by
    dsimp only [f_tilde]
    rw [min_eq_right hft_le_hi, max_eq_right hft_ge_lo]
  -- Bound `k ≤ 6 * β * (L / x)`.
  have hk_bound : (k : ℝ) ≤ 6 * β * (L / x) := by
    by_cases hx1 : Δ * T / ε ≤ 1
    · have hx_eq : x = 1 := max_eq_left hx1
      rw [hx_eq, div_one]
      have : 3 * A = 6 * β * L := by rw [hA_eq]; ring
      linarith [hk_lt_3A]
    · push Not at hx1
      have hx_eq : x = Δ * T / ε := max_eq_right hx1.le
      have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
      have ht_ge : Δ / (Real.pi * lamH) ≤ t := by
        have hsin_eq : Real.sin (Real.pi * t) = Δ / lamH := by
          have harg : Real.pi * t = Real.arcsin (Δ / lamH) := mul_div_cancel₀ _ Real.pi_pos.ne'
          rw [harg, Real.sin_arcsin (by linarith [div_nonneg hΔ0 hlam.le]) ((div_le_one hlam).mpr hΔ_le)]
        have ht0 : 0 ≤ t := div_nonneg (Real.arcsin_nonneg.mpr (div_nonneg hΔ0 hlam.le)) Real.pi_pos.le
        have hsin_le : Real.sin (Real.pi * t) ≤ Real.pi * t := Real.sin_le (by positivity)
        rw [div_le_iff₀ (by positivity : 0 < Real.pi * lamH)]
        have : Δ ≤ lamH * (Real.pi * t) := by
          have := mul_le_mul_of_nonneg_left hsin_le hlam.le
          rw [hsin_eq, mul_div_cancel₀ _ hlam.ne'] at this
          exact this
        linarith
      have herr_le_half : 1 / (1024 * A) ≤ t / 2 := by
        have h1 : 1 / (1024 * A) = τ / (1024 * lamH) := by
          dsimp only [A]; field_simp [hτ.ne', hlam.ne']
        have h2 : τ / (1024 * lamH) ≤ 3 * Δ / (1024 * lamH) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith [hΔ_gt]
        have h3 : 3 * Δ / (1024 * lamH) ≤ Δ / (2 * Real.pi * lamH) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hcoef : 6 * Real.pi ≤ 1024 := by linarith [hpi_le]
          have hdl : 0 ≤ Δ * lamH := mul_nonneg hΔ_pos.le hlam.le
          have hmul := mul_le_mul_of_nonneg_right hcoef hdl
          linarith
        have h4 : Δ / (2 * Real.pi * lamH) ≤ t / 2 := by
          have := div_le_div_of_nonneg_right ht_ge (by norm_num : (0 : ℝ) ≤ 2)
          rwa [div_div, show Real.pi * lamH * 2 = 2 * Real.pi * lamH by ring] at this
        linarith
      have hthat_ge : t / 2 ≤ t_hat := by
        have := (abs_le.mp hgood).1
        linarith
      have hthat_ge2 : Δ / (2 * Real.pi * lamH) ≤ t_hat := by
        have h4 : Δ / (2 * Real.pi * lamH) ≤ t / 2 := by
          have := div_le_div_of_nonneg_right ht_ge (by norm_num : (0 : ℝ) ≤ 2)
          rwa [div_div, show Real.pi * lamH * 2 = 2 * Real.pi * lamH by ring] at this
        linarith
      have hk_le_lamΔ : (k : ℝ) ≤ 6 * (lamH / Δ) := by
        have hmul : (k : ℝ) * (Δ / (2 * Real.pi * lamH)) ≤ 3 / 4 :=
          (mul_le_mul_of_nonneg_left hthat_ge2 (Nat.cast_nonneg k)).trans hk_hi
        have hdiv : (k : ℝ) ≤ (3 / 4) * (2 * Real.pi * lamH / Δ) := by
          have hpos : 0 < Δ / (2 * Real.pi * lamH) := by positivity
          have h1 := (le_div_iff₀ hpos).mpr hmul
          have h2 : (3 / 4 : ℝ) / (Δ / (2 * Real.pi * lamH)) = (3 / 4) * (2 * Real.pi * lamH / Δ) := by
            field_simp [hΔ_pos.ne', Real.pi_pos.ne', hlam.ne']
          linarith
        have hcoeff : (3 / 4 : ℝ) * (2 * Real.pi) ≤ 6 := by linarith [hpi_le]
        calc (k : ℝ)
            ≤ (3 / 4) * (2 * Real.pi * lamH / Δ) := hdiv
          _ = ((3 / 4) * (2 * Real.pi)) * (lamH / Δ) := by ring
          _ ≤ 6 * (lamH / Δ) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      have hLx : L / x = lamH / Δ := by
        rw [hx_eq]; dsimp only [L]
        field_simp [hε.ne', hT.ne', hΔ_pos.ne']
      rw [hLx]
      have hnn : 0 ≤ lamH / Δ := by positivity
      have h1 := mul_le_mul_of_nonneg_right hβ hnn
      linarith [hk_le_lamΔ, h1]
  -- Bound `y ≤ 6 * β * x`.
  have hy_bound : (y : ℝ) ≤ 6 * β * x := by
    have hft_le : f_tilde ≤ 2 * Δ + τ / 16 := by
      rw [hft_eq]
      have := (abs_le.mp hft_close).2
      linarith [hf_range.2]
    have hdiv_le : f_tilde / τ ≤ 4 * β * x + 1 / 16 := by
      have hΔτ : 2 * Δ / τ = 4 * β * (Δ * T / ε) := by
        dsimp only [τ]
        have hβ0 : β ≠ 0 := by linarith
        field_simp [hε.ne', hT.ne', hβ0]; ring
      have h1 : f_tilde / τ ≤ (2 * Δ + τ / 16) / τ :=
        div_le_div_of_nonneg_right hft_le hτ.le
      have h2 : (2 * Δ + τ / 16) / τ = 2 * Δ / τ + 1 / 16 := by
        field_simp [hτ.ne']
      have hΔx : Δ * T / ε ≤ x := le_max_right _ _
      have hβ0 : 0 ≤ 4 * β := by linarith
      have h3 : 4 * β * (Δ * T / ε) ≤ 4 * β * x := mul_le_mul_of_nonneg_left hΔx hβ0
      linarith
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ f_tilde / τ by positivity)
    have hx_ge1 : 1 ≤ x := le_max_left _ _
    have hbx : 1 ≤ β * x := one_le_mul_of_one_le_of_one_le hβ hx_ge1
    linarith
  refine ⟨⟨hΔ_pos, hΔ_gt⟩, hk_bound, hsin_kt, hf_range, ⟨hft_eq, by rwa [hft_eq]⟩, hy_bound⟩

/-- **Continuous-Evolution Riemann-Grid Bias Bound (`app_extensions.tex:247–253`):**
    Discretizing `∫_{0}^{T} g(V_s Q V_s†) ds` (`V_s = exp(-i (T - s) H₀)`) on `N ≥ 1` uniform
    grid points `s_i = i T / N` incurs bias at most `2 T^2 Δ_H ‖H₀‖ / N`. -/
theorem continuous_suffix_grid_bias_le {d : Type} [Fintype d] [DecidableEq d]
    (H H₀ Q : HermitianMat d ℂ) (hQ : ‖Q.mat‖ ≤ 1)
    (ψ : Ket d) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    let ρ₀ := MState.pure ψ
    let E := ρ₀.exp_val H
    let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
    let V : ℝ → Matrix d d ℂ := fun s => unitaryEvol H₀ (T - s)
    let f : ℝ → ℝ := fun s => gradDir H ρ₀ (unitaryConjHerm (V s) Q)
    |(∫ s in (0 : ℝ)..T, f s) -
      T * probExpect (finUniformDist N hN) (fun i => f ((i.val : ℝ) * (T / (N : ℝ))))| ≤
      2 * T ^ 2 * Δ * ‖H₀.mat‖ / (N : ℝ) := by
  intro ρ₀ E Δ V f
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  -- Express `gradDir H ρ₀ D = Re(Tr(C * D))` for fixed `C = (i / 2)(H ρ₀ - ρ₀ H)`.
  let C : Matrix d d ℂ := (Complex.I / 2 : ℂ) • (H.mat * ρ₀.m - ρ₀.m * H.mat)
  have hgrad_eq : ∀ D : HermitianMat d ℂ, gradDir H ρ₀ D = ((C * D.mat).trace).re := by
    intro D
    unfold gradDir
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
      hermCommutator_mat]
    congr 1
    simp only [C, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    congr 1
    have h1 : (ρ₀.m * (D.mat * H.mat)).trace = (H.mat * ρ₀.m * D.mat).trace := by
      rw [Matrix.trace_mul_comm ρ₀.m (D.mat * H.mat), Matrix.mul_assoc,
        Matrix.trace_mul_comm D.mat (H.mat * ρ₀.m)]
    have h2 : (ρ₀.m * (H.mat * D.mat)).trace = (ρ₀.m * H.mat * D.mat).trace := by
      rw [Matrix.mul_assoc]
    rw [h1, h2]
  -- `unitaryConjHerm (V s) Q = heis H₀ (s - T) Q.mat`.
  have hheis_eq : ∀ s : ℝ, (unitaryConjHerm (V s) Q).mat = heis H₀ (s - T) Q.mat := by
    intro s
    simp only [unitaryConjHerm_mat, V, heis, unitaryEvol_conjTranspose]
    have hneg : -(s - T) = T - s := by ring
    have hneg2 : -(T - s) = s - T := by ring
    rw [hneg, hneg2]
  -- Derivative `D'(s) = i [H₀, V_s Q V_s†]` is Hermitian with norm `≤ 2 ‖H₀‖`.
  let D' : ℝ → HermitianMat d ℂ := fun s =>
    let A := unitaryConjHerm (V s) Q
    ⟨Complex.I • (H₀.mat * A.mat - A.mat * H₀.mat), by
      change (Complex.I • (H₀.mat * A.mat - A.mat * H₀.mat))ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, H₀.H.eq, A.H.eq, neg_smul, ← smul_neg]
      congr 1; abel⟩
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (gradDir H ρ₀ (D' s)) s := by
    intro s
    have h1 := (heis_deriv H₀ (s - T) Q.mat).scomp s ((hasDerivAt_id s).sub (hasDerivAt_const s T))
    have h2 : HasDerivAt (fun u : ℝ => heis H₀ (u - T) Q.mat) (D' s).mat s := by
      refine h1.congr_deriv ?_
      change ((1 - 0 : ℝ) : ℝ) • (Complex.I • (H₀.mat * heis H₀ (s - T) Q.mat - heis H₀ (s - T) Q.mat * H₀.mat)) =
        Complex.I • (H₀.mat * (unitaryConjHerm (V s) Q).mat - (unitaryConjHerm (V s) Q).mat * H₀.mat)
      rw [sub_zero, one_smul, hheis_eq s]
    have h3 := hasDerivAt_trace_mul_re C h2
    refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv ?_
    · dsimp only [f]; rw [hgrad_eq (unitaryConjHerm (V u) Q), hheis_eq u]
    · exact (hgrad_eq (D' s)).symm
  have hf_deriv_bound : ∀ s : ℝ, ‖gradDir H ρ₀ (D' s)‖ ≤ 2 * Δ * ‖H₀.mat‖ := by
    intro s
    rw [Real.norm_eq_abs]
    have hres := (grad_residual_norm_identity H ψ).2.2.1.1 (D' s)
    have hA_norm : ‖(unitaryConjHerm (V s) Q).mat‖ ≤ 1 :=
      (unitaryConjHerm_norm_le _ (unitaryEvol_unitary H₀ (T - s)) Q).trans hQ
    have hD'_norm : ‖(D' s).mat‖ ≤ 2 * ‖H₀.mat‖ := by
      change ‖Complex.I • (H₀.mat * (unitaryConjHerm (V s) Q).mat -
        (unitaryConjHerm (V s) Q).mat * H₀.mat)‖ ≤ 2 * ‖H₀.mat‖
      rw [norm_smul, Complex.norm_I, one_mul]
      calc ‖H₀.mat * (unitaryConjHerm (V s) Q).mat - (unitaryConjHerm (V s) Q).mat * H₀.mat‖
          ≤ ‖H₀.mat * (unitaryConjHerm (V s) Q).mat‖ + ‖(unitaryConjHerm (V s) Q).mat * H₀.mat‖ :=
            norm_sub_le _ _
        _ ≤ ‖H₀.mat‖ * ‖(unitaryConjHerm (V s) Q).mat‖ + ‖(unitaryConjHerm (V s) Q).mat‖ * ‖H₀.mat‖ :=
            add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
        _ ≤ ‖H₀.mat‖ * 1 + 1 * ‖H₀.mat‖ := by
            gcongr
        _ = 2 * ‖H₀.mat‖ := by ring
    calc |gradDir H ρ₀ (D' s)|
        ≤ ‖(D' s).mat‖ * Δ := hres
      _ ≤ (2 * ‖H₀.mat‖) * Δ := mul_le_mul_of_nonneg_right hD'_norm (vecNorm_nonneg _)
      _ = 2 * Δ * ‖H₀.mat‖ := by ring
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun s => (hf_deriv s).differentiableAt.continuousAt
  -- Lipschitz bound `|f s - f u| ≤ (2 Δ ‖H₀‖) * |s - u|` on `ℝ`.
  have hf_lip : ∀ s u : ℝ, |f s - f u| ≤ (2 * Δ * ‖H₀.mat‖) * |s - u| := by
    intro s u
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := fun x => gradDir H ρ₀ (D' x)) (s := Set.univ)
      (fun x _ => (hf_deriv x).hasDerivWithinAt)
      (fun x _ => hf_deriv_bound x)
      convex_univ (Set.mem_univ u) (Set.mem_univ s)
    simpa [Real.norm_eq_abs] using hmv
  -- Decompose `∫_0^T f` over the `N` uniform subintervals `[i h, (i+1) h]`.
  let h : ℝ := T / (N : ℝ)
  have hh_pos : 0 < h := div_pos hT (Nat.cast_pos.mpr hN)
  have hgrid : ∀ k : ℕ, (k : ℝ) * h = (k : ℝ) * (T / (N : ℝ)) := fun _ => rfl
  have hsplit : ∑ i : Fin N, ∫ s in ((i.val : ℝ) * h)..(((i.val + 1 : ℕ) : ℝ) * h), f s =
      ∫ s in (0 : ℝ)..T, f s := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (a := fun k : ℕ => (k : ℝ) * h) (f := f) (n := N)
      (fun k _ => hf_cont.intervalIntegrable _ _)
    rw [Fin.sum_univ_eq_sum_range (fun k => ∫ s in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f s) N]
    rw [hsum]
    have h0 : ((0 : ℕ) : ℝ) * h = 0 := by simp
    have hN_eq : (N : ℝ) * h = T := mul_div_cancel₀ T (Nat.cast_pos.mpr hN).ne'
    rw [h0, hN_eq]
  have hexp_eq : T * probExpect (finUniformDist N hN) (fun i => f ((i.val : ℝ) * h)) =
      ∑ i : Fin N, ∫ _s in ((i.val : ℝ) * h)..(((i.val + 1 : ℕ) : ℝ) * h), f ((i.val : ℝ) * h) := by
    unfold probExpect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finUniformDist_apply, intervalIntegral.integral_const, smul_eq_mul]
    have hlen : ((i.val + 1 : ℕ) : ℝ) * h - (i.val : ℝ) * h = h := by push_cast; ring
    rw [hlen]
    dsimp only [h]; ring
  rw [← hsplit, hexp_eq, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin N, ((∫ s in ((i.val : ℝ) * h)..(((i.val + 1 : ℕ) : ℝ) * h), f s) -
          (∫ _s in ((i.val : ℝ) * h)..(((i.val + 1 : ℕ) : ℝ) * h), f ((i.val : ℝ) * h)))|
      ≤ ∑ i : Fin N, |(∫ s in ((i.val : ℝ) * h)..(((i.val + 1 : ℕ) : ℝ) * h), f s) -
          (∫ _s in ((i.val : ℝ) * h)..(((i.val + 1 : ℕ) : ℝ) * h), f ((i.val : ℝ) * h))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, (2 * Δ * ‖H₀.mat‖ * h) * h := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)]
        have ha_le : (i.val : ℝ) * h ≤ ((i.val + 1 : ℕ) : ℝ) * h := by push_cast; linarith
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (i.val : ℝ) * h) (b := ((i.val + 1 : ℕ) : ℝ) * h)
          (C := 2 * Δ * ‖H₀.mat‖ * h) (f := fun s => f s - f ((i.val : ℝ) * h))
          (fun s hs => by
            rw [Set.uIoc_of_le ha_le] at hs
            rw [Real.norm_eq_abs]
            have hdist : |s - (i.val : ℝ) * h| ≤ h := by
              rw [abs_of_nonneg (by linarith [hs.1])]
              have : ((i.val + 1 : ℕ) : ℝ) * h - (i.val : ℝ) * h = h := by push_cast; ring
              linarith [hs.2]
            calc |f s - f ((i.val : ℝ) * h)|
                ≤ (2 * Δ * ‖H₀.mat‖) * |s - (i.val : ℝ) * h| := hf_lip s ((i.val : ℝ) * h)
              _ ≤ (2 * Δ * ‖H₀.mat‖) * h :=
                  mul_le_mul_of_nonneg_left hdist (by have := vecNorm_nonneg ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec); positivity))
        have hlen : |((i.val + 1 : ℕ) : ℝ) * h - (i.val : ℝ) * h| = h := by
          have : ((i.val + 1 : ℕ) : ℝ) * h - (i.val : ℝ) * h = h := by push_cast; ring
          rw [this, abs_of_pos hh_pos]
        rw [Real.norm_eq_abs, hlen] at hbd
        exact hbd
    _ = (N : ℝ) * ((2 * Δ * ‖H₀.mat‖ * h) * h) := by simp
    _ = 2 * T ^ 2 * Δ * ‖H₀.mat‖ / (N : ℝ) := by
        dsimp only [h]
        have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
        field_simp [hN_ne]

/-- Tied-parameter continuous-evolution derivative via `grad_continuous_evolution_deriv` and
    linearity of the Duhamel integral. -/
theorem grad_continuous_tied_deriv {d : Type} [Fintype d] [DecidableEq d] {M : ℕ}
    (H H₀ : HermitianMat d ℂ) (Q : Fin M → HermitianMat d ℂ) (β_row : Fin M → ℝ) (T : ℝ)
    (U_ref : Matrix d d ℂ) (hU_ref : U_ref ∈ Matrix.unitaryGroup d ℂ) (ρ_ref : MState d) :
    let Q_tied : HermitianMat d ℂ := ∑ j : Fin M, β_row j • Q j
    let K : ℝ → HermitianMat d ℂ := fun θ => H₀ + (θ / 2 : ℝ) • Q_tied
    let U : ℝ → Matrix d d ℂ := fun θ => unitaryEvol (K θ) T * U_ref
    let hU : ∀ θ, U θ ∈ Matrix.unitaryGroup d ℂ := fun θ =>
      Submonoid.mul_mem _ (unitaryEvol_unitary (K θ) T) hU_ref
    let ρ₀ : MState d := unitaryConjState (U 0) (hU 0) ρ_ref
    let V : ℝ → Matrix d d ℂ := fun s => unitaryEvol H₀ (T - s)
    HasDerivAt (fun θ : ℝ => (unitaryConjState (U θ) (hU θ) ρ_ref).exp_val H)
      (∑ j : Fin M, β_row j * ∫ s in (0 : ℝ)..T, gradDir H ρ₀ (unitaryConjHerm (V s) (Q j))) 0 := by
  intro Q_tied K U hU ρ₀ V
  have hd := grad_continuous_evolution_deriv H H₀ Q_tied T U_ref hU_ref ρ_ref
  refine hd.congr_deriv ?_
  have hlin : ∀ s : ℝ, gradDir H ρ₀ (unitaryConjHerm (V s) Q_tied) =
      ∑ j : Fin M, β_row j * gradDir H ρ₀ (unitaryConjHerm (V s) (Q j)) := by
    intro s
    have hconj : unitaryConjHerm (V s) Q_tied = ∑ j : Fin M, β_row j • unitaryConjHerm (V s) (Q j) := by
      apply HermitianMat.ext_iff.mpr
      rw [unitaryConjHerm_mat, HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum,
        Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [HermitianMat.mat_smul, HermitianMat.mat_smul, unitaryConjHerm_mat,
        Matrix.mul_smul, Matrix.smul_mul]
    have hcomm : hermCommutator (unitaryConjHerm (V s) Q_tied) H =
        ∑ j : Fin M, β_row j • hermCommutator (unitaryConjHerm (V s) (Q j)) H := by
      apply HermitianMat.ext_iff.mpr
      rw [hconj, hermCommutator_mat, HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum,
        Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [HermitianMat.mat_smul, HermitianMat.mat_smul, hermCommutator_mat,
        Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm]
    change ρ₀.exp_val (hermCommutator (unitaryConjHerm (V s) Q_tied) H) = _
    rw [hcomm, MState.exp_val, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right]; rfl
  have hfun_lin : (fun s : ℝ => gradDir H ρ₀ (unitaryConjHerm (V s) Q_tied)) =
      fun s : ℝ => ∑ j : Fin M, β_row j * gradDir H ρ₀ (unitaryConjHerm (V s) (Q j)) :=
    funext hlin
  rw [hfun_lin]
  have hint : ∀ j : Fin M, IntervalIntegrable
      (fun s : ℝ => β_row j * gradDir H ρ₀ (unitaryConjHerm (V s) (Q j))) MeasureTheory.volume 0 T := by
    intro j
    let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
    have hcont_V : Continuous V :=
      continuous_iff_continuousAt.mpr fun s =>
        ((hasDerivAt_unitaryEvol H₀ (T - s)).scomp s
          ((hasDerivAt_const s T).sub (hasDerivAt_id s))).differentiableAt.continuousAt
    let adjMap : Matrix d d ℂ →ₗ[ℝ] Matrix d d ℂ :=
      { toFun := fun M => Mᴴ
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun c M => by ext x y; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
    have hcont_Vd : Continuous (fun s => (V s)ᴴ) := adjMap.toContinuousLinearMap.continuous.comp hcont_V
    let Lgrad : Matrix d d ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun M => ((((Complex.I / 2 : ℂ) • (H.mat * ρ₀.m - ρ₀.m * H.mat)) * M).trace).re
        map_add' := fun A B => by simp [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c A => by
          simp only [RingHom.id_apply, smul_eq_mul]
          have h : ((Complex.I / 2 : ℂ) • (H.mat * ρ₀.m - ρ₀.m * H.mat)) * (c • A) =
              (c : ℂ) • (((Complex.I / 2 : ℂ) • (H.mat * ρ₀.m - ρ₀.m * H.mat)) * A) := by
            ext x y
            simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [h, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero] }
    have hfun_eq : ∀ s : ℝ, gradDir H ρ₀ (unitaryConjHerm (V s) (Q j)) =
        Lgrad (V s * (Q j).mat * (V s)ᴴ) := by
      intro s
      unfold gradDir
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
        hermCommutator_mat, unitaryConjHerm_mat]
      dsimp only [Lgrad, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
      congr 1
      have h1 : (ρ₀.m * (V s * (Q j).mat * (V s)ᴴ * H.mat)).trace =
          (H.mat * ρ₀.m * (V s * (Q j).mat * (V s)ᴴ)).trace := by
        calc (ρ₀.m * (V s * (Q j).mat * (V s)ᴴ * H.mat)).trace
            = (V s * (Q j).mat * (V s)ᴴ * H.mat * ρ₀.m).trace := Matrix.trace_mul_comm _ _
          _ = (V s * (Q j).mat * (V s)ᴴ * (H.mat * ρ₀.m)).trace := by rw [Matrix.mul_assoc]
          _ = (H.mat * ρ₀.m * (V s * (Q j).mat * (V s)ᴴ)).trace := Matrix.trace_mul_comm _ _
      have h2 : (ρ₀.m * (H.mat * (V s * (Q j).mat * (V s)ᴴ))).trace =
          (ρ₀.m * H.mat * (V s * (Q j).mat * (V s)ᴴ)).trace := by
        rw [← Matrix.mul_assoc ρ₀.m H.mat]
      rw [h1, h2]
    have hcont : Continuous (fun s => β_row j * gradDir H ρ₀ (unitaryConjHerm (V s) (Q j))) := by
      simp_rw [hfun_eq]
      exact continuous_const.mul
        (Lgrad.toContinuousLinearMap.continuous.comp ((hcont_V.mul continuous_const).mul hcont_Vd))
    exact hcont.intervalIntegrable 0 T
  rw [intervalIntegral.integral_finsetSum (fun j _ => hint j)]
  refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _

/-! #### 3.2 Concrete State-Independent Two-Stage Residual-Amplification Protocol & Core Drivers -/

/-- Concrete Stage 1 QPE calibration Born-rule distribution on `2 * k_med + 1` independent
    `m_bits`-bit phase-estimation runs of the Grover residual iterate `G(U_H, ψ)`. -/
def qpeCalDist {a_H n : ℕ}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (m_bits k_med : ℕ) (ψ : Ket (QubitVec n)) :
    ProbDistribution (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) :=
  let G := groverResidualOp U_H ψ
  let hG := groverResidualOp_unitary hU_H ψ
  let w := U_H *ᵥ cleanStateVec (a := QubitVec a_H) ψ
  let hw : vecNormSq w = 1 := by rw [vecNormSq_unitary_mulVec hU_H, cleanStateVec_normSq]
  let hM : 0 < 2 ^ m_bits := Nat.pos_of_ne_zero (by positivity)
  probProdPi (fun _ : Fin (2 * k_med + 1) =>
    (qpePhasePOVM (2 ^ m_bits) (QubitVec a_H × QubitVec n)).measure
      (MState.pure (qpeState G hG w hw (2 ^ m_bits) hM)))

/-- Concrete Stage 2 residual-amplified, ancilla-traced, suffix-averaged `(n + 1)`-qubit
    flagged state `liftFlagState (E_s [(I ⊗ V_s†) Tr_anc(|Φ_r⟩⟨Φ_r|) (I ⊗ V_s)])`. -/
def ampSuffixState {a_H n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (r : ℕ) (ψ : Ket (QubitVec n)) : MState (QubitVec (n + 1)) :=
  let Φ_r := residualFlagAmpKet U_H hU_H ψ r
  let sigma_r : MState (Qubit × QubitVec n) := partialTraceAncilla (MState.pure Φ_r)
  let hI_Vd : ∀ s : ι, ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (V_suf s)ᴴ) ∈
      Matrix.unitaryGroup (Qubit × QubitVec n) ℂ := fun s => by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker (1 : Matrix Qubit Qubit ℂ) (V_suf s)ᴴ,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    have hV'V : (V_suf s)ᴴ * V_suf s = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff').mp (hV_suf s)
      rwa [Matrix.star_eq_conjTranspose] at h
    rw [hV'V, Matrix.one_kronecker_one]
  liftFlagState (mixMState p_suf (fun s =>
    unitaryConjState ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (V_suf s)ᴴ) (hI_Vd s) sigma_r))

/-- **State-independent two-stage residual-amplified gradient protocol (`app_extensions.tex:189–239`):**
    1. Stage 1 runs `(2 * k_med + 1)` independent `m_bits`-bit QPE rounds on `G(U_H, ψ)` (`qpeCalDist`),
       consuming `4 * (2 * k_med + 1) * (2 ^ m_bits - 1)` queries;
    2. Stage 2 selects `(rOf runs, batchOf runs, liveQubitsOf runs, protOf runs)` purely from
       the classical Stage 1 outcome `runs` (completely independent of `ψ` and `Δ`), and runs the
       genuine `AdaptiveBatchProtocol` `protOf runs` on i.i.d. copies of `ampSuffixState ... (rOf runs) ψ`. -/
structure TwoStageGradProtocol (n : ℕ) (Out : Type) : Type 1 where
  m_bits : ℕ
  k_med : ℕ
  rOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  batchOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  liveQubitsOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  protOf : (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) →
    AdaptiveBatchProtocol (QubitVec (n + 1)) Out (batchOf runs)

namespace TwoStageGradProtocol

abbrev CalRuns {n : ℕ} {Out : Type} (P : TwoStageGradProtocol n Out) : Type :=
  Fin (2 * P.k_med + 1) → Fin (2 ^ P.m_bits)

abbrev Transcript {n : ℕ} {Out : Type} (P : TwoStageGradProtocol n Out) : Type :=
  Σ runs : P.CalRuns, (P.protOf runs).Transcript

instance instFintypeTranscript {n : ℕ} {Out : Type} (P : TwoStageGradProtocol n Out) :
    Fintype P.Transcript :=
  inferInstanceAs (Fintype (Σ runs : P.CalRuns, (P.protOf runs).Transcript))

instance instDecidableEqTranscript {n : ℕ} {Out : Type} (P : TwoStageGradProtocol n Out) :
    DecidableEq P.Transcript :=
  inferInstanceAs (DecidableEq (Σ runs : P.CalRuns, (P.protOf runs).Transcript))

def calQueries {n : ℕ} {Out : Type} (P : TwoStageGradProtocol n Out) : ℕ :=
  4 * ((2 * P.k_med + 1) * (2 ^ P.m_bits - 1))

def totalQueries {n : ℕ} {Out : Type} (P : TwoStageGradProtocol n Out) (τ : P.Transcript) : ℕ :=
  P.calQueries + 4 * (2 * P.rOf τ.1 + 1) * AdaptiveBatchProtocol.transcriptCopies τ.2

def batchSize {n : ℕ} {Out : Type} (P : TwoStageGradProtocol n Out) (τ : P.Transcript) : ℕ :=
  P.batchOf τ.1

def liveQubits {n : ℕ} {Out : Type} (P : TwoStageGradProtocol n Out) (τ : P.Transcript) : ℕ :=
  P.liveQubitsOf τ.1

def output {n : ℕ} {Out : Type} (P : TwoStageGradProtocol n Out) (τ : P.Transcript) : Out :=
  AdaptiveBatchProtocol.transcriptOut τ.2

/-- Exact Born-rule transcript distribution when `P` is executed on trial state `ψ`,
    block encoding `U_H`, and suffix ensemble `(p_suf, V_suf)`. -/
def runLaw {a_H n : ℕ} {Out ι : Type} [Fintype ι] [DecidableEq ι]
    (P : TwoStageGradProtocol n Out)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (ψ : Ket (QubitVec n)) : ProbDistribution P.Transcript :=
  probBindSigma (qpeCalDist U_H hU_H P.m_bits P.k_med ψ)
    (fun runs => (P.protOf runs).transcriptLaw
      (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs) ψ)))

/-- Zero-query early-return protocol outputting a fixed classical constant `z₀`. -/
def constZero (n : ℕ) {Out : Type} (lq : ℕ) (z₀ : Out) : TwoStageGradProtocol n Out where
  m_bits := 0
  k_med := 0
  rOf := fun _ => 0
  batchOf := fun _ => 0
  liveQubitsOf := fun _ => lq
  protOf := fun _ => .halt z₀

lemma constZero_totalQueries (n : ℕ) {Out : Type} (lq : ℕ) (z₀ : Out)
    (τ : (constZero n lq z₀).Transcript) : (constZero n lq z₀).totalQueries τ = 0 := by
  rcases τ with ⟨_, t⟩
  cases t
  simp [totalQueries, calQueries, constZero, AdaptiveBatchProtocol.transcriptCopies]

lemma constZero_output (n : ℕ) {Out : Type} (lq : ℕ) (z₀ : Out)
    (τ : (constZero n lq z₀).Transcript) : (constZero n lq z₀).output τ = z₀ := by
  rcases τ with ⟨_, t⟩
  cases t
  rfl

/-- Classical post-processing of a `TwoStageGradProtocol`'s output. -/
def mapOut {n : ℕ} {Out₁ Out₂ : Type} (f : Out₁ → Out₂) (P : TwoStageGradProtocol n Out₁) :
    TwoStageGradProtocol n Out₂ where
  m_bits := P.m_bits
  k_med := P.k_med
  rOf := P.rOf
  batchOf := P.batchOf
  liveQubitsOf := P.liveQubitsOf
  protOf := fun runs => extMapProtocolOut f (P.protOf runs)

/-- Deterministic query-budget truncation of a `TwoStageGradProtocol` at cap `Q_cap`. -/
def truncate {n : ℕ} {Out : Type} (Q_cap : ℕ) (fallback : Out)
    (P : TwoStageGradProtocol n Out) : TwoStageGradProtocol n Out :=
  if P.calQueries ≤ Q_cap then
    { m_bits := P.m_bits
      k_med := P.k_med
      rOf := P.rOf
      batchOf := P.batchOf
      liveQubitsOf := P.liveQubitsOf
      protOf := fun runs =>
        truncateProtocol ((Q_cap - P.calQueries) / (4 * (2 * P.rOf runs + 1))) fallback (P.protOf runs) }
  else
    constZero n (n + 1) fallback

lemma truncate_totalQueries_le {n : ℕ} {Out : Type} (Q_cap : ℕ) (fallback : Out)
    (P : TwoStageGradProtocol n Out) (τ : (P.truncate Q_cap fallback).Transcript) :
    (P.truncate Q_cap fallback).totalQueries τ ≤ Q_cap := by
  by_cases hcal : P.calQueries ≤ Q_cap
  · have hQ : P.truncate Q_cap fallback =
        { m_bits := P.m_bits, k_med := P.k_med, rOf := P.rOf, batchOf := P.batchOf,
          liveQubitsOf := P.liveQubitsOf,
          protOf := fun runs =>
            truncateProtocol ((Q_cap - P.calQueries) / (4 * (2 * P.rOf runs + 1))) fallback (P.protOf runs) } := by
      simp only [truncate, hcal, ↓reduceIte]
    revert τ; rw [hQ]; rintro ⟨runs, t⟩
    have ht := truncateProtocol_copies_le fallback (P.protOf runs)
      ((Q_cap - P.calQueries) / (4 * (2 * P.rOf runs + 1))) t
    have hmul : 4 * (2 * P.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies t ≤
        Q_cap - P.calQueries :=
      (Nat.mul_le_mul_left _ ht).trans (Nat.mul_div_le _ _)
    change P.calQueries + 4 * (2 * P.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies t ≤ Q_cap
    omega
  · have hQ : P.truncate Q_cap fallback = constZero n (n + 1) fallback := by
      simp only [truncate, hcal, ↓reduceIte]
    revert τ; rw [hQ]; intro τ
    rw [constZero_totalQueries]; exact Nat.zero_le _

end TwoStageGradProtocol

/-- Truncating an `AdaptiveBatchProtocol` at `budget` never decreases the probability of
    any event `(transcriptCopies ≤ budget ∧ E output)`. -/
lemma truncateProtocol_event_prob_ge {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (fallback : Out) (P : AdaptiveBatchProtocol d Out B) (budget : ℕ)
    (ρ : MState d) (E : Out → Prop) [DecidablePred E] :
    probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => AdaptiveBatchProtocol.transcriptCopies τ ≤ budget ∧
        E (AdaptiveBatchProtocol.transcriptOut τ)) ≤
      protocolEventProb (truncateProtocol budget fallback P) ρ E := by
  induction P generalizing budget with
  | halt out =>
      rw [truncateProtocol, protocolEventProb_halt, probEvent_eq_expect, probExpect]
      change ∑ x : PUnit, ((ProbDistribution.constant PUnit.unit x : ℝ) *
        (if 0 ≤ budget ∧ E out then 1 else 0)) ≤ _
      rw [Fintype.sum_unique]
      simp [ProbDistribution.constant]
  | step k hk m hm Λ next ih =>
      have hstep : probEvent ((AdaptiveBatchProtocol.step k hk m hm Λ next).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => AdaptiveBatchProtocol.transcriptCopies τ ≤ budget ∧
              E (AdaptiveBatchProtocol.transcriptOut τ)) =
          probExpect (Λ.measure (ρ ⊗ᴹ^ k)) (fun y =>
            probEvent ((next y).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => k + AdaptiveBatchProtocol.transcriptCopies t ≤ budget ∧
                E (AdaptiveBatchProtocol.transcriptOut t))) := by
        simp only [probEvent_eq_expect, probExpect]
        rw [AdaptiveBatchProtocol.sum_transcript_step (hm := hm)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        change ((Λ.measure (ρ ⊗ᴹ^ k) y : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw (next y) (AdaptiveBatchProtocol.iidSupply ρ) t : ℝ)) *
            (if k + AdaptiveBatchProtocol.transcriptCopies t ≤ budget ∧
              E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) = _
        ring
      rw [hstep]
      dsimp only [truncateProtocol]
      by_cases hkb : k ≤ budget
      · simp only [hkb, ↓reduceIte]
        rw [protocolEventProb_step]
        unfold probExpect
        refine Finset.sum_le_sum fun y _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg _ y)
        dsimp only
        have heq : probEvent ((next y).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => k + AdaptiveBatchProtocol.transcriptCopies t ≤ budget ∧
                E (AdaptiveBatchProtocol.transcriptOut t)) =
            probEvent ((next y).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => AdaptiveBatchProtocol.transcriptCopies t ≤ budget - k ∧
                E (AdaptiveBatchProtocol.transcriptOut t)) :=
          le_antisymm
            (probEvent_mono _ fun t ⟨ht, he⟩ => ⟨by omega, he⟩)
            (probEvent_mono _ fun t ⟨ht, he⟩ => ⟨by omega, he⟩)
        rw [heq]
        exact ih y (budget - k)
      · simp only [hkb, ↓reduceIte]
        have hzero : probExpect (Λ.measure (ρ ⊗ᴹ^ k)) (fun y =>
            probEvent ((next y).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => k + AdaptiveBatchProtocol.transcriptCopies t ≤ budget ∧
                E (AdaptiveBatchProtocol.transcriptOut t))) = 0 := by
          unfold probExpect
          refine Finset.sum_eq_zero fun y _ => ?_
          dsimp only
          have h0 : probEvent ((next y).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => k + AdaptiveBatchProtocol.transcriptCopies t ≤ budget ∧
                E (AdaptiveBatchProtocol.transcriptOut t)) = 0 := by
            unfold probEvent
            rw [Finset.filter_false_of_mem (fun t _ h => hkb (by omega)), Finset.sum_empty]
          rw [h0, mul_zero]
        rw [hzero]
        exact probEvent_nonneg _ _

lemma twoStage_truncate_event_prob_ge {a_H n : ℕ} {Out ι : Type} [Fintype ι] [DecidableEq ι]
    (Q_cap : ℕ) (fallback : Out) (P : TwoStageGradProtocol n Out)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (ψ : Ket (QubitVec n)) (E : Out → Prop) [DecidablePred E] :
    probEvent (P.runLaw U_H hU_H p_suf V_suf hV_suf ψ)
      (fun τ => P.totalQueries τ ≤ Q_cap ∧ E (P.output τ)) ≤
      probEvent ((P.truncate Q_cap fallback).runLaw U_H hU_H p_suf V_suf hV_suf ψ)
        (fun τ => E ((P.truncate Q_cap fallback).output τ)) := by
  by_cases hcal : P.calQueries ≤ Q_cap
  · have htr : P.truncate Q_cap fallback =
        { m_bits := P.m_bits
          k_med := P.k_med
          rOf := P.rOf
          batchOf := P.batchOf
          liveQubitsOf := P.liveQubitsOf
          protOf := fun runs =>
            truncateProtocol ((Q_cap - P.calQueries) / (4 * (2 * P.rOf runs + 1))) fallback (P.protOf runs) } := by
      unfold TwoStageGradProtocol.truncate; simp only [hcal, ↓reduceIte]
    have hsplit : ∀ {Out' : Type} (Q : TwoStageGradProtocol n Out') (F : Q.Transcript → Prop)
        [DecidablePred F],
        probEvent (Q.runLaw U_H hU_H p_suf V_suf hV_suf ψ) F =
          ∑ runs : Q.CalRuns, (qpeCalDist U_H hU_H Q.m_bits Q.k_med ψ runs : ℝ) *
            probEvent ((Q.protOf runs).transcriptLaw
              (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hU_H p_suf V_suf hV_suf (Q.rOf runs) ψ)))
              (fun t => F ⟨runs, t⟩) := by
      intro Out' Q F _
      rw [probEvent_eq_expect, probExpect, TwoStageGradProtocol.runLaw, probBindSigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun runs _ => ?_
      rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      change ((qpeCalDist U_H hU_H Q.m_bits Q.k_med ψ runs : ℝ) * _) * _ = _
      ring
    rw [hsplit P, htr, hsplit]
    refine Finset.sum_le_sum fun runs _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg _ runs)
    have hiff : probEvent ((P.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs) ψ)))
          (fun t => P.totalQueries ⟨runs, t⟩ ≤ Q_cap ∧ E (P.output ⟨runs, t⟩)) =
        probEvent ((P.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs) ψ)))
          (fun t => AdaptiveBatchProtocol.transcriptCopies t ≤
            (Q_cap - P.calQueries) / (4 * (2 * P.rOf runs + 1)) ∧
            E (AdaptiveBatchProtocol.transcriptOut t)) := by
      have hpos : 0 < 4 * (2 * P.rOf runs + 1) := by omega
      refine le_antisymm (probEvent_mono _ fun t ⟨hq, he⟩ => ?_) (probEvent_mono _ fun t ⟨ht, he⟩ => ?_)
      · change P.calQueries + 4 * (2 * P.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies t ≤ Q_cap at hq
        exact ⟨(Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; omega), he⟩
      · have hmul : 4 * (2 * P.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies t ≤
            Q_cap - P.calQueries :=
          (Nat.mul_le_mul_left _ ht).trans (Nat.mul_div_le _ _)
        exact ⟨by change P.calQueries + 4 * (2 * P.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies t ≤ Q_cap; omega, he⟩
    rw [hiff]
    exact truncateProtocol_event_prob_ge fallback (P.protOf runs) _ _ E
  · have hzero : probEvent (P.runLaw U_H hU_H p_suf V_suf hV_suf ψ)
        (fun τ => P.totalQueries τ ≤ Q_cap ∧ E (P.output τ)) = 0 := by
      unfold probEvent
      rw [Finset.filter_false_of_mem (fun τ _ h => hcal (le_trans (Nat.le_add_right _ _) h.1)),
        Finset.sum_empty]
    rw [hzero]
    exact probEvent_nonneg _ _

/-- Shared Stage-2 clipped tied-derivative error bound used by all residual-amplified drivers. -/
private lemma stage2_tied_clip_err_le {M : ℕ} {β_row m raw : Fin M → ℝ}
    {β T ε τ η f_tilde f_true : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hβ : 1 ≤ β) (hτ_eq : τ = ε / (2 * β * T))
    (hβ_row : ∑ j : Fin M, |β_row j| ≤ β)
    (hft0 : 0 ≤ f_tilde) (hft_η : f_tilde * η ≤ τ / 4) (hft_err : |f_tilde - f_true| ≤ τ / 16)
    (hm_le1 : ∀ j : Fin M, |m j| ≤ 1)
    (hraw_err : ∀ j : Fin M, |raw j - m j| ≤ η) :
    |∑ j : Fin M, β_row j * (T * f_tilde * max (-1) (min 1 (raw j))) -
      ∑ j : Fin M, β_row j * (T * f_true * m j)| ≤ ε / 2 := by
  have hτ : 0 < τ := by rw [hτ_eq]; positivity
  have hdiff : ∑ j : Fin M, β_row j * (T * f_tilde * max (-1) (min 1 (raw j))) -
        ∑ j : Fin M, β_row j * (T * f_true * m j) =
      ∑ j : Fin M, β_row j * (T * (f_tilde * max (-1) (min 1 (raw j)) - f_true * m j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  have hcoord : ∀ j : Fin M,
      |f_tilde * max (-1) (min 1 (raw j)) - f_true * m j| ≤ (5 / 16 : ℝ) * τ := by
    intro j
    have hm_err : |max (-1) (min 1 (raw j)) - m j| ≤ η :=
      (abs_clip_sub_le (hm_le1 j)).trans (hraw_err j)
    have hsplit : f_tilde * max (-1) (min 1 (raw j)) - f_true * m j =
        f_tilde * (max (-1) (min 1 (raw j)) - m j) + (f_tilde - f_true) * m j := by ring
    rw [hsplit]
    calc |f_tilde * (max (-1) (min 1 (raw j)) - m j) + (f_tilde - f_true) * m j|
        ≤ |f_tilde * (max (-1) (min 1 (raw j)) - m j)| + |(f_tilde - f_true) * m j| := abs_add_le _ _
      _ = f_tilde * |max (-1) (min 1 (raw j)) - m j| + |f_tilde - f_true| * |m j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hft0]
      _ ≤ f_tilde * η + (τ / 16) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hm_err hft0)
            (mul_le_mul hft_err (hm_le1 j) (abs_nonneg _) (by positivity))
      _ ≤ τ / 4 + τ / 16 := by linarith only [hft_η]
      _ = (5 / 16 : ℝ) * τ := by ring
  calc |∑ j : Fin M, β_row j * (T * (f_tilde * max (-1) (min 1 (raw j)) - f_true * m j))|
      ≤ ∑ j : Fin M, |β_row j * (T * (f_tilde * max (-1) (min 1 (raw j)) - f_true * m j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin M, |β_row j| * (T * ((5 / 16 : ℝ) * τ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_pos hT]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcoord j) hT.le) (abs_nonneg _)
    _ = (∑ j : Fin M, |β_row j|) * (T * ((5 / 16 : ℝ) * τ)) := by rw [← Finset.sum_mul]
    _ ≤ β * (T * ((5 / 16 : ℝ) * τ)) := mul_le_mul_of_nonneg_right hβ_row (by positivity)
    _ = (5 / 32 : ℝ) * ε := by
        rw [hτ_eq]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hT.ne', hβ0]; ring
    _ ≤ ε / 2 := by linarith only [hε]

/-- **Common-Suffix Residual Amplification — Pauli Pair-Query Driver (`app_extensions.tex:189–239`):**
    Constructs ONE state-independent `TwoStageGradProtocol n (Fin B_tied → ℝ)` before seeing `ψ`:
    - Deterministically uses batch size `≤ 2` and `≤ 2 * (n + 1) + a_H` live qubits;
    - On EVERY pure trial state `ψ`, with Born-rule probability `≥ 1 - δ`, simultaneously
      estimates every tied derivative `∑_j β_{b,j} * T * E_s[g(V_s P_j V_s†)]` within `ε / 2`
      using `O(β^5 * L * x^3 * paperLog (2 + d₀) * paperLog (M / δ))` queries! -/
theorem cor_adapt_uccsd_core_pauli_of_tomo (ptomo : PauliTomoOracle)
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
          (P_prot.totalQueries τ : ℝ) ≤ (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
          (∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)) := by
  intro L d₀
  have hP_norm : ∀ j : Fin M, ‖(pauliHerm (P j)).mat‖ ≤ 1 := fun j => by
    rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (P j))
  let τ_thr : ℝ := ε / (2 * β * T)
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  let A : ℝ := lamH / τ_thr
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hε.ne', hT.ne', hβ0]
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  -- Case 1: `A ≤ 1` — state-independent zero-query early-return protocol.
  by_cases hA_le : A ≤ 1
  · refine ⟨TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0),
      fun _ => ⟨Nat.zero_le _, by dsimp [TwoStageGradProtocol.liveQubits, TwoStageGradProtocol.constZero]; omega⟩,
      fun ψ => ?_⟩
    intro E Δ x target
    have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
    have hΔ_le_τ : Δ ≤ τ_thr := hAA.2.1.2.2.1.trans ((div_le_one hτ).mp hA_le)
    have hok : ∀ τ : (TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).Transcript,
        ((TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).totalQueries τ : ℝ) ≤
          (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
        ∀ b : Fin B_tied, |(TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).output τ b - target b| ≤ ε / 2 := by
      intro τ
      rw [TwoStageGradProtocol.constZero_totalQueries, TwoStageGradProtocol.constZero_output, Nat.cast_zero]
      have hC := ptomo.constC_pos; have hd_pos := paperLog_pos (2 + (d₀ : ℝ))
      have hM_pos := paperLog_pos ((M : ℝ) / δ); have hx_ge1 : 1 ≤ x := le_max_left _ _
      refine ⟨by positivity, fun b => ?_⟩
      rw [zero_sub, abs_neg]
      calc |target b|
          ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ (fun j => pauliHerm (P j)) hP_norm
            p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
        _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_le_τ (by positivity)
        _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hT.ne', hβ0]
    have h1 : probEvent ((TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).runLaw
        U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          ((TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).totalQueries τ : ℝ) ≤
            (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
          ∀ b : Fin B_tied,
            |(TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).output τ b - target b| ≤ ε / 2) = 1 := by
      unfold probEvent
      rw [Finset.filter_true_of_mem (fun τ _ => hok τ)]
      exact (TwoStageGradProtocol.runLaw _ _ _ _ _ _ _).normalized
    rw [h1]; linarith
  -- Case 2: `1 < A` — construct ONE state-independent `TwoStageGradProtocol` BEFORE seeing `ψ`!
  push Not at hA_le
  let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
  let M_grid := 2 ^ m_bits
  let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
  let CalType := Fin (2 * k_med + 1) → Fin M_grid
  let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
  let liftedP : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (P j)
  have hd0_eq : (pauliCommMatrix liftedP).rank / 2 = d₀ := by
    have hcomm := (pauli_product_comm_rank_le P P 1 (fun a => by simp [Matrix.one_apply])).2.2.1 Pauli1.Y
    dsimp only [liftedP, d₀]; rw [hcomm]
  -- Build Stage 2 protocol family purely from `runs` (completely independent of `ψ`!).
  have hstage2 : ∀ runs : CalType,
      ∃ (r_r B_r lq_r : ℕ) (prot_r : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_r),
        B_r ≤ 2 ∧ lq_r ≤ 2 * (n + 1) + a_H ∧
        (1 / 4 < A * t_hat runs →
          let r := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
          let k := 2 * r + 1
          let f_tilde := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
          let y := Nat.ceil (f_tilde / τ_thr)
          let η := 1 / (4 * (y : ℝ))
          r_r = r ∧
          (∀ t : prot_r.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
              ptomo.constC * η⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / (δ / 4))) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            (∀ raw : Fin M → ℝ,
              (∀ i : Fin M, |raw i - ρ.exp_val (pauliHerm (liftedP i))| ≤ η) →
              E (fun b => ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (-(raw j)))))) →
            1 - δ / 4 ≤ protocolEventProb prot_r ρ E) ∧
        (A * t_hat runs ≤ 1 / 4 →
          r_r = 0 ∧ (∀ t : prot_r.Transcript, AdaptiveBatchProtocol.transcriptCopies t = 0) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            E (fun _ => 0) → protocolEventProb prot_r ρ E = 1) := by
    intro runs
    have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
    have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    by_cases hbig : 1 / 4 < A * t_hat runs
    · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
      let k : ℕ := 2 * r + 1
      let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
      let y : ℕ := Nat.ceil (f_tilde / τ_thr)
      let η : ℝ := 1 / (4 * (y : ℝ))
      have hprops0 := (calib_least_odd_props hε hT hβ hlam (le_refl (0 : ℝ)) hlam.le hA_le hth_lo hth_hi hbig).1
      have hy_ge1 : 1 ≤ y := hprops0.2.2.2.1
      have hη0 : 0 < η := by
        dsimp only [η]
        have : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
        positivity
      have hη1 : η < 1 := by
        dsimp only [η]; have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
        rw [div_lt_one (by positivity)]; linarith
      rcases ptomo.estimate (n + 1) M hM liftedP η (δ / 4) hη0 hη1 (by positivity) (by linarith) with
        ⟨B_t, lq_t, rawProt, hNt_bd, hBt_bd, hlq_bd, hacc_t⟩
      let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
        ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (-(raw j))))
      refine ⟨r, B_t, lq_t + a_H, extMapProtocolOut postProc rawProt, hBt_bd, by omega, ?_, ?_⟩
      · intro _
        refine ⟨rfl, fun t => ?_, fun ρ E _ hE => ?_⟩
        · rcases extMapProtocolOut_copies postProc rawProt t with ⟨t₀, ht₀⟩
          rw [ht₀]; have h := hNt_bd t₀; rwa [hd0_eq] at h
        · rw [extMapProtocolOut_event_prob]
          exact (hacc_t ρ).trans (probEvent_mono _ fun t ht => hE _ ht)
      · intro hle; linarith
    · push Not at hbig
      refine ⟨0, 0, n + 1 + a_H, .halt (fun _ => 0), Nat.zero_le _, by omega,
        fun hgt => (not_lt_of_ge hbig hgt).elim, fun _ => ⟨rfl, fun t => by cases t; rfl,
          fun ρ E _ hE => by rw [protocolEventProb_halt]; simp [hE]⟩⟩
  choose rOf batchOf lqOf protOf hB_of hlq_of hbig_of hsmall_of using hstage2
  let P_prot : TwoStageGradProtocol n (Fin B_tied → ℝ) :=
    { m_bits := m_bits, k_med := k_med, rOf := rOf, batchOf := batchOf,
      liveQubitsOf := lqOf, protOf := protOf }
  refine ⟨P_prot, fun τ => ⟨hB_of τ.1, hlq_of τ.1⟩, fun ψ => ?_⟩
  intro E Δ x target
  have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
  have ht0 : 0 ≤ Real.arcsin (Δ / lamH) / Real.pi := hAA.2.1.2.2.2.1
  have ht1 : Real.arcsin (Δ / lamH) / Real.pi ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
  have hQPE := grover_qpe_calibration H hlam hA_le hδ0 U_H hBE_H ψ
  let t : ℝ := Real.arcsin (Δ / lamH) / Real.pi
  let QBound : ℝ := (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
    paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)
  have hQ_cal_bd : (P_prot.calQueries : ℝ) ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by
    have hmed_bd := two_mul_clog_ceil_four_div_le hδ0 hδ1
    have hlog_mono : paperLog (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
      paperLog_mono (by positivity) (div_le_div_of_nonneg_right
        (by exact_mod_cast (show 1 ≤ M by omega)) hδ0.le)
    have hqpe_q := hQPE.2.2
    change (((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ)) ≤ _
    rw [Nat.cast_mul, Nat.cast_mul]
    have hA_pos : 0 < A := lt_trans zero_lt_one hA_le
    calc (4 : ℝ) * (((2 * k_med + 1 : ℕ) : ℝ) * ((M_grid - 1 : ℕ) : ℝ))
        ≤ 4 * (((2 * k_med + 1 : ℕ) : ℝ) * (16384 * A)) := by
          have h1 := hqpe_q; rw [Nat.cast_mul] at h1; linarith
      _ ≤ 4 * ((11 * paperLog ((M : ℝ) / δ)) * (16384 * A)) := by
          have hle : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) := by linarith
          gcongr
      _ = 1441792 * β * L * paperLog ((M : ℝ) / δ) := by rw [hA_eq]; ring
  have hcal_dom : (P_prot.calQueries : ℝ) ≤ 1441792 * β ^ 5 * L * x ^ 3 *
      paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by
    have hx_ge1 : 1 ≤ x := le_max_left _ _
    have hmul1 : 1 ≤ β ^ 4 * x ^ 3 * paperLog (2 + (d₀ : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) (one_le_pow₀ hx_ge1))
        (paperLog_ge_one _)
    have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
    have hbase : 0 ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by positivity
    calc (P_prot.calQueries : ℝ)
        ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := hQ_cal_bd
      _ = (1441792 * β * L * paperLog ((M : ℝ) / δ)) * 1 := by ring
      _ ≤ (1441792 * β * L * paperLog ((M : ℝ) / δ)) * (β ^ 4 * x ^ 3 * paperLog (2 + (d₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul1 hbase
      _ = 1441792 * β ^ 5 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by ring
  let Good : P_prot.CalRuns → Prop := fun runs => |t_hat runs - t| ≤ 1 / (1024 * A)
  let Bad : P_prot.Transcript → Prop := fun τ =>
    ¬ ((P_prot.totalQueries τ : ℝ) ≤ QBound ∧ ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)
  have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_prot.m_bits P_prot.k_med ψ) (fun runs => ¬ Good runs) ≤ δ / 4 := by
    refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
    have hgt : 1 / (1024 * A) < |t_hat runs - t| := by dsimp only [Good] at hng; linarith
    exact lt_of_lt_of_le hgt (abs_clip0_half_sub_le ht0 ht1)
  have hcond_fail : ∀ runs : P_prot.CalRuns, Good runs →
      probEvent ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩) ≤ δ / 4 := by
    intro runs hgood
    have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
    have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    by_cases hbig : 1 / 4 < A * t_hat runs
    · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
      let k : ℕ := 2 * r + 1
      let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
      let y : ℕ := Nat.ceil (f_tilde / τ_thr)
      let η : ℝ := 1 / (4 * (y : ℝ))
      rcases hbig_of runs hbig with ⟨hr_eq, hN_tr, hacc_r⟩
      have hprops := calib_least_odd_props hε hT hβ hlam hΔ0 hΔ_le hA_le hth_lo hth_hi hbig
      rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd, hsin_kt, _, ⟨_, hft_err⟩, hy_bd⟩
      have hy_ge1 : 1 ≤ y := hprops.1.2.2.2.1
      have hη0 : 0 < η := by
        dsimp only [η]
        have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
        positivity
      have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
      have hlog_4 : paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * paperLog ((M : ℝ) / δ) := by
        have hMδ_ge1 : (1 : ℝ) ≤ (M : ℝ) / δ := by
          rw [one_le_div hδ0]; have hM2 : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); linarith only [hM2, hδ1]
        have h4eq : (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) := by field_simp [hδ0.ne']
        rw [h4eq]; exact paperLog_four_mul_le hMδ_ge1
      have hx_ge1 : 1 ≤ x := le_max_left _ _
      have hQ_all : ∀ tr : (P_prot.protOf runs).Transcript, (P_prot.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hy_bd' : (y : ℝ) ≤ 6 * β * x := hy_bd
        have hη_le : η⁻¹ ≤ 24 * β * x := by rw [hη_inv]; linarith only [hy_bd']
        have hC0 := ptomo.constC_pos.le
        have hlogd0_nn : 0 ≤ paperLog (2 + (d₀ : ℝ)) := (paperLog_pos _).le
        have hlog4_nn : 0 ≤ paperLog ((M : ℝ) / (δ / 4)) := (paperLog_pos _).le
        have hNt' : (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
            ptomo.constC * (24 * β * x) ^ 4 * paperLog (2 + (d₀ : ℝ)) * (3 * paperLog ((M : ℝ) / δ)) := by
          have hpow4 : η⁻¹ ^ 4 ≤ (24 * β * x) ^ 4 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_le 4
          exact (hN_tr tr).trans (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow4 hC0) hlogd0_nn)
            hlog_4 hlog4_nn (by positivity))
        have hk_bd' : (k : ℝ) ≤ 6 * β * (L / x) := hk_bd
        have h4k_bd : ((4 * k : ℕ) : ℝ) ≤ 24 * β * (L / x) := by push_cast; linarith only [hk_bd']
        have htomo_q : ((4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤
            23887872 * ptomo.constC * β ^ 5 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by
          change ((4 * (2 * rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ _
          rw [hr_eq, Nat.cast_mul]
          have h1 := mul_le_mul h4k_bd hNt' (Nat.cast_nonneg _) (by positivity)
          have hsimp : 24 * β * (L / x) * (ptomo.constC * (24 * β * x) ^ 4 *
                paperLog (2 + (d₀ : ℝ)) * (3 * paperLog ((M : ℝ) / δ))) =
              23887872 * ptomo.constC * β ^ 5 * L * x ^ 3 *
                paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by
            have hx0 : x ≠ 0 := (by linarith only [hx_ge1]); field_simp [hx0]; ring
          linarith only [h1, hsimp]
        change ((P_prot.calQueries + 4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ QBound
        rw [Nat.cast_add]
        have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
        have hcore : 0 ≤ β ^ 5 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by positivity
        dsimp only [QBound]
        have hres := add_le_one_add_bound hC0 hcore
          (by simpa [mul_assoc] using hcal_dom) (by simpa [mul_assoc] using htomo_q)
          (K := 25500000) (by norm_num) (by norm_num)
        simpa [mul_assoc] using hres
      -- Express `target b` via `ampSuffixState ... r ψ` and `grad_common_suffix_identity`.
      let ρ_tomo := ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf r ψ
      have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
          (lamH * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
            (negYFlagOp D) = gradDir H (MState.pure ψ) D := by
        intro D
        rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
        have hsin_t : Real.sin (Real.pi * t) = Δ / lamH := hAA.2.1.2.2.2.2.2
        have hsin_kt' : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) := hsin_kt
        have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt']
        unfold calibRatio; rw [hsin_t]
        change lamH * (Δ / lamH / Real.sin (Real.pi * (k : ℝ) * t)) *
          (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
        field_simp [hlam.ne', hΔ_pos.ne', hsin_k_ne]
      have hcommon := grad_common_suffix_identity H (MState.pure ψ)
        (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
        (lamH * calibRatio k t) T hSigma p_suf V_suf hV_suf
      have hmean : ∀ j : Fin M,
          T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (pauliHerm (P j)))) =
          T * (lamH * calibRatio k t) * (-(ρ_tomo.exp_val (pauliHerm (liftedP j)))) := by
        intro j
        rw [hcommon (pauliHerm (P j))]
        rw [← liftFlagState_exp_val _ (negYFlagOp (pauliHerm (P j))), liftFlagHerm_negY_pauli (P j)]
        change T * (lamH * calibRatio k t) * ρ_tomo.exp_val (-(pauliHerm (liftedP j))) = _
        rw [MState.exp_val, MState.exp_val, inner_neg_right]
      have hsucc : 1 - δ / 4 ≤ probEvent ((P_prot.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
          (fun tr => ¬ Bad ⟨runs, tr⟩) := by
        have hstate : ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ = ρ_tomo := by
          dsimp only [P_prot, ρ_tomo]; rw [hr_eq]
        rw [hstate]
        let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
        have hacc' : 1 - δ / 4 ≤ protocolEventProb (P_prot.protOf runs) ρ_tomo E_est := by
          refine hacc_r ρ_tomo E_est fun raw hraw b => ?_
          have htarg_eq : target b =
              ∑ j : Fin M, β_mat b j * (T * (lamH * calibRatio k t) * (-(ρ_tomo.exp_val (pauliHerm (liftedP j))))) := by
            dsimp only [target]; simp_rw [hmean]
          rw [htarg_eq]
          have hft_η : f_tilde * η ≤ τ_thr / 4 := by
            dsimp only [η]
            have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hft_le_yt : f_tilde ≤ (y : ℝ) * τ_thr := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
            linarith only [hft_le_yt]
          exact stage2_tied_clip_err_le hT hε hβ rfl (hβ_row b)
            (le_trans (by positivity) hprops.1.2.2.1.1) hft_η hft_err
            (fun j => by
              rw [abs_neg]
              exact (exp_val_abs_le_opNorm ρ_tomo (pauliHerm (liftedP j))).trans (by
                rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (liftedP j))))
            (fun j => by
              have h1 : -(raw j) - -(ρ_tomo.exp_val (pauliHerm (liftedP j))) =
                  -(raw j - ρ_tomo.exp_val (pauliHerm (liftedP j))) := by ring
              rw [h1, abs_neg]; exact hraw j)
        exact hacc'.trans (probEvent_mono _ fun tr htr => by
          rw [not_not]; exact ⟨hQ_all tr, htr⟩)
      have hcompl := probEvent_compl ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl]
    · push Not at hbig
      rcases hsmall_of runs hbig with ⟨hr0, hcp0, hout0⟩
      have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith only [hτ]) hA_le hΔ0 hΔ_le hgood).1 hbig
      have hΔ_lt_τ : Δ < τ_thr := lt_of_le_of_lt hcal.1 hcal.2
      have hQ_all : ∀ tr : (P_prot.protOf runs).Transcript, (P_prot.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hzero_tr : P_prot.totalQueries ⟨runs, tr⟩ = P_prot.calQueries := by
          dsimp only [TwoStageGradProtocol.totalQueries]; rw [hcp0 tr]; simp
        rw [hzero_tr]
        have hC0 := ptomo.constC_pos.le
        have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
        have hlogd0 : 0 ≤ paperLog (2 + (d₀ : ℝ)) := (paperLog_pos _).le
        have hx_ge1 : 1 ≤ x := le_max_left _ _
        have hcore : 0 ≤ β ^ 5 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by positivity
        dsimp only [QBound]
        have hres := le_one_add_bound hC0 hcore (by simpa [mul_assoc] using hcal_dom)
          (K := 25500000) (by norm_num) (by norm_num)
        simpa [mul_assoc] using hres
      have hsucc : 1 ≤ probEvent ((P_prot.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
          (fun tr => ¬ Bad ⟨runs, tr⟩) := by
        let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
        have h0_ok : E_est (fun _ => 0) := fun b => by
          dsimp only [E_est]
          rw [zero_sub, abs_neg]
          calc |target b|
              ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ (fun j => pauliHerm (P j)) hP_norm
                p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
            _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_lt_τ.le (by positivity)
            _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hT.ne', hβ0]
        have h1 : protocolEventProb (P_prot.protOf runs)
            (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ) E_est = 1 :=
          hout0 _ E_est h0_ok
        calc (1 : ℝ)
            = protocolEventProb (P_prot.protOf runs)
                (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ) E_est := h1.symm
          _ ≤ probEvent ((P_prot.protOf runs).transcriptLaw
                (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
                (fun tr => ¬ Bad ⟨runs, tr⟩) := probEvent_mono _ fun tr htr => by
                  rw [not_not]; exact ⟨hQ_all tr, htr⟩
      have hcompl := probEvent_compl ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl, hδ0]
  have hbad_le : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad ≤ δ / 4 + δ / 4 :=
    probEvent_bindSigma_le _ _ Good Bad (by positivity) hcal_fail hcond_fail
  have hcompl := probEvent_compl (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad
  have hnn : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ => ¬ Bad τ) =
      probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
        (P_prot.totalQueries τ : ℝ) ≤ QBound ∧ ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2) := by
    unfold probEvent; refine Finset.sum_congr ?_ fun _ _ => rfl; ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, not_not]
  rw [← hnn, hcompl]; linarith only [hbad_le, hδ0]

/-- **Common-Suffix Residual Amplification — General Fresh-Batch Driver (`app_extensions.tex:216–239`):**
    Constructs ONE state-independent `TwoStageGradProtocol n (Fin B_tied → ℝ)` before seeing `ψ`:
    on EVERY pure state `ψ`, with Born-rule probability `≥ 1 - δ`, simultaneously estimates
    every tied derivative within `ε / 2` using `O(β^3 L x log^5 M log(M / δ))` queries in fresh
    batches `O(β^2 x^2 log^2 M)` and `O((S_Q + a_H) + (n + 1) β^2 x^2 log^2 M)` live qubits! -/
theorem cor_adapt_uccsd_core_general_fresh_of_tomo (gtomo : GeneralTomoOracle)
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
          (P_prot.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
          (P_prot.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (P_prot.liveQubits τ : ℝ) ≤ (576 * (1 + gtomo.constC)) *
            ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
          (∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)) := by
  intro L
  let τ_thr : ℝ := ε / (2 * β * T)
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  let A : ℝ := lamH / τ_thr
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hε.ne', hT.ne', hβ0]
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hlogM_ge1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
  by_cases hA_le : A ≤ 1
  · let P0 : TwoStageGradProtocol n (Fin B_tied → ℝ) := TwoStageGradProtocol.constZero n 0 (fun _ => 0)
    refine ⟨P0, fun ψ => ?_⟩
    intro E Δ x target
    have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
    have hΔ_le_τ : Δ ≤ τ_thr := hAA.2.1.2.2.1.trans ((div_le_one hτ).mp hA_le)
    let Ev : P0.Transcript → Prop := fun τ =>
      (P0.totalQueries τ : ℝ) ≤
        (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
      (P0.batchSize τ : ℝ) ≤
        (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
      (P0.liveQubits τ : ℝ) ≤
        (576 * (1 + gtomo.constC)) *
          ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
      ∀ b : Fin B_tied, |P0.output τ b - target b| ≤ ε / 2
    have hok : ∀ τ, Ev τ := by
      intro τ
      dsimp only [Ev, P0]
      rw [TwoStageGradProtocol.constZero_totalQueries, TwoStageGradProtocol.constZero_output]
      change ((0 : ℕ) : ℝ) ≤ _ ∧ ((0 : ℕ) : ℝ) ≤ _ ∧ ((0 : ℕ) : ℝ) ≤ _ ∧ _
      have hC := gtomo.constC_pos; have hlogMδ := paperLog_pos ((M : ℝ) / δ); have hx_ge1 : 1 ≤ x := le_max_left _ _
      refine ⟨by rw [Nat.cast_zero]; positivity, by rw [Nat.cast_zero]; positivity,
        by rw [Nat.cast_zero]; positivity, fun b => ?_⟩
      rw [zero_sub, abs_neg]
      calc |target b|
          ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ Q hQ p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
        _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_le_τ (by positivity)
        _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hT.ne', hβ0]
    have h1 : probEvent (P0.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Ev = 1 := by
      unfold probEvent
      rw [Finset.filter_true_of_mem (fun τ _ => hok τ)]
      exact (P0.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ).normalized
    change 1 - δ ≤ probEvent (P0.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Ev
    rw [h1]; linarith
  push Not at hA_le
  let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
  let M_grid := 2 ^ m_bits
  let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
  let CalType := Fin (2 * k_med + 1) → Fin M_grid
  let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
  let liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j => liftFlagHerm (negYFlagOp (Q j))
  let liftedBE : Fin M → Matrix (QubitVec a_Q × QubitVec (n + 1)) (QubitVec a_Q × QubitVec (n + 1)) ℂ :=
    fun j => liftFlagBlockEnc (U_Q j)
  have hlifted_norm : ∀ j : Fin M, ‖(liftedObs j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (hQ j)
  have hlifted_BE : ∀ j : Fin M, IsBlockEncoding (liftedBE j) (liftedObs j).mat 1 0 := fun j =>
    liftFlagBlockEnc_isBlockEncoding (Q j) (U_Q j) (hBE_Q j)
  have hstage2 : ∀ runs : CalType,
      ∃ (r_r B_r lq_r : ℕ) (prot_r : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_r),
        (1 / 4 < A * t_hat runs →
          let r := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
          let k := 2 * r + 1
          let f_tilde := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
          let y := Nat.ceil (f_tilde / τ_thr)
          let η := 1 / (4 * (y : ℝ))
          r_r = r ∧
          (∀ t : prot_r.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
              gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / (δ / 4))) ∧
          (B_r : ℝ) ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (lq_r : ℝ) ≤ gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            (∀ raw : Fin M → ℝ,
              (∀ i : Fin M, |raw i - ρ.exp_val (liftedObs i)| ≤ η) →
              E (fun b => ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (raw j))))) →
            1 - δ / 4 ≤ protocolEventProb prot_r ρ E) ∧
        (A * t_hat runs ≤ 1 / 4 →
          r_r = 0 ∧ B_r = 0 ∧ lq_r = n + 1 + a_H ∧
          (∀ t : prot_r.Transcript, AdaptiveBatchProtocol.transcriptCopies t = 0) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            E (fun _ => 0) → protocolEventProb prot_r ρ E = 1) := by
    intro runs
    have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
    have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    by_cases hbig : 1 / 4 < A * t_hat runs
    · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
      let k : ℕ := 2 * r + 1
      let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
      let y : ℕ := Nat.ceil (f_tilde / τ_thr)
      let η : ℝ := 1 / (4 * (y : ℝ))
      have hprops0 := (calib_least_odd_props hε hT hβ hlam (le_refl (0 : ℝ)) hlam.le hA_le hth_lo hth_hi hbig).1
      have hy_ge1 : 1 ≤ y := hprops0.2.2.2.1
      have hη0 : 0 < η := by
        dsimp only [η]
        have : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
        positivity
      have hη1 : η < 1 := by
        dsimp only [η]; have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
        rw [div_lt_one (by positivity)]; linarith
      rcases gtomo.estimateFresh (n + 1) M a_Q S_Q hM hSQ liftedObs hlifted_norm liftedBE hlifted_BE
          η (δ / 4) hη0 hη1 (by positivity) (by linarith) with
        ⟨B_t, lq_t, rawProt, hNt_bd, hBt_bd, hlq_bd, hacc_t⟩
      let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
        ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (raw j)))
      refine ⟨r, B_t, lq_t + a_H, extMapProtocolOut postProc rawProt, ?_, fun hle => (not_lt_of_ge hle hbig).elim⟩
      intro _
      refine ⟨rfl, fun t => ?_, hBt_bd, by rw [Nat.cast_add]; linarith [hlq_bd], fun ρ E _ hE => ?_⟩
      · rcases extMapProtocolOut_copies postProc rawProt t with ⟨t₀, ht₀⟩; rw [ht₀]; exact hNt_bd t₀
      · rw [extMapProtocolOut_event_prob]
        exact (hacc_t ρ).trans (probEvent_mono _ fun t ht => hE _ ht)
    · push Not at hbig
      refine ⟨0, 0, n + 1 + a_H, .halt (fun _ => 0), fun hgt => (not_lt_of_ge hbig hgt).elim,
        fun _ => ⟨rfl, rfl, rfl, fun t => by cases t; rfl, fun ρ E _ hE => by rw [protocolEventProb_halt]; simp [hE]⟩⟩
  choose rOf batchOf lqOf protOf hbig_of hsmall_of using hstage2
  let P_prot : TwoStageGradProtocol n (Fin B_tied → ℝ) :=
    { m_bits := m_bits, k_med := k_med, rOf := rOf, batchOf := batchOf,
      liveQubitsOf := lqOf, protOf := protOf }
  refine ⟨P_prot, fun ψ => ?_⟩
  intro E Δ x target
  have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
  have ht0 : 0 ≤ Real.arcsin (Δ / lamH) / Real.pi := hAA.2.1.2.2.2.1
  have ht1 : Real.arcsin (Δ / lamH) / Real.pi ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
  have hQPE := grover_qpe_calibration H hlam hA_le hδ0 U_H hBE_H ψ
  let t : ℝ := Real.arcsin (Δ / lamH) / Real.pi
  let QBound : ℝ := (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
    (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)
  let BBound : ℝ := (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2
  let LQBound : ℝ := (576 * (1 + gtomo.constC)) *
    ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2)
  have hx_ge1 : 1 ≤ x := le_max_left _ _
  have hQ_cal_bd : (P_prot.calQueries : ℝ) ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by
    have hmed_bd := two_mul_clog_ceil_four_div_le hδ0 hδ1
    have hlog_mono : paperLog (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
      paperLog_mono (by positivity) (div_le_div_of_nonneg_right
        (by exact_mod_cast (show 1 ≤ M by omega)) hδ0.le)
    have hqpe_q := hQPE.2.2
    change (((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ)) ≤ _
    rw [Nat.cast_mul, Nat.cast_mul]
    have hA_pos : 0 < A := lt_trans zero_lt_one hA_le
    calc (4 : ℝ) * (((2 * k_med + 1 : ℕ) : ℝ) * ((M_grid - 1 : ℕ) : ℝ))
        ≤ 4 * (((2 * k_med + 1 : ℕ) : ℝ) * (16384 * A)) := by
          have h1 := hqpe_q; rw [Nat.cast_mul] at h1; linarith
      _ ≤ 4 * ((11 * paperLog ((M : ℝ) / δ)) * (16384 * A)) := by
          have hle : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) := by linarith
          gcongr
      _ = 1441792 * β * L * paperLog ((M : ℝ) / δ) := by rw [hA_eq]; ring
  have hcal_dom : (P_prot.calQueries : ℝ) ≤ 1441792 * β ^ 3 * L * x *
      (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by
    have hmul1 : 1 ≤ β ^ 2 * x * (paperLog (M : ℝ)) ^ 5 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) hx_ge1)
        (one_le_pow₀ hlogM_ge1)
    have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
    have hbase : 0 ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by positivity
    calc (P_prot.calQueries : ℝ)
        ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := hQ_cal_bd
      _ = (1441792 * β * L * paperLog ((M : ℝ) / δ)) * 1 := by ring
      _ ≤ (1441792 * β * L * paperLog ((M : ℝ) / δ)) * (β ^ 2 * x * (paperLog (M : ℝ)) ^ 5) :=
          mul_le_mul_of_nonneg_left hmul1 hbase
      _ = 1441792 * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by ring
  let Good : P_prot.CalRuns → Prop := fun runs => |t_hat runs - t| ≤ 1 / (1024 * A)
  let Bad : P_prot.Transcript → Prop := fun τ =>
    ¬ ((P_prot.totalQueries τ : ℝ) ≤ QBound ∧ (P_prot.batchSize τ : ℝ) ≤ BBound ∧
      (P_prot.liveQubits τ : ℝ) ≤ LQBound ∧ ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)
  have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_prot.m_bits P_prot.k_med ψ) (fun runs => ¬ Good runs) ≤ δ / 4 := by
    refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
    have hgt : 1 / (1024 * A) < |t_hat runs - t| := by dsimp only [Good] at hng; linarith
    exact lt_of_lt_of_le hgt (abs_clip0_half_sub_le ht0 ht1)
  have hcond_fail : ∀ runs : P_prot.CalRuns, Good runs →
      probEvent ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩) ≤ δ / 4 := by
    intro runs hgood
    have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
    have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    by_cases hbig : 1 / 4 < A * t_hat runs
    · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
      let k : ℕ := 2 * r + 1
      let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
      let y : ℕ := Nat.ceil (f_tilde / τ_thr)
      let η : ℝ := 1 / (4 * (y : ℝ))
      rcases hbig_of runs hbig with ⟨hr_eq, hN_tr, hBt_bd, hlq_bd, hacc_r⟩
      have hprops := calib_least_odd_props hε hT hβ hlam hΔ0 hΔ_le hA_le hth_lo hth_hi hbig
      rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd, hsin_kt, _, ⟨_, hft_err⟩, hy_bd⟩
      have hy_ge1 : 1 ≤ y := hprops.1.2.2.2.1
      have hη0 : 0 < η := by
        dsimp only [η]
        have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
        positivity
      have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
      have hy_bd' : (y : ℝ) ≤ 6 * β * x := hy_bd
      have hη_le : η⁻¹ ≤ 24 * β * x := by rw [hη_inv]; linarith only [hy_bd']
      have hη2_le : η⁻¹ ^ 2 ≤ 576 * β ^ 2 * x ^ 2 := by
        have h1 : η⁻¹ ^ 2 ≤ (24 * β * x) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_le 2
        have h2 : (24 * β * x) ^ 2 = 576 * β ^ 2 * x ^ 2 := by ring
        linarith only [h1, h2]
      have hlog_4 : paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * paperLog ((M : ℝ) / δ) := by
        have hMδ_ge1 : (1 : ℝ) ≤ (M : ℝ) / δ := by
          rw [one_le_div hδ0]; have hM2 : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); linarith only [hM2, hδ1]
        have h4eq : (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) := by field_simp [hδ0.ne']
        rw [h4eq]; exact paperLog_four_mul_le hMδ_ge1
      have hC0 := gtomo.constC_pos.le
      have hlogM2 : 0 ≤ (paperLog (M : ℝ)) ^ 2 := pow_nonneg (paperLog_pos _).le 2
      have hlogM5 : 0 ≤ (paperLog (M : ℝ)) ^ 5 := pow_nonneg (paperLog_pos _).le 5
      have hlog4_nn : 0 ≤ paperLog ((M : ℝ) / (δ / 4)) := (paperLog_pos _).le
      have hB_tot : (batchOf runs : ℝ) ≤ BBound := by
        dsimp only [BBound]
        calc (batchOf runs : ℝ)
            ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := hBt_bd
          _ ≤ gtomo.constC * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hC0) hlogM2
          _ = 576 * gtomo.constC * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by ring
      have hLQ_tot : (lqOf runs : ℝ) ≤ LQBound := by
        dsimp only [LQBound]
        have hstep1 : gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) ≤
            gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) := by
          have hn10 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hmul : ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ≤
              ((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hn10) hlogM2
          have hadd : (S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ≤
              (S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2 := by
            linarith only [hmul]
          have hcm := mul_le_mul_of_nonneg_left hadd hC0
          linarith only [hcm]
        have hstep2 : gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) ≤
            (576 * (1 + gtomo.constC)) * ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
          have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
          have haH0 : (0 : ℝ) ≤ (a_H : ℝ) := Nat.cast_nonneg a_H
          have hterm : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by positivity
          have hC_SQ : gtomo.constC * (S_Q : ℝ) ≤ 576 * (1 + gtomo.constC) * (S_Q : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC0]) hSQ0
          have hC_aH : (a_H : ℝ) ≤ 576 * (1 + gtomo.constC) * (a_H : ℝ) :=
            le_mul_of_one_le_left haH0 (by linarith only [hC0])
          have hC_n : gtomo.constC * (((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) ≤
              576 * (1 + gtomo.constC) * (((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
            have heq1 : gtomo.constC * (((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) =
                (576 * gtomo.constC) * (((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) := by ring
            rw [heq1]
            exact mul_le_mul_of_nonneg_right (by linarith only [hC0]) hterm
          have hL_eq : gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) =
              gtomo.constC * (S_Q : ℝ) + (a_H : ℝ) +
                gtomo.constC * (((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) := by ring
          have hR_eq : (576 * (1 + gtomo.constC)) * ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) =
              576 * (1 + gtomo.constC) * (S_Q : ℝ) + 576 * (1 + gtomo.constC) * (a_H : ℝ) +
                576 * (1 + gtomo.constC) * (((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) := by ring
          linarith only [hC_SQ, hC_aH, hC_n, hL_eq, hR_eq]
        exact hlq_bd.trans (hstep1.trans hstep2)
      have hQ_all : ∀ tr : (P_prot.protOf runs).Transcript, (P_prot.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hNt' : (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
            gtomo.constC * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 5 * (3 * paperLog ((M : ℝ) / δ)) :=
          (hN_tr tr).trans (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hC0) hlogM5)
            hlog_4 hlog4_nn (by positivity))
        have hk_bd' : (k : ℝ) ≤ 6 * β * (L / x) := hk_bd
        have h4k_bd : ((4 * k : ℕ) : ℝ) ≤ 24 * β * (L / x) := by push_cast; linarith only [hk_bd']
        have htomo_q : ((4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤
            41472 * gtomo.constC * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by
          change ((4 * (2 * rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ _
          rw [hr_eq, Nat.cast_mul]
          have h1 := mul_le_mul h4k_bd hNt' (Nat.cast_nonneg _) (by positivity)
          have hsimp : 24 * β * (L / x) * (gtomo.constC * (576 * β ^ 2 * x ^ 2) *
                (paperLog (M : ℝ)) ^ 5 * (3 * paperLog ((M : ℝ) / δ))) =
              41472 * gtomo.constC * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by
            have hx0 : x ≠ 0 := (by linarith only [hx_ge1]); field_simp [hx0]; ring
          linarith only [h1, hsimp]
        change ((P_prot.calQueries + 4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ QBound
        rw [Nat.cast_add]
        have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
        have hcore : 0 ≤ β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by positivity
        dsimp only [QBound]
        have hres := add_le_one_add_bound hC0 hcore
          (by simpa [mul_assoc] using hcal_dom) (by simpa [mul_assoc] using htomo_q)
          (K := 1500000) (by norm_num) (by norm_num)
        simpa [mul_assoc] using hres
      let ρ_tomo := ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf r ψ
      have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
          (lamH * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
            (negYFlagOp D) = gradDir H (MState.pure ψ) D := by
        intro D
        rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
        have hsin_t : Real.sin (Real.pi * t) = Δ / lamH := hAA.2.1.2.2.2.2.2
        have hsin_kt' : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) := hsin_kt
        have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt']
        unfold calibRatio; rw [hsin_t]
        change lamH * (Δ / lamH / Real.sin (Real.pi * (k : ℝ) * t)) *
          (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
        field_simp [hlam.ne', hΔ_pos.ne', hsin_k_ne]
      have hcommon := grad_common_suffix_identity H (MState.pure ψ)
        (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
        (lamH * calibRatio k t) T hSigma p_suf V_suf hV_suf
      have hmean : ∀ j : Fin M,
          T * probExpect p_suf (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))) =
          T * (lamH * calibRatio k t) * ρ_tomo.exp_val (liftedObs j) := fun j => by
        rw [hcommon (Q j)]
        dsimp only [liftedObs, ρ_tomo, ampSuffixState]
        rw [liftFlagState_exp_val]
      have hsucc : 1 - δ / 4 ≤ probEvent ((P_prot.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
          (fun tr => ¬ Bad ⟨runs, tr⟩) := by
        have hstate : ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ = ρ_tomo := by
          dsimp only [P_prot, ρ_tomo]; rw [hr_eq]
        rw [hstate]
        let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
        have hacc' : 1 - δ / 4 ≤ protocolEventProb (P_prot.protOf runs) ρ_tomo E_est := by
          refine hacc_r ρ_tomo E_est fun raw hraw b => ?_
          have htarg_eq : target b =
              ∑ j : Fin M, β_mat b j * (T * (lamH * calibRatio k t) * ρ_tomo.exp_val (liftedObs j)) := by
            dsimp only [target]; simp_rw [hmean]
          rw [htarg_eq]
          have hft_η : f_tilde * η ≤ τ_thr / 4 := by
            dsimp only [η]
            have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hft_le_yt : f_tilde ≤ (y : ℝ) * τ_thr := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
            linarith only [hft_le_yt]
          exact stage2_tied_clip_err_le hT hε hβ rfl (hβ_row b)
            (le_trans (by positivity) hprops.1.2.2.1.1) hft_η hft_err
            (fun j => (exp_val_abs_le_opNorm ρ_tomo (liftedObs j)).trans (hlifted_norm j))
            (fun j => hraw j)
        exact hacc'.trans (probEvent_mono _ fun tr htr => by
          rw [not_not]; exact ⟨hQ_all tr, hB_tot, hLQ_tot, htr⟩)
      have hcompl := probEvent_compl ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl]
    · push Not at hbig
      rcases hsmall_of runs hbig with ⟨_, hB0, hLQ0, hcp0, hout0⟩
      have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith only [hτ]) hA_le hΔ0 hΔ_le hgood).1 hbig
      have hΔ_lt_τ : Δ < τ_thr := lt_of_le_of_lt hcal.1 hcal.2
      have hC0 := gtomo.constC_pos.le
      have hQ_all : ∀ tr : (P_prot.protOf runs).Transcript, (P_prot.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hzero_tr : P_prot.totalQueries ⟨runs, tr⟩ = P_prot.calQueries := by
          dsimp only [TwoStageGradProtocol.totalQueries]; rw [hcp0 tr]; simp
        rw [hzero_tr]
        have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
        have hcore : 0 ≤ β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by positivity
        dsimp only [QBound]
        have hres := le_one_add_bound hC0 hcore (by simpa [mul_assoc] using hcal_dom)
          (K := 1500000) (by norm_num) (by norm_num)
        simpa [mul_assoc] using hres
      have hB_tot : (batchOf runs : ℝ) ≤ BBound := by rw [hB0, Nat.cast_zero]; dsimp only [BBound]; positivity
      have hLQ_tot : (lqOf runs : ℝ) ≤ LQBound := by
        rw [hLQ0]; dsimp only [LQBound]
        have h1 : (1 : ℝ) ≤ β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) (one_le_pow₀ hx_ge1))
            (one_le_pow₀ hlogM_ge1)
        have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) h1
        have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
        have haH0 : (0 : ℝ) ≤ (a_H : ℝ) := Nat.cast_nonneg a_H
        have hn10 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have h2' : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
          simpa only [mul_assoc] using h2
        have hsum1 : ((n + 1 : ℕ) : ℝ) + (a_H : ℝ) ≤
            (S_Q : ℝ) + (a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
          linarith only [h2', hSQ0]
        have h576 : (1 : ℝ) ≤ 576 * (1 + gtomo.constC) := by linarith only [hC0]
        have hrhs0 : (0 : ℝ) ≤
            (S_Q : ℝ) + (a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
          linarith only [hsum1, hn10, haH0]
        rw [Nat.cast_add]
        exact hsum1.trans (le_mul_of_one_le_left hrhs0 h576)
      have hsucc : 1 ≤ probEvent ((P_prot.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
          (fun tr => ¬ Bad ⟨runs, tr⟩) := by
        let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
        have h0_ok : E_est (fun _ => 0) := fun b => by
          dsimp only [E_est]
          rw [zero_sub, abs_neg]
          calc |target b|
              ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ Q hQ p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
            _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_lt_τ.le (by positivity)
            _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hT.ne', hβ0]
        have h1 : protocolEventProb (P_prot.protOf runs)
            (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ) E_est = 1 :=
          hout0 _ E_est h0_ok
        calc (1 : ℝ)
            = protocolEventProb (P_prot.protOf runs)
                (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ) E_est := h1.symm
          _ ≤ probEvent ((P_prot.protOf runs).transcriptLaw
                (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
                (fun tr => ¬ Bad ⟨runs, tr⟩) := probEvent_mono _ fun tr htr => by
                  rw [not_not]; exact ⟨hQ_all tr, hB_tot, hLQ_tot, htr⟩
      have hcompl := probEvent_compl ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl, hδ0]
  have hbad_le : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad ≤ δ / 4 + δ / 4 :=
    probEvent_bindSigma_le _ _ Good Bad (by positivity) hcal_fail hcond_fail
  have hcompl := probEvent_compl (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad
  have hnn : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ => ¬ Bad τ) =
      probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
        (P_prot.totalQueries τ : ℝ) ≤ QBound ∧ (P_prot.batchSize τ : ℝ) ≤ BBound ∧
        (P_prot.liveQubits τ : ℝ) ≤ LQBound ∧
        ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2) := by
    unfold probEvent; refine Finset.sum_congr ?_ fun _ _ => rfl; ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, not_not]
  rw [← hnn, hcompl]; linarith only [hbad_le, hδ0]

/-- **Common-Suffix Residual Amplification — General Retained-Batch Driver (`app_extensions.tex:235`):**
    Constructs ONE state-independent `TwoStageGradProtocol n (Fin B_tied → ℝ)` before seeing `ψ`:
    on EVERY pure state `ψ`, with Born-rule probability `≥ 1 - δ`, simultaneously estimates
    every tied derivative within `ε / 2` using `O(β^3 L x log^4 M log(M / δ))` queries in
    retained batches `O(β^2 x^2 log^4 M)` (saving one `log M` factor)! -/
theorem cor_adapt_uccsd_core_general_retained_of_tomo (gtomo : GeneralTomoOracle)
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
          (P_prot.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
          (P_prot.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          (∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)) := by
  intro L
  let τ_thr : ℝ := ε / (2 * β * T)
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  let A : ℝ := lamH / τ_thr
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hε.ne', hT.ne', hβ0]
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hlogM_ge1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
  by_cases hA_le : A ≤ 1
  · let P0 : TwoStageGradProtocol n (Fin B_tied → ℝ) := TwoStageGradProtocol.constZero n 0 (fun _ => 0)
    refine ⟨P0, fun ψ => ?_⟩
    intro E Δ x target
    have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
    have hΔ_le_τ : Δ ≤ τ_thr := hAA.2.1.2.2.1.trans ((div_le_one hτ).mp hA_le)
    let Ev : P0.Transcript → Prop := fun τ =>
      (P0.totalQueries τ : ℝ) ≤
        (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
          (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
      (P0.batchSize τ : ℝ) ≤
        (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
      ∀ b : Fin B_tied, |P0.output τ b - target b| ≤ ε / 2
    have hok : ∀ τ, Ev τ := by
      intro τ
      dsimp only [Ev, P0]
      rw [TwoStageGradProtocol.constZero_totalQueries, TwoStageGradProtocol.constZero_output]
      change ((0 : ℕ) : ℝ) ≤ _ ∧ ((0 : ℕ) : ℝ) ≤ _ ∧ _
      have hC := gtomo.constC_pos; have hlogMδ := paperLog_pos ((M : ℝ) / δ); have hx_ge1 : 1 ≤ x := le_max_left _ _
      refine ⟨by rw [Nat.cast_zero]; positivity, by rw [Nat.cast_zero]; positivity, fun b => ?_⟩
      rw [zero_sub, abs_neg]
      calc |target b|
          ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ Q hQ p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
        _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_le_τ (by positivity)
        _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hT.ne', hβ0]
    have h1 : probEvent (P0.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Ev = 1 := by
      unfold probEvent
      rw [Finset.filter_true_of_mem (fun τ _ => hok τ)]
      exact (P0.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ).normalized
    change 1 - δ ≤ probEvent (P0.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Ev
    rw [h1]; linarith
  push Not at hA_le
  let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
  let M_grid := 2 ^ m_bits
  let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
  let CalType := Fin (2 * k_med + 1) → Fin M_grid
  let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
  let liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j => liftFlagHerm (negYFlagOp (Q j))
  let liftedBE : Fin M → Matrix (QubitVec a_Q × QubitVec (n + 1)) (QubitVec a_Q × QubitVec (n + 1)) ℂ :=
    fun j => liftFlagBlockEnc (U_Q j)
  have hlifted_norm : ∀ j : Fin M, ‖(liftedObs j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (hQ j)
  have hlifted_BE : ∀ j : Fin M, IsBlockEncoding (liftedBE j) (liftedObs j).mat 1 0 := fun j =>
    liftFlagBlockEnc_isBlockEncoding (Q j) (U_Q j) (hBE_Q j)
  have hstage2 : ∀ runs : CalType,
      ∃ (r_r B_r : ℕ) (prot_r : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_r),
        (1 / 4 < A * t_hat runs →
          let r := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
          let k := 2 * r + 1
          let f_tilde := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
          let y := Nat.ceil (f_tilde / τ_thr)
          let η := 1 / (4 * (y : ℝ))
          r_r = r ∧
          (∀ t : prot_r.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
              gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 4))) ∧
          (B_r : ℝ) ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            (∀ raw : Fin M → ℝ,
              (∀ i : Fin M, |raw i - ρ.exp_val (liftedObs i)| ≤ η) →
              E (fun b => ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (raw j))))) →
            1 - δ / 4 ≤ protocolEventProb prot_r ρ E) ∧
        (A * t_hat runs ≤ 1 / 4 →
          r_r = 0 ∧ B_r = 0 ∧
          (∀ t : prot_r.Transcript, AdaptiveBatchProtocol.transcriptCopies t = 0) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            E (fun _ => 0) → protocolEventProb prot_r ρ E = 1) := by
    intro runs
    have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
    have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    by_cases hbig : 1 / 4 < A * t_hat runs
    · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
      let k : ℕ := 2 * r + 1
      let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
      let y : ℕ := Nat.ceil (f_tilde / τ_thr)
      let η : ℝ := 1 / (4 * (y : ℝ))
      have hprops0 := (calib_least_odd_props hε hT hβ hlam (le_refl (0 : ℝ)) hlam.le hA_le hth_lo hth_hi hbig).1
      have hy_ge1 : 1 ≤ y := hprops0.2.2.2.1
      have hη0 : 0 < η := by
        dsimp only [η]
        have : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
        positivity
      have hη1 : η < 1 := by
        dsimp only [η]; have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
        rw [div_lt_one (by positivity)]; linarith
      rcases gtomo.estimateRetained (n + 1) M a_Q S_Q hM hSQ liftedObs hlifted_norm liftedBE hlifted_BE
          η (δ / 4) hη0 hη1 (by positivity) (by linarith) with
        ⟨B_t, rawProt, hNt_bd, hBt_bd, hacc_t⟩
      let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
        ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (raw j)))
      refine ⟨r, B_t, extMapProtocolOut postProc rawProt, ?_, fun hle => (not_lt_of_ge hle hbig).elim⟩
      intro _
      refine ⟨rfl, fun t => ?_, hBt_bd, fun ρ E _ hE => ?_⟩
      · rcases extMapProtocolOut_copies postProc rawProt t with ⟨t₀, ht₀⟩; rw [ht₀]; exact hNt_bd t₀
      · rw [extMapProtocolOut_event_prob]
        exact (hacc_t ρ).trans (probEvent_mono _ fun t ht => hE _ ht)
    · push Not at hbig
      refine ⟨0, 0, .halt (fun _ => 0), fun hgt => (not_lt_of_ge hbig hgt).elim,
        fun _ => ⟨rfl, rfl, fun t => by cases t; rfl, fun ρ E _ hE => by rw [protocolEventProb_halt]; simp [hE]⟩⟩
  choose rOf batchOf protOf hbig_of hsmall_of using hstage2
  let P_prot : TwoStageGradProtocol n (Fin B_tied → ℝ) :=
    { m_bits := m_bits, k_med := k_med, rOf := rOf, batchOf := batchOf,
      liveQubitsOf := fun _ => 0, protOf := protOf }
  refine ⟨P_prot, fun ψ => ?_⟩
  intro E Δ x target
  have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
  have ht0 : 0 ≤ Real.arcsin (Δ / lamH) / Real.pi := hAA.2.1.2.2.2.1
  have ht1 : Real.arcsin (Δ / lamH) / Real.pi ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
  have hQPE := grover_qpe_calibration H hlam hA_le hδ0 U_H hBE_H ψ
  let t : ℝ := Real.arcsin (Δ / lamH) / Real.pi
  let QBound : ℝ := (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
    (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)
  let BBound : ℝ := (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4
  have hx_ge1 : 1 ≤ x := le_max_left _ _
  have hQ_cal_bd : (P_prot.calQueries : ℝ) ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by
    have hmed_bd := two_mul_clog_ceil_four_div_le hδ0 hδ1
    have hlog_mono : paperLog (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
      paperLog_mono (by positivity) (div_le_div_of_nonneg_right
        (by exact_mod_cast (show 1 ≤ M by omega)) hδ0.le)
    have hqpe_q := hQPE.2.2
    change (((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ)) ≤ _
    rw [Nat.cast_mul, Nat.cast_mul]
    have hA_pos : 0 < A := lt_trans zero_lt_one hA_le
    calc (4 : ℝ) * (((2 * k_med + 1 : ℕ) : ℝ) * ((M_grid - 1 : ℕ) : ℝ))
        ≤ 4 * (((2 * k_med + 1 : ℕ) : ℝ) * (16384 * A)) := by
          have h1 := hqpe_q; rw [Nat.cast_mul] at h1; linarith
      _ ≤ 4 * ((11 * paperLog ((M : ℝ) / δ)) * (16384 * A)) := by
          have hle : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) := by linarith
          gcongr
      _ = 1441792 * β * L * paperLog ((M : ℝ) / δ) := by rw [hA_eq]; ring
  have hcal_dom : (P_prot.calQueries : ℝ) ≤ 1441792 * β ^ 3 * L * x *
      (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by
    have hmul1 : 1 ≤ β ^ 2 * x * (paperLog (M : ℝ)) ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) hx_ge1)
        (one_le_pow₀ hlogM_ge1)
    have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
    have hbase : 0 ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by positivity
    calc (P_prot.calQueries : ℝ)
        ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := hQ_cal_bd
      _ = (1441792 * β * L * paperLog ((M : ℝ) / δ)) * 1 := by ring
      _ ≤ (1441792 * β * L * paperLog ((M : ℝ) / δ)) * (β ^ 2 * x * (paperLog (M : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hmul1 hbase
      _ = 1441792 * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by ring
  let Good : P_prot.CalRuns → Prop := fun runs => |t_hat runs - t| ≤ 1 / (1024 * A)
  let Bad : P_prot.Transcript → Prop := fun τ =>
    ¬ ((P_prot.totalQueries τ : ℝ) ≤ QBound ∧ (P_prot.batchSize τ : ℝ) ≤ BBound ∧
      ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)
  have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_prot.m_bits P_prot.k_med ψ) (fun runs => ¬ Good runs) ≤ δ / 4 := by
    refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
    have hgt : 1 / (1024 * A) < |t_hat runs - t| := by dsimp only [Good] at hng; linarith
    exact lt_of_lt_of_le hgt (abs_clip0_half_sub_le ht0 ht1)
  have hcond_fail : ∀ runs : P_prot.CalRuns, Good runs →
      probEvent ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩) ≤ δ / 4 := by
    intro runs hgood
    have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
    have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    by_cases hbig : 1 / 4 < A * t_hat runs
    · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
      let k : ℕ := 2 * r + 1
      let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
      let y : ℕ := Nat.ceil (f_tilde / τ_thr)
      let η : ℝ := 1 / (4 * (y : ℝ))
      rcases hbig_of runs hbig with ⟨hr_eq, hN_tr, hBt_bd, hacc_r⟩
      have hprops := calib_least_odd_props hε hT hβ hlam hΔ0 hΔ_le hA_le hth_lo hth_hi hbig
      rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd, hsin_kt, _, ⟨_, hft_err⟩, hy_bd⟩
      have hy_ge1 : 1 ≤ y := hprops.1.2.2.2.1
      have hη0 : 0 < η := by
        dsimp only [η]
        have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
        positivity
      have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
      have hy_bd' : (y : ℝ) ≤ 6 * β * x := hy_bd
      have hη_le : η⁻¹ ≤ 24 * β * x := by rw [hη_inv]; linarith only [hy_bd']
      have hη2_le : η⁻¹ ^ 2 ≤ 576 * β ^ 2 * x ^ 2 := by
        have h1 : η⁻¹ ^ 2 ≤ (24 * β * x) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_le 2
        have h2 : (24 * β * x) ^ 2 = 576 * β ^ 2 * x ^ 2 := by ring
        linarith only [h1, h2]
      have hlog_4 : paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * paperLog ((M : ℝ) / δ) := by
        have hMδ_ge1 : (1 : ℝ) ≤ (M : ℝ) / δ := by
          rw [one_le_div hδ0]; have hM2 : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); linarith only [hM2, hδ1]
        have h4eq : (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) := by field_simp [hδ0.ne']
        rw [h4eq]; exact paperLog_four_mul_le hMδ_ge1
      have hC0 := gtomo.constC_pos.le
      have hlogM4 : 0 ≤ (paperLog (M : ℝ)) ^ 4 := pow_nonneg (paperLog_pos _).le 4
      have hlog4_nn : 0 ≤ paperLog ((M : ℝ) / (δ / 4)) := (paperLog_pos _).le
      have hB_tot : (batchOf runs : ℝ) ≤ BBound := by
        dsimp only [BBound]
        calc (batchOf runs : ℝ)
            ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 := hBt_bd
          _ ≤ gtomo.constC * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 4 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hC0) hlogM4
          _ = 576 * gtomo.constC * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 := by ring
      have hQ_all : ∀ tr : (P_prot.protOf runs).Transcript, (P_prot.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hNt' : (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
            gtomo.constC * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 4 * (3 * paperLog ((M : ℝ) / δ)) :=
          (hN_tr tr).trans (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hC0) hlogM4)
            hlog_4 hlog4_nn (by positivity))
        have hk_bd' : (k : ℝ) ≤ 6 * β * (L / x) := hk_bd
        have h4k_bd : ((4 * k : ℕ) : ℝ) ≤ 24 * β * (L / x) := by push_cast; linarith only [hk_bd']
        have htomo_q : ((4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤
            41472 * gtomo.constC * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by
          change ((4 * (2 * rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ _
          rw [hr_eq, Nat.cast_mul]
          have h1 := mul_le_mul h4k_bd hNt' (Nat.cast_nonneg _) (by positivity)
          have hsimp : 24 * β * (L / x) * (gtomo.constC * (576 * β ^ 2 * x ^ 2) *
                (paperLog (M : ℝ)) ^ 4 * (3 * paperLog ((M : ℝ) / δ))) =
              41472 * gtomo.constC * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by
            have hx0 : x ≠ 0 := (by linarith only [hx_ge1]); field_simp [hx0]; ring
          linarith only [h1, hsimp]
        change ((P_prot.calQueries + 4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ QBound
        rw [Nat.cast_add]
        have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
        have hcore : 0 ≤ β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by positivity
        dsimp only [QBound]
        have hres := add_le_one_add_bound hC0 hcore
          (by simpa [mul_assoc] using hcal_dom) (by simpa [mul_assoc] using htomo_q)
          (K := 1500000) (by norm_num) (by norm_num)
        simpa [mul_assoc] using hres
      let ρ_tomo := ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf r ψ
      have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
          (lamH * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
            (negYFlagOp D) = gradDir H (MState.pure ψ) D := by
        intro D
        rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
        have hsin_t : Real.sin (Real.pi * t) = Δ / lamH := hAA.2.1.2.2.2.2.2
        have hsin_kt' : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) := hsin_kt
        have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt']
        unfold calibRatio; rw [hsin_t]
        change lamH * (Δ / lamH / Real.sin (Real.pi * (k : ℝ) * t)) *
          (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
        field_simp [hlam.ne', hΔ_pos.ne', hsin_k_ne]
      have hcommon := grad_common_suffix_identity H (MState.pure ψ)
        (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
        (lamH * calibRatio k t) T hSigma p_suf V_suf hV_suf
      have hmean : ∀ j : Fin M,
          T * probExpect p_suf (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))) =
          T * (lamH * calibRatio k t) * ρ_tomo.exp_val (liftedObs j) := fun j => by
        rw [hcommon (Q j)]
        dsimp only [liftedObs, ρ_tomo, ampSuffixState]
        rw [liftFlagState_exp_val]
      have hsucc : 1 - δ / 4 ≤ probEvent ((P_prot.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
          (fun tr => ¬ Bad ⟨runs, tr⟩) := by
        have hstate : ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ = ρ_tomo := by
          dsimp only [P_prot, ρ_tomo]; rw [hr_eq]
        rw [hstate]
        let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
        have hacc' : 1 - δ / 4 ≤ protocolEventProb (P_prot.protOf runs) ρ_tomo E_est := by
          refine hacc_r ρ_tomo E_est fun raw hraw b => ?_
          have htarg_eq : target b =
              ∑ j : Fin M, β_mat b j * (T * (lamH * calibRatio k t) * ρ_tomo.exp_val (liftedObs j)) := by
            dsimp only [target]; simp_rw [hmean]
          rw [htarg_eq]
          have hft_η : f_tilde * η ≤ τ_thr / 4 := by
            dsimp only [η]
            have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hft_le_yt : f_tilde ≤ (y : ℝ) * τ_thr := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
            linarith only [hft_le_yt]
          exact stage2_tied_clip_err_le hT hε hβ rfl (hβ_row b)
            (le_trans (by positivity) hprops.1.2.2.1.1) hft_η hft_err
            (fun j => (exp_val_abs_le_opNorm ρ_tomo (liftedObs j)).trans (hlifted_norm j))
            (fun j => hraw j)
        exact hacc'.trans (probEvent_mono _ fun tr htr => by
          rw [not_not]; exact ⟨hQ_all tr, hB_tot, htr⟩)
      have hcompl := probEvent_compl ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl]
    · push Not at hbig
      rcases hsmall_of runs hbig with ⟨_, hB0, hcp0, hout0⟩
      have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith only [hτ]) hA_le hΔ0 hΔ_le hgood).1 hbig
      have hΔ_lt_τ : Δ < τ_thr := lt_of_le_of_lt hcal.1 hcal.2
      have hC0 := gtomo.constC_pos.le
      have hQ_all : ∀ tr : (P_prot.protOf runs).Transcript, (P_prot.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hzero_tr : P_prot.totalQueries ⟨runs, tr⟩ = P_prot.calQueries := by
          dsimp only [TwoStageGradProtocol.totalQueries]; rw [hcp0 tr]; simp
        rw [hzero_tr]
        have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
        have hcore : 0 ≤ β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by positivity
        dsimp only [QBound]
        have hres := le_one_add_bound hC0 hcore (by simpa [mul_assoc] using hcal_dom)
          (K := 1500000) (by norm_num) (by norm_num)
        simpa [mul_assoc] using hres
      have hB_tot : (batchOf runs : ℝ) ≤ BBound := by rw [hB0, Nat.cast_zero]; dsimp only [BBound]; positivity
      have hsucc : 1 ≤ probEvent ((P_prot.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
          (fun tr => ¬ Bad ⟨runs, tr⟩) := by
        let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
        have h0_ok : E_est (fun _ => 0) := fun b => by
          dsimp only [E_est]
          rw [zero_sub, abs_neg]
          calc |target b|
              ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ Q hQ p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
            _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_lt_τ.le (by positivity)
            _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hT.ne', hβ0]
        have h1 : protocolEventProb (P_prot.protOf runs)
            (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ) E_est = 1 :=
          hout0 _ E_est h0_ok
        calc (1 : ℝ)
            = protocolEventProb (P_prot.protOf runs)
                (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ) E_est := h1.symm
          _ ≤ probEvent ((P_prot.protOf runs).transcriptLaw
                (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
                (fun tr => ¬ Bad ⟨runs, tr⟩) := probEvent_mono _ fun tr htr => by
                  rw [not_not]; exact ⟨hQ_all tr, hB_tot, htr⟩
      have hcompl := probEvent_compl ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl, hδ0]
  have hbad_le : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad ≤ δ / 4 + δ / 4 :=
    probEvent_bindSigma_le _ _ Good Bad (by positivity) hcal_fail hcond_fail
  have hcompl := probEvent_compl (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad
  have hnn : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ => ¬ Bad τ) =
      probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
        (P_prot.totalQueries τ : ℝ) ≤ QBound ∧ (P_prot.batchSize τ : ℝ) ≤ BBound ∧
        ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2) := by
    unfold probEvent; refine Finset.sum_congr ?_ fun _ _ => rfl; ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, not_not]
  rw [← hnn, hcompl]; linarith only [hbad_le, hδ0]

/-! #### 3.3 Corollary L.1 (`cor_adapt_uccsd_of_tomo`), Compiled Branches & Product-Formula Companion -/

/-- **Corollary L.1 (`cor_adapt_uccsd_of_tomo`, `thm:adapt-uccsd`, `app_extensions.tex:86–260`):**
    Complete non-vacuous state-independent ideal residual-amplified gradient estimation theorem
    (`∃ P_prot : TwoStageGradProtocol, ∀ ψ_ref`) covering BOTH:
    1. **Appended gates (`T = 1`, `V_s = I`):** pair-query, fresh-batch, and retained-batch;
    2. **Continuous evolution (`U(θ) = exp(-i T K(θ)) U_ref`, `T > 0`, `‖H₀‖ ≤ κ`):**
       exact Duhamel derivative (`HasDerivAt`) + dyadic grid discretization (`bias ≤ ε / 8`)
       for ALL THREE branches (Pauli pair-query, fresh-batch, and retained-batch)! -/
theorem cor_adapt_uccsd_of_tomo (ptomo : PauliTomoOracle) (gtomo : GeneralTomoOracle)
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
    -- Part 1: Appended gates (`T = 1`, `V_s = I`) — Pair, Fresh, Retained (`∃ P_prot, ∀ ψ_ref`).
    ((∃ P_pair : TwoStageGradProtocol n (Fin B_tied → ℝ),
        (∀ τ : P_pair.Transcript, P_pair.batchSize τ ≤ 2 ∧ P_pair.liveQubits τ ≤ 2 * (n + 1) + a_H) ∧
        ∀ (ψ_ref : Ket (QubitVec n)),
          let ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
          let Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
          let x₁ := max 1 (Δ / ε)
          let appTarget : Fin B_tied → ℝ := fun b =>
            ∑ j : Fin M, β_mat b j * gradDir H (MState.pure ψ) (pauliHerm (P j))
          1 - δ ≤ probEvent (P_pair.runLaw U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id ψ) (fun τ =>
            (P_pair.totalQueries τ : ℝ) ≤ (25500000 * (1 + ptomo.constC)) * β ^ 5 * L₁ * x₁ ^ 3 *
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
            (P_fresh.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L₁ * x₁ *
              (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
            (P_fresh.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x₁ ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
            (P_fresh.liveQubits τ : ℝ) ≤ (576 * (1 + gtomo.constC)) *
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
            (P_ret.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L₁ * x₁ *
              (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
            (P_ret.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x₁ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
            (∀ b : Fin B_tied, |P_ret.output τ b - appTarget b| ≤ ε)))) ∧
    -- Part 2: Continuous evolution — exact `HasDerivAt` + Pair, Fresh, Retained (`∃ P_prot, ∀ ψ_ref`).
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
            (P_pair.totalQueries τ : ℝ) ≤ (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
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
            (P_fresh.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
              (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
            (P_fresh.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
            (P_fresh.liveQubits τ : ℝ) ≤ (576 * (1 + gtomo.constC)) *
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
            (P_ret.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
              (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
            (P_ret.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
            (∀ b : Fin B_tied, |P_ret.output τ b - contTarget b| ≤ ε)))) := by
  intro hU0 L₁ L d₀ hV_id m_grid N_grid hN_grid V_grid hV_grid
  have hP_norm : ∀ j : Fin M, ‖(pauliHerm (P j)).mat‖ ≤ 1 := fun j => by
    rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (P j))
  have hP_BE : ∀ j : Fin M,
      IsBlockEncoding (unitaryZeroAncBlockEnc (pauliHerm (P j)).mat) (pauliHerm (P j)).mat 1 0 :=
    fun j => unitaryZeroAncBlockEnc_isBlockEncoding (pauliHerm (P j)) (pauliMat_sq_one (P j))
  have happ_eq : ∀ (ψ : Ket (QubitVec n)) (b : Fin B_tied),
      ∑ j : Fin M, β_mat b j * ((1 : ℝ) * probExpect finDirac0 (fun _ =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (pauliHerm (P j))))) =
      ∑ j : Fin M, β_mat b j * gradDir H (MState.pure ψ) (pauliHerm (P j)) := by
    intro ψ b
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconj1 : unitaryConjHerm (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (pauliHerm (P j)) = pauliHerm (P j) := by
      apply HermitianMat.ext_iff.mpr; simp [unitaryConjHerm_mat]
    rw [hconj1, probExpect_const, one_mul]
  have hN_ge : 16 * β * T ^ 2 * lamH * κ / ε ≤ (N_grid : ℝ) := by
    have h1 : Nat.ceil (16 * β * T ^ 2 * lamH * κ / ε) ≤ N_grid :=
      (le_max_right 1 _).trans (Nat.le_pow_clog (by norm_num) _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hgrid_bias : ∀ (ψ : Ket (QubitVec n)) (b : Fin B_tied),
      |(∑ j : Fin M, β_mat b j * (T * probExpect (finUniformDist N_grid hN_grid) (fun i =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (pauliHerm (P j)))))) -
        (∑ j : Fin M, β_mat b j * ∫ s in (0 : ℝ)..T,
          gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (pauliHerm (P j))))| ≤ ε / 8 := by
    intro ψ b
    set Δ := vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec)
    have hΔ_le : Δ ≤ lamH := (grover_residual_aa_identity H hlam U_H hBE_H ψ).2.1.2.2.1
    have hdiff : (∑ j : Fin M, β_mat b j * (T * probExpect (finUniformDist N_grid hN_grid) (fun i =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (pauliHerm (P j)))))) -
          (∑ j : Fin M, β_mat b j * ∫ s in (0 : ℝ)..T,
            gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (pauliHerm (P j)))) =
        ∑ j : Fin M, β_mat b j * ((T * probExpect (finUniformDist N_grid hN_grid) (fun i =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid i) (pauliHerm (P j))))) -
          ∫ s in (0 : ℝ)..T, gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (pauliHerm (P j)))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff]
    calc |∑ j : Fin M, β_mat b j * _|
        ≤ ∑ j : Fin M, |β_mat b j * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, |β_mat b j| * (2 * T ^ 2 * lamH * κ / (N_grid : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_sub_comm]
          have hbj := continuous_suffix_grid_bias_le H H₀ (pauliHerm (P j)) (hP_norm j) ψ hT hN_grid
          have hle_j : 2 * T ^ 2 * Δ * ‖H₀.mat‖ / (N_grid : ℝ) ≤ 2 * T ^ 2 * lamH * κ / (N_grid : ℝ) := by
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N_grid)
            have h1 : Δ * ‖H₀.mat‖ ≤ lamH * κ := mul_le_mul hΔ_le hH0_norm (norm_nonneg _) hlam.le
            have hT2 : 0 ≤ 2 * T ^ 2 := by positivity
            calc 2 * T ^ 2 * Δ * ‖H₀.mat‖ = (2 * T ^ 2) * (Δ * ‖H₀.mat‖) := by ring
              _ ≤ (2 * T ^ 2) * (lamH * κ) := mul_le_mul_of_nonneg_left h1 hT2
              _ = 2 * T ^ 2 * lamH * κ := by ring
          exact mul_le_mul_of_nonneg_left (hbj.trans hle_j) (abs_nonneg _)
      _ = (∑ j : Fin M, |β_mat b j|) * (2 * T ^ 2 * lamH * κ / (N_grid : ℝ)) := by rw [← Finset.sum_mul]
      _ ≤ β * (2 * T ^ 2 * lamH * κ / (N_grid : ℝ)) := mul_le_mul_of_nonneg_right (hβ_row b) (by positivity)
      _ ≤ ε / 8 := by
          have hNpos : (0 : ℝ) < (N_grid : ℝ) := Nat.cast_pos.mpr hN_grid
          rw [mul_div_assoc', div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 8)]
          have h1 := (div_le_iff₀ hε).mp hN_ge; linarith
  -- Part 1: instantiate each core driver ONCE independent of `ψ_ref`!
  rcases cor_adapt_uccsd_core_pauli_of_tomo ptomo hM H hlam U_H hBE_H P
      finDirac0 (fun _ => 1) hV_id zero_lt_one β_mat hβ hβ_row hε hδ0 hδ1 with ⟨P1_pair, hdet1, hacc1_pair⟩
  rcases cor_adapt_uccsd_core_general_fresh_of_tomo gtomo hM (le_refl 0) H hlam U_H hBE_H
      (fun j => pauliHerm (P j)) hP_norm (fun j => unitaryZeroAncBlockEnc (pauliHerm (P j)).mat)
      hP_BE finDirac0 (fun _ => 1) hV_id zero_lt_one β_mat hβ hβ_row hε hδ0 hδ1 with ⟨P1_fresh, hacc1_fresh⟩
  rcases cor_adapt_uccsd_core_general_retained_of_tomo gtomo hM (le_refl 0) H hlam U_H hBE_H
      (fun j => pauliHerm (P j)) hP_norm (fun j => unitaryZeroAncBlockEnc (pauliHerm (P j)).mat)
      hP_BE finDirac0 (fun _ => 1) hV_id zero_lt_one β_mat hβ hβ_row hε hδ0 hδ1 with ⟨P1_ret, hacc1_ret⟩
  -- Part 2: instantiate each core driver ONCE on `(finUniformDist N_grid, V_grid)` independent of `ψ_ref`!
  rcases cor_adapt_uccsd_core_pauli_of_tomo ptomo hM H hlam U_H hBE_H P
      (finUniformDist N_grid hN_grid) V_grid hV_grid hT β_mat hβ hβ_row hε hδ0 hδ1 with ⟨P2_pair, hdet2, hacc2_pair⟩
  rcases cor_adapt_uccsd_core_general_fresh_of_tomo gtomo hM (le_refl 0) H hlam U_H hBE_H
      (fun j => pauliHerm (P j)) hP_norm (fun j => unitaryZeroAncBlockEnc (pauliHerm (P j)).mat)
      hP_BE (finUniformDist N_grid hN_grid) V_grid hV_grid hT β_mat hβ hβ_row hε hδ0 hδ1 with ⟨P2_fresh, hacc2_fresh⟩
  rcases cor_adapt_uccsd_core_general_retained_of_tomo gtomo hM (le_refl 0) H hlam U_H hBE_H
      (fun j => pauliHerm (P j)) hP_norm (fun j => unitaryZeroAncBlockEnc (pauliHerm (P j)).mat)
      hP_BE (finUniformDist N_grid hN_grid) V_grid hV_grid hT β_mat hβ hβ_row hε hδ0 hδ1 with ⟨P2_ret, hacc2_ret⟩
  refine ⟨⟨⟨P1_pair, hdet1, fun ψ_ref => ?_⟩, ⟨P1_fresh, fun ψ_ref => ?_⟩, ⟨P1_ret, fun ψ_ref => ?_⟩⟩,
    ⟨fun ψ_ref b => ?_, ⟨P2_pair, hdet2, fun ψ_ref => ?_⟩, ⟨P2_fresh, fun ψ_ref => ?_⟩, ⟨P2_ret, fun ψ_ref => ?_⟩⟩⟩
  · set ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
    refine (hacc1_pair ψ).trans (probEvent_mono _ fun τ hτ => ?_)
    refine ⟨by simpa [L₁, d₀] using hτ.1, fun i => ?_⟩
    have := hτ.2 i; dsimp only at this; rw [happ_eq ψ i] at this; linarith
  · set ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
    refine (hacc1_fresh ψ).trans (probEvent_mono _ fun τ hτ => ?_)
    refine ⟨by simpa [L₁] using hτ.1, by simpa using hτ.2.1, by simpa using hτ.2.2.1, fun i => ?_⟩
    have := hτ.2.2.2 i; dsimp only at this; rw [happ_eq ψ i] at this; linarith
  · set ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
    refine (hacc1_ret ψ).trans (probEvent_mono _ fun τ hτ => ?_)
    refine ⟨by simpa [L₁] using hτ.1, by simpa using hτ.2.1, fun i => ?_⟩
    have := hτ.2.2 i; dsimp only at this; rw [happ_eq ψ i] at this; linarith
  · set ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
    have hρ0_eq : unitaryConjState (unitaryEvol H₀ T * U_ref) hU0 (MState.pure ψ_ref) = MState.pure ψ :=
      unitaryConjState_pure (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
    have hd := grad_continuous_tied_deriv H H₀ (fun j => pauliHerm (P j)) (β_mat b) T U_ref hU_ref (MState.pure ψ_ref)
    have hK0 : H₀ + ((0 : ℝ) / 2 : ℝ) • (∑ j : Fin M, β_mat b j • pauliHerm (P j)) = H₀ := by simp
    have hρ_eq : unitaryConjState (unitaryEvol (H₀ + ((0 : ℝ) / 2 : ℝ) •
        ∑ j : Fin M, β_mat b j • pauliHerm (P j)) T * U_ref)
        (Submonoid.mul_mem _ (unitaryEvol_unitary _ T) hU_ref) (MState.pure ψ_ref) = MState.pure ψ := by
      convert hρ0_eq using 2; rw [hK0]
    simpa only [hρ_eq] using hd
  · set ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
    refine (hacc2_pair ψ).trans (probEvent_mono _ fun τ hτ => ?_)
    refine ⟨hτ.1, fun i => ?_⟩
    have htri := abs_sub_le (P2_pair.output τ i)
      (∑ j : Fin M, β_mat i j * (T * probExpect (finUniformDist N_grid hN_grid) (fun s =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid s) (pauliHerm (P j))))))
      (∑ j : Fin M, β_mat i j * ∫ s in (0 : ℝ)..T,
        gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (pauliHerm (P j))))
    linarith [hτ.2 i, hgrid_bias ψ i]
  · set ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
    refine (hacc2_fresh ψ).trans (probEvent_mono _ fun τ hτ => ?_)
    refine ⟨hτ.1, hτ.2.1, by simpa using hτ.2.2.1, fun i => ?_⟩
    have htri := abs_sub_le (P2_fresh.output τ i)
      (∑ j : Fin M, β_mat i j * (T * probExpect (finUniformDist N_grid hN_grid) (fun s =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid s) (pauliHerm (P j))))))
      (∑ j : Fin M, β_mat i j * ∫ s in (0 : ℝ)..T,
        gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (pauliHerm (P j))))
    linarith [hτ.2.2.2 i, hgrid_bias ψ i]
  · set ψ := unitaryMulKet (unitaryEvol H₀ T * U_ref) hU0 ψ_ref
    refine (hacc2_ret ψ).trans (probEvent_mono _ fun τ hτ => ?_)
    refine ⟨hτ.1, hτ.2.1, fun i => ?_⟩
    have htri := abs_sub_le (P2_ret.output τ i)
      (∑ j : Fin M, β_mat i j * (T * probExpect (finUniformDist N_grid hN_grid) (fun s =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_grid s) (pauliHerm (P j))))))
      (∑ j : Fin M, β_mat i j * ∫ s in (0 : ℝ)..T,
        gradDir H (MState.pure ψ) (unitaryConjHerm (unitaryEvol H₀ (T - s)) (pauliHerm (P j))))
    linarith [hτ.2.2 i, hgrid_bias ψ i]


private lemma compiled_stage1_and_gate_bounds (sk : SolovayKitaevSpec)
    {n M a_H : ℕ} (hM : 2 ≤ M) {A β L δ S_extra : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hA_le : 1 < A) (hA_eq : A = 2 * β * L)
    (hβL0 : 0 ≤ β * L) (hSe0 : 0 ≤ S_extra) :
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + S_extra + (M : ℝ) + (1 + β * L) + paperLog (1 / δ)
    let p_prec : ℕ := max 1 (m_bits + k_med + n + a_H + 8)
    let gateCost : ℕ := (n + a_H + 1) + sk.gateCount 2 p_prec + sk.bitOps 2 p_prec
    4 ≤ S_base ∧
    (m_bits : ℝ) ≤ 16 + 2 * β * L ∧
    (p_prec : ℝ) ≤ 32 * S_base ∧
    (((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) ≤ 11264 * S_base ^ 3 ∧
    (gateCost : ℝ) ≤ 2 * (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) *
      (32 : ℝ) ^ (sk.polyDeg + 1) * S_base ^ (sk.polyDeg + 1) := by
  intro m_bits k_med S_base p_prec gateCost
  have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpl1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
  have hS_ge4 : 4 ≤ S_base := by dsimp only [S_base]; linarith
  have hm_le : (m_bits : ℝ) ≤ 16 + 2 * β * L := by
    have hc_pos : 1 ≤ Nat.ceil (8192 * A) := by
      have : (1 : ℝ) ≤ 8192 * A := by linarith
      exact_mod_cast this.trans (Nat.le_ceil _)
    have hclog : (m_bits : ℝ) ≤ 1 + Real.logb 2 (Nat.ceil (8192 * A) : ℝ) :=
      nat_clog_le_one_add_logb hc_pos
    have hceil_le : (Nat.ceil (8192 * A) : ℝ) ≤ 16384 * A := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 8192 * A); linarith
    have h1 : Real.logb 2 (Nat.ceil (8192 * A) : ℝ) ≤ Real.logb 2 (16384 * A) :=
      Real.logb_le_logb_of_le (by norm_num)
        (lt_of_lt_of_le zero_lt_one ((by linarith : (1 : ℝ) ≤ 8192 * A).trans (Nat.le_ceil _))) hceil_le
    rw [Real.logb_mul (by norm_num) (by linarith)] at h1
    have hlog16384 : Real.logb 2 16384 = 14 := by
      rw [show (16384 : ℝ) = 2 ^ (14 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have hlogA : Real.logb 2 A ≤ A := logb_two_le_self hA_le.le
    rw [hlog16384] at h1
    rw [hA_eq] at hclog h1 hlogA
    linarith only [hclog, h1, hlogA]
  have hk_le : (k_med : ℝ) ≤ 6 * paperLog (1 / δ) := by
    have h := two_mul_clog_ceil_four_div_le hδ0 hδ1
    push_cast at h; linarith
  have hp_le : (p_prec : ℝ) ≤ 32 * S_base := by
    have hsum : ((m_bits + k_med + n + a_H + 8 : ℕ) : ℝ) ≤ 32 * S_base := by
      push_cast; dsimp only [S_base] at hS_ge4 ⊢
      have hn' : (n : ℝ) + (a_H : ℝ) = ((n + a_H : ℕ) : ℝ) := by push_cast; ring
      linarith [hm_le, hk_le, hS_ge4, hn']
    have hmax : (p_prec : ℝ) ≤ max 1 ((m_bits + k_med + n + a_H + 8 : ℕ) : ℝ) := by
      dsimp only [p_prec]; exact_mod_cast le_rfl
    exact hmax.trans (max_le (by linarith) hsum)
  have hqft_le : (((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) ≤ 11264 * S_base ^ 3 := by
    push_cast
    have h2k : (2 * (k_med : ℝ) + 1) ≤ 11 * S_base := by
      have h := two_mul_clog_ceil_four_div_le hδ0 hδ1
      push_cast at h; dsimp only [S_base]; linarith
    have hmS : (m_bits : ℝ) ≤ 32 * S_base := by dsimp only [S_base] at hS_ge4 ⊢; linarith
    have hm2 : (m_bits : ℝ) ^ 2 ≤ (32 * S_base) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmS 2
    have hmul := mul_le_mul h2k hm2 (sq_nonneg _) (by positivity)
    linarith [hmul, show (11 * S_base) * (32 * S_base) ^ 2 = 11264 * S_base ^ 3 by ring]
  have hgate_le : (gateCost : ℝ) ≤ 2 * (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) *
      (32 : ℝ) ^ (sk.polyDeg + 1) * S_base ^ (sk.polyDeg + 1) := by
    dsimp only [gateCost]; rw [Nat.cast_add, Nat.cast_add]
    have h1 := sk.gateCount_poly 2 p_prec (le_max_left _ _)
    have h2 := sk.bitOps_poly 2 p_prec (le_max_left _ _)
    have h22 : ((2 : ℝ) ^ (2 : ℕ)) = 4 := by norm_num
    rw [h22] at h1 h2
    have hS1 : 1 ≤ S_base := by linarith
    have hp_pow : (p_prec : ℝ) ^ sk.polyDeg ≤ (32 * S_base) ^ (sk.polyDeg + 1) := by
      calc (p_prec : ℝ) ^ sk.polyDeg
          ≤ (32 * S_base) ^ sk.polyDeg := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le _
        _ ≤ (32 * S_base) ^ (sk.polyDeg + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    rw [mul_pow] at hp_pow
    have hC := sk.constC_pos.le
    have hsk : (sk.gateCount 2 p_prec : ℝ) + (sk.bitOps 2 p_prec : ℝ) ≤
        2 * (sk.constC * (4 : ℝ) ^ sk.polyDeg) * ((32 : ℝ) ^ (sk.polyDeg + 1) * S_base ^ (sk.polyDeg + 1)) := by
      have hsum : (sk.gateCount 2 p_prec : ℝ) + (sk.bitOps 2 p_prec : ℝ) ≤
          2 * (sk.constC * (4 : ℝ) ^ sk.polyDeg) * (p_prec : ℝ) ^ sk.polyDeg := by linarith [h1, h2]
      exact hsum.trans (mul_le_mul_of_nonneg_left hp_pow (by positivity))
    have hlin : ((n + a_H + 1 : ℕ) : ℝ) ≤
        2 * ((32 : ℝ) ^ (sk.polyDeg + 1) * S_base ^ (sk.polyDeg + 1)) := by
      have hna : ((n + a_H + 1 : ℕ) : ℝ) ≤ 2 * S_base := by
        rw [Nat.cast_add]; dsimp only [S_base] at hS_ge4 ⊢; push_cast; linarith
      have hS_pow : S_base ≤ (32 : ℝ) ^ (sk.polyDeg + 1) * S_base ^ (sk.polyDeg + 1) := by
        have h1' : S_base ≤ S_base ^ (sk.polyDeg + 1) := by
          simpa using pow_le_pow_right₀ hS1 (show 1 ≤ sk.polyDeg + 1 by omega)
        have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ (sk.polyDeg + 1) := one_le_pow₀ (by norm_num)
        exact h1'.trans (le_mul_of_one_le_left (by positivity) h32)
      linarith
    have hR : 2 * ((32 : ℝ) ^ (sk.polyDeg + 1) * S_base ^ (sk.polyDeg + 1)) +
        2 * (sk.constC * (4 : ℝ) ^ sk.polyDeg) * ((32 : ℝ) ^ (sk.polyDeg + 1) * S_base ^ (sk.polyDeg + 1)) =
        2 * (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) * (32 : ℝ) ^ (sk.polyDeg + 1) * S_base ^ (sk.polyDeg + 1) := by
      ring
    linarith [hlin, hsk, hR]
  exact ⟨hS_ge4, hm_le, hp_le, hqft_le, hgate_le⟩

/-- Stage-1 QPE query bound `4 * (2 * k_med + 1) * (M_grid - 1) ≤ 1441792 * β * L * log(M / δ)`
    for any `A = 2 * β * L > 1`, `M ≥ 2`, `0 < δ < 1/2`. -/
private lemma compiled_cal_queries_bd {M : ℕ} {A β L δ : ℝ}
    (hM : 2 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hA_le : 1 < A) (hA_eq : A = 2 * β * L) :
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let M_grid := 2 ^ m_bits
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    ((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ) ≤
      1441792 * β * L * paperLog ((M : ℝ) / δ) := by
  intro m_bits M_grid k_med
  have hmed_bd := two_mul_clog_ceil_four_div_le hδ0 hδ1
  have hlog_mono : paperLog (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
    paperLog_mono (by positivity) (div_le_div_of_nonneg_right
      (by exact_mod_cast (show 1 ≤ M by omega)) hδ0.le)
  have hM_le : ((M_grid - 1 : ℕ) : ℝ) ≤ 16384 * A := by
    have hm_gt1 : 1 < Nat.ceil (8192 * A) := by
      have h2 : (2 : ℝ) ≤ 8192 * A := by linarith
      have h2c : (2 : ℕ) ≤ Nat.ceil (8192 * A) := by exact_mod_cast h2.trans (Nat.le_ceil _)
      omega
    have hc_pos : 1 ≤ m_bits := Nat.clog_pos (by norm_num) hm_gt1
    have hlt : 2 ^ (m_bits - 1) < Nat.ceil (8192 * A) :=
      Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hm_gt1
    have hpow : M_grid = 2 * 2 ^ (m_bits - 1) := by
      dsimp only [M_grid]
      conv_lhs => rw [show m_bits = (m_bits - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have h2m : M_grid ≤ 2 * (Nat.ceil (8192 * A) - 1) := by omega
    have hM_cast : (M_grid : ℝ) ≤ 2 * ((Nat.ceil (8192 * A) - 1 : ℕ) : ℝ) := by exact_mod_cast h2m
    have hsub1 : ((Nat.ceil (8192 * A) - 1 : ℕ) : ℝ) = (Nat.ceil (8192 * A) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hceil : (Nat.ceil (8192 * A) : ℝ) < 8192 * A + 1 := Nat.ceil_lt_add_one (by linarith)
    have h1 : ((M_grid - 1 : ℕ) : ℝ) ≤ (M_grid : ℝ) := by exact_mod_cast Nat.sub_le M_grid 1
    linarith
  rw [Nat.cast_mul, Nat.cast_mul]
  have hA_pos : 0 < A := lt_trans zero_lt_one hA_le
  calc (4 : ℝ) * (((2 * k_med + 1 : ℕ) : ℝ) * ((M_grid - 1 : ℕ) : ℝ))
      ≤ 4 * (((2 * k_med + 1 : ℕ) : ℝ) * (16384 * A)) := by gcongr
    _ ≤ 4 * ((11 * paperLog ((M : ℝ) / δ)) * (16384 * A)) := by
        have hle : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) := by linarith
        gcongr
    _ = 1441792 * β * L * paperLog ((M : ℝ) / δ) := by rw [hA_eq]; ring

/-- Shared polynomial work-count assembler for compiled Corollary L.1 (Pauli and General branches):
    combines Stage-1 QPE, Stage-2 amplification/reflection, QFT, Solovay-Kitaev synthesis, and
    Stage-2 tomography work into `(2 * K_q + 1) * (1 + C_t + T_t) * (1 + sk_C * 4^sk_deg) * 32^D * S^D`. -/
private lemma compiled_work_assemble
    {q_cal q_tomo q_qft gateCost wk_r q_exp D_work sk_deg : ℕ}
    {S_base C_t T_t sk_C K_q K_tomo : ℝ}
    (hS1 : 1 ≤ S_base) (hC0 : 0 ≤ C_t) (hT0 : 0 ≤ T_t) (hSK0 : 0 ≤ sk_C)
    (hq_exp : 3 ≤ q_exp) (hD_le : sk_deg + (q_exp + 1) ≤ D_work)
    (hKq_ge : 1453056 ≤ K_q) (hKtomo_le : K_tomo ≤ K_q)
    (hcal : (q_cal : ℝ) ≤ 1441792 * S_base ^ 2)
    (hqft : (q_qft : ℝ) ≤ 11264 * S_base ^ 3)
    (htomo : (q_tomo : ℝ) ≤ K_tomo * C_t * S_base ^ q_exp)
    (hgate : (gateCost : ℝ) ≤
      2 * (1 + sk_C * (4 : ℝ) ^ sk_deg) * (32 : ℝ) ^ (sk_deg + 1) * S_base ^ (sk_deg + 1))
    (hwk : (wk_r : ℝ) ≤ T_t * (32 : ℝ) ^ D_work * S_base ^ D_work) :
    (((q_cal + q_tomo + q_qft) * gateCost + wk_r : ℕ) : ℝ) ≤
      (2 * K_q + 1) * (1 + C_t + T_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg) *
        (32 : ℝ) ^ D_work * S_base ^ D_work := by
  have hS0 : 0 ≤ S_base := by linarith
  have hSq_nn : 0 ≤ S_base ^ q_exp := pow_nonneg hS0 _
  have hS2q : S_base ^ 2 ≤ S_base ^ q_exp := pow_le_pow_right₀ hS1 (by omega)
  have hS3q : S_base ^ 3 ≤ S_base ^ q_exp := pow_le_pow_right₀ hS1 (by omega)
  have htotQ : ((q_cal + q_tomo + q_qft : ℕ) : ℝ) ≤ K_q * (1 + C_t) * S_base ^ q_exp := by
    rw [Nat.cast_add, Nat.cast_add]
    have h1 : 1441792 * S_base ^ 2 + 11264 * S_base ^ 3 ≤ K_q * S_base ^ q_exp := by
      have ha : 1441792 * S_base ^ 2 + 11264 * S_base ^ 3 ≤ 1453056 * S_base ^ q_exp := by
        linarith only [hS2q, hS3q]
      have hb : 1453056 * S_base ^ q_exp ≤ K_q * S_base ^ q_exp :=
        mul_le_mul_of_nonneg_right hKq_ge hSq_nn
      linarith only [ha, hb]
    have h2 : K_tomo * C_t * S_base ^ q_exp ≤ K_q * C_t * S_base ^ q_exp := by
      have hcS : 0 ≤ C_t * S_base ^ q_exp := mul_nonneg hC0 hSq_nn
      have h := mul_le_mul_of_nonneg_right hKtomo_le hcS
      simpa only [mul_assoc] using h
    have h3 : K_q * S_base ^ q_exp + K_q * C_t * S_base ^ q_exp = K_q * (1 + C_t) * S_base ^ q_exp := by ring
    linarith only [hcal, hqft, htomo, h1, h2, h3]
  have hsk4_nn : 0 ≤ sk_C * (4 : ℝ) ^ sk_deg := by positivity
  have h1sk_ge : 1 ≤ 1 + sk_C * (4 : ℝ) ^ sk_deg := by linarith only [hsk4_nn]
  have h32_le : (32 : ℝ) ^ (sk_deg + 1) ≤ (32 : ℝ) ^ D_work :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hSD_le : S_base ^ (sk_deg + (q_exp + 1)) ≤ S_base ^ D_work :=
    pow_le_pow_right₀ hS1 hD_le
  have hbase_nn : 0 ≤ (32 : ℝ) ^ D_work * S_base ^ D_work := by positivity
  have hprod : ((q_cal + q_tomo + q_qft : ℕ) : ℝ) * (gateCost : ℝ) ≤
      (2 * K_q) * (1 + C_t + T_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg) *
        (32 : ℝ) ^ D_work * S_base ^ D_work := by
    have h1 := mul_le_mul htotQ hgate (Nat.cast_nonneg _) (by positivity)
    have h2 : K_q * (1 + C_t) * S_base ^ q_exp *
          (2 * (1 + sk_C * (4 : ℝ) ^ sk_deg) * (32 : ℝ) ^ (sk_deg + 1) * S_base ^ (sk_deg + 1)) =
        ((2 * K_q) * (1 + C_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg)) *
          ((32 : ℝ) ^ (sk_deg + 1) * S_base ^ (sk_deg + (q_exp + 1))) := by
      have hexp : S_base ^ q_exp * S_base ^ (sk_deg + 1) = S_base ^ (sk_deg + (q_exp + 1)) := by
        rw [← pow_add]; congr 1; omega
      calc K_q * (1 + C_t) * S_base ^ q_exp *
            (2 * (1 + sk_C * (4 : ℝ) ^ sk_deg) * (32 : ℝ) ^ (sk_deg + 1) * S_base ^ (sk_deg + 1))
          = ((2 * K_q) * (1 + C_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg)) *
              ((32 : ℝ) ^ (sk_deg + 1) * (S_base ^ q_exp * S_base ^ (sk_deg + 1))) := by ring
        _ = _ := by rw [hexp]
    have h3 : (32 : ℝ) ^ (sk_deg + 1) * S_base ^ (sk_deg + (q_exp + 1)) ≤
        (32 : ℝ) ^ D_work * S_base ^ D_work :=
      mul_le_mul h32_le hSD_le (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3
      (show 0 ≤ (2 * K_q) * (1 + C_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg) by positivity)
    have h5 : (2 * K_q) * (1 + C_t) ≤ (2 * K_q) * (1 + C_t + T_t) :=
      mul_le_mul_of_nonneg_left (by linarith only [hT0]) (by linarith only [hKq_ge])
    have h6 := mul_le_mul_of_nonneg_right h5
      (show 0 ≤ (1 + sk_C * (4 : ℝ) ^ sk_deg) * ((32 : ℝ) ^ D_work * S_base ^ D_work) by positivity)
    calc ((q_cal + q_tomo + q_qft : ℕ) : ℝ) * (gateCost : ℝ)
        ≤ ((2 * K_q) * (1 + C_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg)) *
            ((32 : ℝ) ^ D_work * S_base ^ D_work) := by linarith only [h1, h2, h4]
      _ = ((2 * K_q) * (1 + C_t)) * ((1 + sk_C * (4 : ℝ) ^ sk_deg) *
            ((32 : ℝ) ^ D_work * S_base ^ D_work)) := by ring
      _ ≤ ((2 * K_q) * (1 + C_t + T_t)) * ((1 + sk_C * (4 : ℝ) ^ sk_deg) *
            ((32 : ℝ) ^ D_work * S_base ^ D_work)) := h6
      _ = (2 * K_q) * (1 + C_t + T_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg) *
            (32 : ℝ) ^ D_work * S_base ^ D_work := by ring
  have hwt : (wk_r : ℝ) ≤
      (1 + C_t + T_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg) * (32 : ℝ) ^ D_work * S_base ^ D_work := by
    have ha : T_t ≤ (1 + C_t + T_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg) :=
      le_trans (by linarith only [hC0]) (le_mul_of_one_le_right (by linarith only [hC0, hT0]) h1sk_ge)
    have hb := mul_le_mul_of_nonneg_right ha hbase_nn
    calc (wk_r : ℝ) ≤ T_t * ((32 : ℝ) ^ D_work * S_base ^ D_work) := by simpa only [mul_assoc] using hwk
      _ ≤ ((1 + C_t + T_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg)) * ((32 : ℝ) ^ D_work * S_base ^ D_work) := hb
      _ = _ := by ring
  have hcast : (((q_cal + q_tomo + q_qft) * gateCost + wk_r : ℕ) : ℝ) =
      ((q_cal + q_tomo + q_qft : ℕ) : ℝ) * (gateCost : ℝ) + (wk_r : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul]
  rw [hcast]
  calc ((q_cal + q_tomo + q_qft : ℕ) : ℝ) * (gateCost : ℝ) + (wk_r : ℝ)
      ≤ (2 * K_q) * (1 + C_t + T_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg) *
            (32 : ℝ) ^ D_work * S_base ^ D_work +
          (1 + C_t + T_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg) *
            (32 : ℝ) ^ D_work * S_base ^ D_work := add_le_add hprod hwt
    _ = (2 * K_q + 1) * (1 + C_t + T_t) * (1 + sk_C * (4 : ℝ) ^ sk_deg) *
          (32 : ℝ) ^ D_work * S_base ^ D_work := by ring

/-- Stage-2 compiled Pauli tomography family for `cor_adapt_uccsd_compiled_of_tomo` (`1 < A`). -/
private lemma compiled_pauli_stage2 (sk : SolovayKitaevSpec) (ptomo : PauliTomoCompiledOracle sk)
    {n M a_H B_tied : ℕ} (hM : 2 ≤ M)
    {lamH T β ε δ : ℝ} (hlam : 0 < lamH) (hT : 0 < T) (hβ : 1 ≤ β)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (P : Fin M → PauliString n) (β_mat : Fin B_tied → Fin M → ℝ)
    (hA_le : 1 < lamH / (ε / (2 * β * T))) :
    let L := lamH * T / ε
    let τ_thr := ε / (2 * β * T)
    let A := lamH / τ_thr
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    let D_work : ℕ := max ptomo.polyDeg (sk.polyDeg + 8)
    let C_work : ℝ := 20000001 * (1 + ptomo.constC + ptomo.timeConst) *
      (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (M : ℝ) + (1 + β * L) + paperLog (1 / δ)
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let M_grid := 2 ^ m_bits
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    let CalType := Fin (2 * k_med + 1) → Fin M_grid
    let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
    let liftedP : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (P j)
    let p_prec : ℕ := max 1 (m_bits + k_med + n + a_H + 8)
    let gateCost : ℕ := (n + a_H + 1) + sk.gateCount 2 p_prec + sk.bitOps 2 p_prec
    ∀ runs : CalType,
      ∃ (r_r B_r lq_r wk_r : ℕ) (prot_r : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_r),
        B_r ≤ 2 ∧ lq_r ≤ 2 * (n + 1) + a_H ∧
        (∀ t : prot_r.Transcript,
          (((4 * ((2 * k_med + 1) * (M_grid - 1)) + 4 * (2 * r_r + 1) * AdaptiveBatchProtocol.transcriptCopies t +
            (2 * k_med + 1) * m_bits ^ 2) * gateCost + wk_r : ℕ) : ℝ) ≤ C_work * S_base ^ D_work) ∧
        (1 / 4 < A * t_hat runs →
          let r := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
          let k := 2 * r + 1
          let f_tilde := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
          let y := Nat.ceil (f_tilde / τ_thr)
          let η := 1 / (4 * (y : ℝ))
          r_r = r ∧
          (∀ t : prot_r.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
              ptomo.constC * η⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / (δ / 4))) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            (∀ raw : Fin M → ℝ,
              (∀ i : Fin M, |raw i - ρ.exp_val (pauliHerm (liftedP i))| ≤ η) →
              E (fun b => ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (-(raw j)))))) →
            1 - δ / 4 ≤ protocolEventProb prot_r ρ E) ∧
        (A * t_hat runs ≤ 1 / 4 →
          r_r = 0 ∧ (∀ t : prot_r.Transcript, AdaptiveBatchProtocol.transcriptCopies t = 0) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            E (fun _ => 0) → protocolEventProb prot_r ρ E = 1) := by
  intro L τ_thr A d₀ D_work C_work S_base m_bits M_grid k_med CalType t_hat liftedP p_prec gateCost runs
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hε.ne', hT.ne', hβ0]
  have hd0_eq : (pauliCommMatrix liftedP).rank / 2 = d₀ := by
    have hcomm := (pauli_product_comm_rank_le P P 1 (fun a => by simp [Matrix.one_apply])).2.2.1 Pauli1.Y
    dsimp only [liftedP, d₀]; rw [hcomm]
  have hd0_le_M : d₀ ≤ M := by
    have hrank_le : (pauliCommMatrix P).rank ≤ M := by
      unfold Matrix.rank; exact (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
    exact (Nat.div_le_self _ 2).trans hrank_le
  have hS_eq : S_base = ((n + a_H : ℕ) : ℝ) + 0 + (M : ℝ) + (1 + β * L) + paperLog (1 / δ) := by
    dsimp only [S_base]; ring
  have hstg := compiled_stage1_and_gate_bounds sk (n := n) (a_H := a_H) hM hδ0 hδ1 hA_le hA_eq (by positivity) (le_refl 0)
  have hS_ge4 : 4 ≤ S_base := by have h := hstg.1; rwa [← hS_eq] at h
  have hS1 : 1 ≤ S_base := by linarith
  have hqft_bd : (((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) ≤ 11264 * S_base ^ 3 := by
    have h := hstg.2.2.2.1; rwa [← hS_eq] at h
  have hgate_bd : (gateCost : ℝ) ≤ 2 * (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) *
      (32 : ℝ) ^ (sk.polyDeg + 1) * S_base ^ (sk.polyDeg + 1) := by
    have h := hstg.2.2.2.2; rwa [← hS_eq] at h
  have hlogMδ_le_S : paperLog ((M : ℝ) / δ) ≤ S_base := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have h1δ : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; linarith
    have hmul : paperLog ((M : ℝ) / δ) ≤ paperLog (M : ℝ) + paperLog (1 / δ) := by
      rw [div_eq_mul_one_div]; exact paperLog_mul_le hM1 h1δ
    have hlogM_le : paperLog (M : ℝ) ≤ (M : ℝ) := paperLog_le_self hM1
    dsimp only [S_base]
    have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
    have hβL0 : 0 ≤ β * L := by positivity
    linarith
  have hQ_cal_bd : ((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ) ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) :=
    compiled_cal_queries_bd hM hδ0 hδ1 hA_le hA_eq
  have hQ_cal_S : ((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ) ≤ 1441792 * S_base ^ 2 := by
    have hβL_S : β * L ≤ S_base := by
      dsimp only [S_base]
      have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hpl : 0 ≤ paperLog (1 / δ) := (paperLog_pos _).le
      linarith
    calc ((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ)
        ≤ 1441792 * (β * L) * paperLog ((M : ℝ) / δ) := by simpa only [mul_assoc] using hQ_cal_bd
      _ ≤ 1441792 * S_base * S_base := by
          have h1 := mul_le_mul hβL_S hlogMδ_le_S (paperLog_pos _).le (by linarith)
          linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1441792)]
      _ = 1441792 * S_base ^ 2 := by ring
  have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
  have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  by_cases hbig : 1 / 4 < A * t_hat runs
  · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
    let k : ℕ := 2 * r + 1
    let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
    let y : ℕ := Nat.ceil (f_tilde / τ_thr)
    let η : ℝ := 1 / (4 * (y : ℝ))
    have hprops0 := (calib_least_odd_props hε hT hβ hlam (le_refl (0 : ℝ)) hlam.le hA_le hth_lo hth_hi hbig).1
    have hk_lt_3A : (k : ℝ) < 3 * A := hprops0.2.1
    have hy_ge1 : 1 ≤ y := hprops0.2.2.2.1
    have hy_worst : (y : ℝ) ≤ 2 * A + 1 := hprops0.2.2.2.2
    have hη0 : 0 < η := by
      dsimp only [η]
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
      positivity
    have hη1 : η < 1 := by
      dsimp only [η]; have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
      rw [div_lt_one (by positivity)]; linarith
    rcases ptomo.estimateCompiled (n + 1) M hM liftedP η (δ / 4) hη0 hη1 (by positivity) (by linarith) with
      ⟨B_t, lq_t, wk_t, rawProt, hNt_bd, hBt_bd, hlq_bd, hwk_bd, hacc_t⟩
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (-(raw j))))
    have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
    have hη_worst : η⁻¹ ≤ 16 * S_base := by
      have h1 : η⁻¹ ≤ 16 * β * L + 4 := by rw [hη_inv, hA_eq] at *; linarith [hy_worst]
      dsimp only [S_base]
      have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hpl : 0 ≤ paperLog (1 / δ) := (paperLog_pos _).le
      linarith
    have h4k_S : ((4 * k : ℕ) : ℝ) ≤ 24 * S_base := by
      push_cast; rw [hA_eq] at hk_lt_3A; dsimp only [S_base]
      have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hpl : 0 ≤ paperLog (1 / δ) := (paperLog_pos _).le
      linarith
    have hlogd_S : paperLog (2 + (d₀ : ℝ)) ≤ 2 * S_base := by
      have hd0_nn : (0 : ℝ) ≤ (d₀ : ℝ) := Nat.cast_nonneg d₀
      have h1 : paperLog (2 + (d₀ : ℝ)) ≤ 2 + (d₀ : ℝ) := paperLog_le_self (by linarith)
      have h2 : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd0_le_M
      dsimp only [S_base] at hS_ge4 ⊢
      have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
      have hβL0 : 0 ≤ β * L := by positivity
      have hpl : 0 ≤ paperLog (1 / δ) := (paperLog_pos _).le
      linarith
    have hlog4Mδ_S : paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * S_base := by
      have hMδ_ge1 : (1 : ℝ) ≤ (M : ℝ) / δ := by
        rw [one_le_div hδ0]; have hM2 : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); linarith only [hM2, hδ1]
      rw [show (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) by field_simp [hδ0.ne']]
      exact (paperLog_four_mul_le hMδ_ge1).trans (by linarith only [hlogMδ_le_S])
    have hwkt_le : (wk_t : ℝ) ≤ ptomo.timeConst * (32 : ℝ) ^ D_work * S_base ^ D_work := by
      have hlog4δ : paperLog (1 / (δ / 4)) ≤ 3 * paperLog (1 / δ) := by
        have h1δ : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; linarith
        rw [show 1 / (δ / 4) = 4 * (1 / δ) by field_simp [hδ0.ne']]
        exact paperLog_four_mul_le h1δ
      have harg : ((n + 1 : ℕ) : ℝ) + (M : ℝ) + η⁻¹ + paperLog (1 / (δ / 4)) ≤ 32 * S_base := by
        push_cast; dsimp only [S_base] at hS_ge4 ⊢
        have haH0 : (0 : ℝ) ≤ (a_H : ℝ) := Nat.cast_nonneg a_H
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hβL0 : 0 ≤ β * L := by positivity
        have hn' : (n : ℝ) + (a_H : ℝ) = ((n + a_H : ℕ) : ℝ) := by push_cast; ring
        linarith [hη_worst, hlog4δ, hS_ge4, hn']
      have hpow : (((n + 1 : ℕ) : ℝ) + (M : ℝ) + η⁻¹ + paperLog (1 / (δ / 4))) ^ ptomo.polyDeg ≤
          (32 * S_base) ^ D_work :=
        (pow_le_pow_left₀ (by have := inv_nonneg.mpr hη0.le; have := paperLog_pos (1 / (δ / 4)); positivity)
          harg _).trans (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
      rw [mul_pow] at hpow
      have hT0 := ptomo.timeConst_pos.le
      calc (wk_t : ℝ) ≤ ptomo.timeConst * _ := hwk_bd
        _ ≤ ptomo.timeConst * ((32 : ℝ) ^ D_work * S_base ^ D_work) := mul_le_mul_of_nonneg_left hpow hT0
        _ = ptomo.timeConst * (32 : ℝ) ^ D_work * S_base ^ D_work := by ring
    refine ⟨r, B_t, lq_t + a_H, wk_t, extMapProtocolOut postProc rawProt, hBt_bd, by omega, ?_, ?_,
      fun hle => (not_lt_of_ge hle hbig).elim⟩
    · intro tr
      rcases extMapProtocolOut_copies postProc rawProt tr with ⟨t₀, ht₀⟩
      rw [ht₀]
      have hC0 := ptomo.constC_pos.le
      have hNt_S : (AdaptiveBatchProtocol.transcriptCopies t₀ : ℝ) ≤ 393216 * ptomo.constC * S_base ^ 6 := by
        have h0 := hNt_bd t₀; rw [hd0_eq] at h0
        have hpow4 : η⁻¹ ^ 4 ≤ (16 * S_base) ^ 4 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_worst 4
        have h1 : ptomo.constC * η⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / (δ / 4)) ≤
            ptomo.constC * (16 * S_base) ^ 4 * (2 * S_base) * (3 * S_base) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hpow4 hC0) hlogd_S (paperLog_pos _).le (by positivity))
            hlog4Mδ_S (paperLog_pos _).le (by positivity)
        have h2 : ptomo.constC * (16 * S_base) ^ 4 * (2 * S_base) * (3 * S_base) =
            393216 * ptomo.constC * S_base ^ 6 := by generalize S_base = S; ring
        linarith only [h0, h1, h2]
      have h4kN_S : ((4 * (2 * r + 1) * AdaptiveBatchProtocol.transcriptCopies t₀ : ℕ) : ℝ) ≤
          9437184 * ptomo.constC * S_base ^ 7 := by
        rw [Nat.cast_mul]
        have h1 := mul_le_mul h4k_S hNt_S (Nat.cast_nonneg _) (by positivity)
        have h2 : 24 * S_base * (393216 * ptomo.constC * S_base ^ 6) =
            9437184 * ptomo.constC * S_base ^ 7 := by generalize S_base = S; ring
        linarith only [h1, h2]
      have hass := compiled_work_assemble (q_exp := 7) (K_q := 10000000) (K_tomo := 9437184)
        hS1 hC0 ptomo.timeConst_pos.le sk.constC_pos.le (by omega) (le_max_right _ _)
        (by norm_num) (by norm_num) hQ_cal_S hqft_bd h4kN_S hgate_bd hwkt_le
      simpa only [C_work, show (2 : ℝ) * 10000000 + 1 = 20000001 by norm_num] using hass
    · intro _
      refine ⟨rfl, fun t => ?_, fun ρ E _ hE => ?_⟩
      · rcases extMapProtocolOut_copies postProc rawProt t with ⟨t₀, ht₀⟩
        rw [ht₀]; have h := hNt_bd t₀; rwa [hd0_eq] at h
      · rw [extMapProtocolOut_event_prob]
        exact (hacc_t ρ).trans (probEvent_mono _ fun t ht => hE _ ht)
  · push Not at hbig
    refine ⟨0, 0, n + 1 + a_H, 0, .halt (fun _ => 0), Nat.zero_le _, by omega, ?_,
      fun hgt => (not_lt_of_ge hbig hgt).elim,
      fun _ => ⟨rfl, fun t => by cases t; rfl, fun ρ E _ hE => by rw [protocolEventProb_halt]; simp [hE]⟩⟩
    intro tr
    have h0q : ((4 * (2 * 0 + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤
        9437184 * ptomo.constC * S_base ^ 7 := by
      cases tr; change ((0 : ℕ) : ℝ) ≤ _; rw [Nat.cast_zero]; have := ptomo.constC_pos.le; positivity
    have hass := compiled_work_assemble (q_exp := 7) (D_work := D_work) (K_q := 10000000) (K_tomo := 9437184)
      hS1 ptomo.constC_pos.le ptomo.timeConst_pos.le sk.constC_pos.le (by omega) (le_max_right _ _)
      (by norm_num) (by norm_num) hQ_cal_S hqft_bd h0q hgate_bd
      (by
        rw [Nat.cast_zero]
        exact mul_nonneg (mul_nonneg ptomo.timeConst_pos.le (pow_nonneg (by norm_num) _))
          (pow_nonneg (by linarith only [hS1]) _))
    simpa only [C_work, show (2 : ℝ) * 10000000 + 1 = 20000001 by norm_num] using hass

/-- **Compiled Polynomial-Time Corollary L.1 — Pauli Pair Branch (`cor_adapt_uccsd_compiled_of_tomo`,
    `app_extensions.tex:98–99, 255–260`):**
    Under `SolovayKitaevSpec` and `PauliTomoCompiledOracle sk`, constructs ONE state-independent
    `TwoStageGradProtocol` and full worst-case compiled work count `workOps τ` accounting for
    Stage 1 QPE gates, Stage 2 worst-case residual-amplification/reflection gates (bounded EVEN ON
    CALIBRATION FAILURE via `k < 3 A` and `y ≤ 2 A + 1`), Solovay-Kitaev 2-qubit synthesis, and
    compiled tomography work. Simultaneously guarantees deterministic `workOps τ ≤ poly(S_base)`
    and TV-robust accuracy `≥ 1 - δ` for EVERY `ψ` and EVERY compiled distribution within TV `≤ δ / 4`! -/
theorem cor_adapt_uccsd_compiled_of_tomo (sk : SolovayKitaevSpec)
    (ptomo : PauliTomoCompiledOracle sk)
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
          (∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)) := by
  intro L d₀ D_work C_work S_base
  have hP_norm : ∀ j : Fin M, ‖(pauliHerm (P j)).mat‖ ≤ 1 := fun j => by
    rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (P j))
  let τ_thr : ℝ := ε / (2 * β * T)
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  let A : ℝ := lamH / τ_thr
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hε.ne', hT.ne', hβ0]
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hS_ge4 : 4 ≤ S_base := by
    dsimp only [S_base]
    have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hβL0 : 0 ≤ β * L := by positivity
    have hpl1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    linarith
  have hCw_pos : 0 < C_work := by
    dsimp only [C_work]; have := ptomo.constC_pos; have := ptomo.timeConst_pos; have := sk.constC_pos; positivity
  by_cases hA_le : A ≤ 1
  · let P0 : TwoStageGradProtocol n (Fin B_tied → ℝ) := TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)
    refine ⟨P0, fun _ => 0,
      fun _ => ⟨Nat.zero_le _, by dsimp [P0, TwoStageGradProtocol.liveQubits, TwoStageGradProtocol.constZero]; omega,
        by rw [Nat.cast_zero]; positivity⟩,
      fun ψ compDist _ => ?_⟩
    intro E Δ x target
    have hΔ_le_τ : Δ ≤ τ_thr := (grover_residual_aa_identity H hlam U_H hBE_H ψ).2.1.2.2.1.trans ((div_le_one hτ).mp hA_le)
    let Ev : P0.Transcript → Prop := fun τ =>
      (P0.totalQueries τ : ℝ) ≤ (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
        paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
      ∀ b : Fin B_tied, |P0.output τ b - target b| ≤ ε / 2
    have hok : ∀ τ, Ev τ := by
      intro τ; dsimp only [Ev, P0]
      rw [TwoStageGradProtocol.constZero_totalQueries, TwoStageGradProtocol.constZero_output, Nat.cast_zero]
      have hC := ptomo.constC_pos; have hd_pos := paperLog_pos (2 + (d₀ : ℝ))
      have hM_pos := paperLog_pos ((M : ℝ) / δ); have hx_ge1 : 1 ≤ x := le_max_left _ _
      refine ⟨by positivity, fun b => ?_⟩
      rw [zero_sub, abs_neg]
      calc |target b|
          ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ (fun j => pauliHerm (P j)) hP_norm
            p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
        _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_le_τ (by positivity)
        _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hT.ne', hβ0]
    have h1 : probEvent compDist Ev = 1 := by
      unfold probEvent; rw [Finset.filter_true_of_mem (fun τ _ => hok τ)]; exact compDist.normalized
    change 1 - δ ≤ probEvent compDist Ev
    rw [h1]; linarith
  push Not at hA_le
  let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
  let M_grid := 2 ^ m_bits
  let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
  let CalType := Fin (2 * k_med + 1) → Fin M_grid
  let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
  let liftedP : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (P j)
  let p_prec : ℕ := max 1 (m_bits + k_med + n + a_H + 8)
  let gateCost : ℕ := (n + a_H + 1) + sk.gateCount 2 p_prec + sk.bitOps 2 p_prec
  have hQ_cal_bd : ((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ) ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) :=
    compiled_cal_queries_bd hM hδ0 hδ1 hA_le hA_eq
  choose rOf batchOf lqOf wkOf protOf hB_of hlq_of hwk_of hbig_of hsmall_of using
    compiled_pauli_stage2 sk ptomo (a_H := a_H) hM hlam hT hβ hε hδ0 hδ1 P β_mat hA_le
  let P_prot : TwoStageGradProtocol n (Fin B_tied → ℝ) :=
    { m_bits := m_bits, k_med := k_med, rOf := rOf, batchOf := batchOf,
      liveQubitsOf := lqOf, protOf := protOf }
  let workOps : P_prot.Transcript → ℕ := fun τ =>
    (P_prot.totalQueries τ + (2 * k_med + 1) * m_bits ^ 2) * gateCost + wkOf τ.1
  refine ⟨P_prot, workOps, fun τ => ⟨hB_of τ.1, hlq_of τ.1, ?_⟩, fun ψ compDist htv => ?_⟩
  · simpa only [workOps, TwoStageGradProtocol.totalQueries, TwoStageGradProtocol.calQueries, P_prot, M_grid] using
      hwk_of τ.1 τ.2
  · intro E Δ x target
    have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
    have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
    have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
    have ht0 : 0 ≤ Real.arcsin (Δ / lamH) / Real.pi := hAA.2.1.2.2.2.1
    have ht1 : Real.arcsin (Δ / lamH) / Real.pi ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
    have hQPE := grover_qpe_calibration H hlam hA_le hδ0 U_H hBE_H ψ
    let t : ℝ := Real.arcsin (Δ / lamH) / Real.pi
    let QBound : ℝ := (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
      paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)
    have hcal_dom : (P_prot.calQueries : ℝ) ≤ 1441792 * β ^ 5 * L * x ^ 3 *
        paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by
      have hx_ge1 : 1 ≤ x := le_max_left _ _
      have hmul1 : 1 ≤ β ^ 4 * x ^ 3 * paperLog (2 + (d₀ : ℝ)) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) (one_le_pow₀ hx_ge1))
          (paperLog_ge_one _)
      have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
      have hbase : 0 ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by positivity
      calc (P_prot.calQueries : ℝ)
          ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := hQ_cal_bd
        _ = (1441792 * β * L * paperLog ((M : ℝ) / δ)) * 1 := by ring
        _ ≤ (1441792 * β * L * paperLog ((M : ℝ) / δ)) * (β ^ 4 * x ^ 3 * paperLog (2 + (d₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left hmul1 hbase
        _ = 1441792 * β ^ 5 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by ring
    let Good : P_prot.CalRuns → Prop := fun runs => |t_hat runs - t| ≤ 1 / (1024 * A)
    let GoodEv : P_prot.Transcript → Prop := fun τ =>
      (P_prot.totalQueries τ : ℝ) ≤ QBound ∧ ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2
    let Bad : P_prot.Transcript → Prop := fun τ => ¬ GoodEv τ
    have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_prot.m_bits P_prot.k_med ψ) (fun runs => ¬ Good runs) ≤ δ / 4 := by
      refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
      have hgt : 1 / (1024 * A) < |t_hat runs - t| := by dsimp only [Good] at hng; linarith
      exact lt_of_lt_of_le hgt (abs_clip0_half_sub_le ht0 ht1)
    have hcond_fail : ∀ runs : P_prot.CalRuns, Good runs →
        probEvent ((P_prot.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
          (fun tr => Bad ⟨runs, tr⟩) ≤ δ / 4 := by
      intro runs hgood
      have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
      have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
      by_cases hbig : 1 / 4 < A * t_hat runs
      · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
        let k : ℕ := 2 * r + 1
        let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
        let y : ℕ := Nat.ceil (f_tilde / τ_thr)
        let η : ℝ := 1 / (4 * (y : ℝ))
        rcases hbig_of runs hbig with ⟨hr_eq, hN_tr, hacc_r⟩
        have hprops := calib_least_odd_props hε hT hβ hlam hΔ0 hΔ_le hA_le hth_lo hth_hi hbig
        rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd, hsin_kt, _, ⟨_, hft_err⟩, hy_bd⟩
        have hy_ge1 : 1 ≤ y := hprops.1.2.2.2.1
        have hη0 : 0 < η := by
          dsimp only [η]
          have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
          positivity
        have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
        have hlog_4 : paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * paperLog ((M : ℝ) / δ) := by
          have hMδ_ge1 : (1 : ℝ) ≤ (M : ℝ) / δ := by
            rw [one_le_div hδ0]; have hM2 : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); linarith only [hM2, hδ1]
          rw [show (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) by field_simp [hδ0.ne']]
          exact paperLog_four_mul_le hMδ_ge1
        have hx_ge1 : 1 ≤ x := le_max_left _ _
        have hQ_all : ∀ tr : (P_prot.protOf runs).Transcript, (P_prot.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
          intro tr
          have hy_bd' : (y : ℝ) ≤ 6 * β * x := hy_bd
          have hη_le : η⁻¹ ≤ 24 * β * x := by rw [hη_inv]; linarith only [hy_bd']
          have hC0 := ptomo.constC_pos.le
          have hlogd0_nn : 0 ≤ paperLog (2 + (d₀ : ℝ)) := (paperLog_pos _).le
          have hlog4_nn : 0 ≤ paperLog ((M : ℝ) / (δ / 4)) := (paperLog_pos _).le
          have hNt' : (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
              ptomo.constC * (24 * β * x) ^ 4 * paperLog (2 + (d₀ : ℝ)) * (3 * paperLog ((M : ℝ) / δ)) :=
            (hN_tr tr).trans (mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_le 4) hC0) hlogd0_nn)
              hlog_4 hlog4_nn (by positivity))
          have hk_bd' : (k : ℝ) ≤ 6 * β * (L / x) := hk_bd
          have h4k_bd : ((4 * k : ℕ) : ℝ) ≤ 24 * β * (L / x) := by push_cast; linarith only [hk_bd']
          have htomo_q : ((4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤
              23887872 * ptomo.constC * β ^ 5 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by
            change ((4 * (2 * rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ _
            rw [hr_eq, Nat.cast_mul]
            have h1 := mul_le_mul h4k_bd hNt' (Nat.cast_nonneg _) (by positivity)
            have hsimp : 24 * β * (L / x) * (ptomo.constC * (24 * β * x) ^ 4 *
                  paperLog (2 + (d₀ : ℝ)) * (3 * paperLog ((M : ℝ) / δ))) =
                23887872 * ptomo.constC * β ^ 5 * L * x ^ 3 *
                  paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by
              have hx0 : x ≠ 0 := (by linarith only [hx_ge1]); field_simp [hx0]; ring
            linarith only [h1, hsimp]
          change ((P_prot.calQueries + 4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ QBound
          rw [Nat.cast_add]
          have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
          have hcore : 0 ≤ β ^ 5 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by positivity
          dsimp only [QBound]
          have hres := add_le_one_add_bound hC0 hcore
            (by simpa [mul_assoc] using hcal_dom) (by simpa [mul_assoc] using htomo_q)
            (K := 25500000) (by norm_num) (by norm_num)
          simpa [mul_assoc] using hres
        let ρ_tomo := ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf r ψ
        have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
            (lamH * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
              (negYFlagOp D) = gradDir H (MState.pure ψ) D := by
          intro D
          rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
          have hsin_t : Real.sin (Real.pi * t) = Δ / lamH := hAA.2.1.2.2.2.2.2
          have hsin_kt' : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) := hsin_kt
          have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt']
          unfold calibRatio; rw [hsin_t]
          change lamH * (Δ / lamH / Real.sin (Real.pi * (k : ℝ) * t)) *
            (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
          field_simp [hlam.ne', hΔ_pos.ne', hsin_k_ne]
        have hcommon := grad_common_suffix_identity H (MState.pure ψ)
          (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
          (lamH * calibRatio k t) T hSigma p_suf V_suf hV_suf
        have hmean : ∀ j : Fin M,
            T * probExpect p_suf (fun s =>
              gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (pauliHerm (P j)))) =
            T * (lamH * calibRatio k t) * (-(ρ_tomo.exp_val (pauliHerm (liftedP j)))) := by
          intro j
          rw [hcommon (pauliHerm (P j))]
          rw [← liftFlagState_exp_val _ (negYFlagOp (pauliHerm (P j))), liftFlagHerm_negY_pauli (P j)]
          change T * (lamH * calibRatio k t) * ρ_tomo.exp_val (-(pauliHerm (liftedP j))) = _
          rw [MState.exp_val, MState.exp_val, inner_neg_right]
        have hsucc : 1 - δ / 4 ≤ probEvent ((P_prot.protOf runs).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
            (fun tr => ¬ Bad ⟨runs, tr⟩) := by
          have hstate : ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ = ρ_tomo := by
            dsimp only [P_prot, ρ_tomo]; rw [hr_eq]
          rw [hstate]
          let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
          have hacc' : 1 - δ / 4 ≤ protocolEventProb (P_prot.protOf runs) ρ_tomo E_est := by
            refine hacc_r ρ_tomo E_est fun raw hraw b => ?_
            have htarg_eq : target b =
                ∑ j : Fin M, β_mat b j * (T * (lamH * calibRatio k t) * (-(ρ_tomo.exp_val (pauliHerm (liftedP j))))) := by
              dsimp only [target]; simp_rw [hmean]
            rw [htarg_eq]
            have hft_η : f_tilde * η ≤ τ_thr / 4 := by
              dsimp only [η]
              have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              have hft_le_yt : f_tilde ≤ (y : ℝ) * τ_thr := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
              linarith only [hft_le_yt]
            exact stage2_tied_clip_err_le hT hε hβ rfl (hβ_row b)
              (le_trans (by positivity) hprops.1.2.2.1.1) hft_η hft_err
              (fun j => by
                rw [abs_neg]
                exact (exp_val_abs_le_opNorm ρ_tomo (pauliHerm (liftedP j))).trans (by
                  rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary (liftedP j))))
              (fun j => by
                have h1 : -(raw j) - -(ρ_tomo.exp_val (pauliHerm (liftedP j))) =
                    -(raw j - ρ_tomo.exp_val (pauliHerm (liftedP j))) := by ring
                rw [h1, abs_neg]; exact hraw j)
          exact hacc'.trans (probEvent_mono _ fun tr htr => by
            rw [not_not]; exact ⟨hQ_all tr, htr⟩)
        have hcompl := probEvent_compl ((P_prot.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
          (fun tr => Bad ⟨runs, tr⟩)
        linarith only [hsucc, hcompl]
      · push Not at hbig
        rcases hsmall_of runs hbig with ⟨_, hcp0, hout0⟩
        have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith only [hτ]) hA_le hΔ0 hΔ_le hgood).1 hbig
        have hΔ_lt_τ : Δ < τ_thr := lt_of_le_of_lt hcal.1 hcal.2
        have hQ_all : ∀ tr : (P_prot.protOf runs).Transcript, (P_prot.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
          intro tr
          have hzero_tr : P_prot.totalQueries ⟨runs, tr⟩ = P_prot.calQueries := by
            dsimp only [TwoStageGradProtocol.totalQueries]; rw [hcp0 tr]; simp
          rw [hzero_tr]
          have hC0 := ptomo.constC_pos.le
          have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
          have hlogd0 : 0 ≤ paperLog (2 + (d₀ : ℝ)) := (paperLog_pos _).le
          have hx_ge1 : 1 ≤ x := le_max_left _ _
          have hcore : 0 ≤ β ^ 5 * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by positivity
          dsimp only [QBound]
          have hres := le_one_add_bound hC0 hcore (by simpa [mul_assoc] using hcal_dom)
            (K := 25500000) (by norm_num) (by norm_num)
          simpa [mul_assoc] using hres
        have hsucc : 1 ≤ probEvent ((P_prot.protOf runs).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
            (fun tr => ¬ Bad ⟨runs, tr⟩) := by
          let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
          have h0_ok : E_est (fun _ => 0) := fun b => by
            dsimp only [E_est]
            rw [zero_sub, abs_neg]
            calc |target b|
                ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ (fun j => pauliHerm (P j)) hP_norm
                  p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
              _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_lt_τ.le (by positivity)
              _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hT.ne', hβ0]
          have h1 : protocolEventProb (P_prot.protOf runs)
              (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ) E_est = 1 :=
            hout0 _ E_est h0_ok
          calc (1 : ℝ)
              = protocolEventProb (P_prot.protOf runs)
                  (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ) E_est := h1.symm
            _ ≤ probEvent ((P_prot.protOf runs).transcriptLaw
                  (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
                  (fun tr => ¬ Bad ⟨runs, tr⟩) := probEvent_mono _ fun tr htr => by
                    rw [not_not]; exact ⟨hQ_all tr, htr⟩
        have hcompl := probEvent_compl ((P_prot.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
          (fun tr => Bad ⟨runs, tr⟩)
        linarith only [hsucc, hcompl, hδ0]
    have hbad_le : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad ≤ δ / 4 + δ / 4 :=
      probEvent_bindSigma_le _ _ Good Bad (by positivity) hcal_fail hcond_fail
    have hcompl := probEvent_compl (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad
    have hnn : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ => ¬ Bad τ) =
        probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv := by
      unfold probEvent; refine Finset.sum_congr ?_ fun _ _ => rfl; ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, not_not]
    have hideal : 1 - δ / 2 ≤ probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv := by
      rw [← hnn, hcompl]; linarith only [hbad_le]
    have hdiff := abs_event_diff_le_tvDist compDist (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv
    have hlo : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv - probEvent compDist GoodEv ≤ δ / 4 :=
      (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hdiff.trans htv))
    linarith only [hideal, hlo, hδ0]

/-- Shared `S_base` parameter & gate-count setup for compiled general tomography (fresh & retained). -/
private lemma compiled_general_setup (sk : SolovayKitaevSpec) (gtomo : GeneralTomoCompiledOracle sk)
    {n M a_H S_Q : ℕ} (hM : 2 ≤ M)
    {A β L δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hA_le : 1 < A) (hA_eq : A = 2 * β * L) (hβL : 0 ≤ β * L) :
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (1 + β * L) + paperLog (1 / δ)
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let M_grid := 2 ^ m_bits
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    let p_prec : ℕ := max 1 (m_bits + k_med + n + a_H + 8)
    let gateCost : ℕ := (n + a_H + 1) + sk.gateCount 2 p_prec + sk.bitOps 2 p_prec
    4 ≤ S_base ∧
    paperLog (M : ℝ) ≤ S_base ∧
    paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * S_base ∧
    ((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ) ≤ 1441792 * S_base ^ 2 ∧
    (((2 * k_med + 1) * m_bits ^ 2 : ℕ) : ℝ) ≤ 11264 * S_base ^ 3 ∧
    (gateCost : ℝ) ≤ 2 * (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) *
      (32 : ℝ) ^ (sk.polyDeg + 1) * S_base ^ (sk.polyDeg + 1) ∧
    (∀ {η : ℝ}, 0 < η → η⁻¹ ≤ 16 * S_base →
      (((n + 1 : ℕ) : ℝ) + (M : ℝ) + (S_Q : ℝ) + η⁻¹ + paperLog (1 / (δ / 4))) ^ gtomo.polyDeg ≤
        (32 : ℝ) ^ D_work * S_base ^ D_work) := by
  intro D_work S_base m_bits M_grid k_med p_prec gateCost
  have hstg := compiled_stage1_and_gate_bounds sk (n := n) (a_H := a_H) (S_extra := (S_Q : ℝ))
    hM hδ0 hδ1 hA_le hA_eq hβL (Nat.cast_nonneg S_Q)
  have hS_ge4 : 4 ≤ S_base := hstg.1
  have hlogM_S : paperLog (M : ℝ) ≤ S_base := by
    have h1 : paperLog (M : ℝ) ≤ (M : ℝ) := paperLog_le_self (by exact_mod_cast (show 1 ≤ M by omega))
    dsimp only [S_base]
    have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
    have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
    have hpl : 0 ≤ paperLog (1 / δ) := (paperLog_pos _).le
    linarith
  have hlogMδ_le_S : paperLog ((M : ℝ) / δ) ≤ S_base := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have h1δ : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; linarith
    have hmul : paperLog ((M : ℝ) / δ) ≤ paperLog (M : ℝ) + paperLog (1 / δ) := by
      rw [div_eq_mul_one_div]; exact paperLog_mul_le hM1 h1δ
    have hlogM_le : paperLog (M : ℝ) ≤ (M : ℝ) := paperLog_le_self hM1
    dsimp only [S_base]
    have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
    have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
    linarith
  have hlog4Mδ_S : paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * S_base := by
    have hMδ_ge1 : (1 : ℝ) ≤ (M : ℝ) / δ := by
      rw [one_le_div hδ0]; have hM2 : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); linarith only [hM2, hδ1]
    rw [show (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) by field_simp [hδ0.ne']]
    exact (paperLog_four_mul_le hMδ_ge1).trans (by linarith only [hlogMδ_le_S])
  have hQ_cal_S : ((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ) ≤ 1441792 * S_base ^ 2 := by
    have hQ_cal_bd := compiled_cal_queries_bd hM hδ0 hδ1 hA_le hA_eq
    have hβL_S : β * L ≤ S_base := by
      dsimp only [S_base]
      have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
      have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hpl : 0 ≤ paperLog (1 / δ) := (paperLog_pos _).le
      linarith
    calc ((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ)
        ≤ 1441792 * (β * L) * paperLog ((M : ℝ) / δ) := by simpa only [mul_assoc] using hQ_cal_bd
      _ ≤ 1441792 * S_base * S_base := by
          have h1 := mul_le_mul hβL_S hlogMδ_le_S (paperLog_pos _).le (by linarith)
          linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1441792)]
      _ = 1441792 * S_base ^ 2 := by ring
  refine ⟨hS_ge4, hlogM_S, hlog4Mδ_S, hQ_cal_S, hstg.2.2.2.1, hstg.2.2.2.2, ?_⟩
  intro η hη0 hη_worst
  have hlog4δ : paperLog (1 / (δ / 4)) ≤ 3 * paperLog (1 / δ) := by
    have h1δ : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ0]; linarith
    rw [show 1 / (δ / 4) = 4 * (1 / δ) by field_simp [hδ0.ne']]
    exact paperLog_four_mul_le h1δ
  have hsum : ((n + 1 : ℕ) : ℝ) + (M : ℝ) + (S_Q : ℝ) + η⁻¹ + paperLog (1 / (δ / 4)) ≤ 32 * S_base := by
    push_cast; dsimp only [S_base] at hS_ge4 ⊢
    have haH0 : (0 : ℝ) ≤ (a_H : ℝ) := Nat.cast_nonneg a_H
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn' : (n : ℝ) + (a_H : ℝ) = ((n + a_H : ℕ) : ℝ) := by push_cast; ring
    linarith [hη_worst, hlog4δ, hS_ge4, hn']
  have hpow : (((n + 1 : ℕ) : ℝ) + (M : ℝ) + (S_Q : ℝ) + η⁻¹ + paperLog (1 / (δ / 4))) ^ gtomo.polyDeg ≤
      (32 * S_base) ^ D_work :=
    (pow_le_pow_left₀ (by have := inv_nonneg.mpr hη0.le; have := paperLog_pos (1 / (δ / 4)); positivity)
      hsum _).trans (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
  rwa [mul_pow] at hpow

/-- Stage-2 compiled general fresh-batch tomography family (`1 < A`). -/
private lemma compiled_general_fresh_stage2 (sk : SolovayKitaevSpec) (gtomo : GeneralTomoCompiledOracle sk)
    {n M a_H a_Q S_Q B_tied : ℕ} (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    {lamH T β ε δ : ℝ} (hlam : 0 < lamH) (hT : 0 < T) (hβ : 1 ≤ β)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (β_mat : Fin B_tied → Fin M → ℝ)
    (hA_le : 1 < lamH / (ε / (2 * β * T))) :
    let L := lamH * T / ε
    let τ_thr := ε / (2 * β * T)
    let A := lamH / τ_thr
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 3000001 * (1 + gtomo.constC + gtomo.timeConst) *
      (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (1 + β * L) + paperLog (1 / δ)
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let M_grid := 2 ^ m_bits
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    let CalType := Fin (2 * k_med + 1) → Fin M_grid
    let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
    let liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j => liftFlagHerm (negYFlagOp (Q j))
    let p_prec : ℕ := max 1 (m_bits + k_med + n + a_H + 8)
    let gateCost : ℕ := (n + a_H + 1) + sk.gateCount 2 p_prec + sk.bitOps 2 p_prec
    ∀ runs : CalType,
      ∃ (r_r B_r lq_r wk_r : ℕ) (prot_r : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_r),
        (∀ t : prot_r.Transcript,
          (((4 * ((2 * k_med + 1) * (M_grid - 1)) + 4 * (2 * r_r + 1) * AdaptiveBatchProtocol.transcriptCopies t +
            (2 * k_med + 1) * m_bits ^ 2) * gateCost + wk_r : ℕ) : ℝ) ≤ C_work * S_base ^ D_work) ∧
        (1 / 4 < A * t_hat runs →
          let r := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
          let k := 2 * r + 1
          let f_tilde := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
          let y := Nat.ceil (f_tilde / τ_thr)
          let η := 1 / (4 * (y : ℝ))
          r_r = r ∧
          (∀ t : prot_r.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
              gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / (δ / 4))) ∧
          (B_r : ℝ) ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (lq_r : ℝ) ≤ gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            (∀ raw : Fin M → ℝ,
              (∀ i : Fin M, |raw i - ρ.exp_val (liftedObs i)| ≤ η) →
              E (fun b => ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (raw j))))) →
            1 - δ / 4 ≤ protocolEventProb prot_r ρ E) ∧
        (A * t_hat runs ≤ 1 / 4 →
          r_r = 0 ∧ B_r = 0 ∧ lq_r = n + 1 + a_H ∧
          (∀ t : prot_r.Transcript, AdaptiveBatchProtocol.transcriptCopies t = 0) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            E (fun _ => 0) → protocolEventProb prot_r ρ E = 1) := by
  intro L τ_thr A D_work C_work S_base m_bits M_grid k_med CalType t_hat liftedObs p_prec gateCost runs
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hε.ne', hT.ne', hβ0]
  have hset := compiled_general_setup sk gtomo (n := n) (a_H := a_H) (S_Q := S_Q) hM hδ0 hδ1 hA_le hA_eq (by positivity)
  rcases hset with ⟨hS_ge4, hlogM_S, hlog4Mδ_S, hQ_cal_S, hqft_bd, hgate_bd, harg_le⟩
  have hS1 : 1 ≤ S_base := by linarith only [hS_ge4]
  let liftedBE : Fin M → Matrix (QubitVec a_Q × QubitVec (n + 1)) (QubitVec a_Q × QubitVec (n + 1)) ℂ :=
    fun j => liftFlagBlockEnc (U_Q j)
  have hlifted_norm : ∀ j : Fin M, ‖(liftedObs j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (hQ j)
  have hlifted_BE : ∀ j : Fin M, IsBlockEncoding (liftedBE j) (liftedObs j).mat 1 0 := fun j =>
    liftFlagBlockEnc_isBlockEncoding (Q j) (U_Q j) (hBE_Q j)
  have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
  have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  by_cases hbig : 1 / 4 < A * t_hat runs
  · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
    let k : ℕ := 2 * r + 1
    let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
    let y : ℕ := Nat.ceil (f_tilde / τ_thr)
    let η : ℝ := 1 / (4 * (y : ℝ))
    have hprops0 := (calib_least_odd_props hε hT hβ hlam (le_refl (0 : ℝ)) hlam.le hA_le hth_lo hth_hi hbig).1
    have hk_lt_3A : (k : ℝ) < 3 * A := hprops0.2.1
    have hy_ge1 : 1 ≤ y := hprops0.2.2.2.1
    have hy_worst : (y : ℝ) ≤ 2 * A + 1 := hprops0.2.2.2.2
    have hη0 : 0 < η := by
      dsimp only [η]
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
      positivity
    have hη1 : η < 1 := by
      dsimp only [η]; have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
      rw [div_lt_one (by linarith only [hyR])]; linarith only [hyR]
    rcases gtomo.estimateFreshCompiled (n + 1) M a_Q S_Q hM hSQ liftedObs hlifted_norm liftedBE hlifted_BE
        η (δ / 4) hη0 hη1 (by linarith only [hδ0]) (by linarith only [hδ1]) with
      ⟨B_t, lq_t, wk_t, rawProt, hNt_bd, hBt_bd, hlq_bd, hwk_bd, hacc_t⟩
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (raw j)))
    have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
    have hη_worst : η⁻¹ ≤ 16 * S_base := by
      have h1 : η⁻¹ ≤ 16 * β * L + 4 := by rw [hη_inv]; rw [hA_eq] at hy_worst; linarith only [hy_worst]
      dsimp only [S_base]
      have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
      have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hpl : 0 ≤ paperLog (1 / δ) := (paperLog_pos _).le
      linarith only [h1, hn0, hSQ0, hM0, hpl]
    have h4k_S : ((4 * k : ℕ) : ℝ) ≤ 24 * S_base := by
      push_cast; rw [hA_eq] at hk_lt_3A; dsimp only [S_base]
      have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
      have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hpl : 0 ≤ paperLog (1 / δ) := (paperLog_pos _).le
      linarith only [hk_lt_3A, hn0, hSQ0, hM0, hpl]
    refine ⟨r, B_t, lq_t + a_H, wk_t, extMapProtocolOut postProc rawProt, ?_, ?_,
      fun hle => (not_lt_of_ge hle hbig).elim⟩
    · intro tr
      rcases extMapProtocolOut_copies postProc rawProt tr with ⟨t₀, ht₀⟩
      rw [ht₀]
      have hC0 := gtomo.constC_pos.le
      have hS0 : 0 ≤ S_base := by linarith only [hS1]
      have hNt_S : (AdaptiveBatchProtocol.transcriptCopies t₀ : ℝ) ≤ 768 * gtomo.constC * S_base ^ 8 := by
        have hpow2 : η⁻¹ ^ 2 ≤ (16 * S_base) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_worst 2
        have hpow5 : (paperLog (M : ℝ)) ^ 5 ≤ S_base ^ 5 := pow_le_pow_left₀ (paperLog_pos _).le hlogM_S 5
        have h1 := (hNt_bd t₀).trans (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hC0) hpow5 (pow_nonneg (paperLog_pos _).le 5)
            (mul_nonneg hC0 (sq_nonneg _)))
          hlog4Mδ_S (paperLog_pos _).le (mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) (pow_nonneg hS0 5)))
        have h2 : gtomo.constC * (16 * S_base) ^ 2 * S_base ^ 5 * (3 * S_base) =
            768 * gtomo.constC * S_base ^ 8 := by generalize S_base = S; ring
        exact h1.trans_eq h2
      have h4kN_S : ((4 * (2 * r + 1) * AdaptiveBatchProtocol.transcriptCopies t₀ : ℕ) : ℝ) ≤
          18432 * gtomo.constC * S_base ^ 9 := by
        rw [Nat.cast_mul]
        have h1 := mul_le_mul h4k_S hNt_S (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hS0)
        have h2 : 24 * S_base * (768 * gtomo.constC * S_base ^ 8) = 18432 * gtomo.constC * S_base ^ 9 := by
          generalize S_base = S; ring
        exact h1.trans_eq h2
      have hwkt_le : (wk_t : ℝ) ≤ gtomo.timeConst * (32 : ℝ) ^ D_work * S_base ^ D_work := by
        have hT0 := gtomo.timeConst_pos.le
        calc (wk_t : ℝ) ≤ gtomo.timeConst * _ := hwk_bd
          _ ≤ gtomo.timeConst * ((32 : ℝ) ^ D_work * S_base ^ D_work) :=
              mul_le_mul_of_nonneg_left (harg_le hη0 hη_worst) hT0
          _ = gtomo.timeConst * (32 : ℝ) ^ D_work * S_base ^ D_work := by rw [mul_assoc]
      have hass := compiled_work_assemble (q_exp := 9) (D_work := D_work) (K_q := 1500000) (K_tomo := 18432)
        hS1 hC0 gtomo.timeConst_pos.le sk.constC_pos.le (by omega) (le_max_right _ _)
        (by norm_num) (by norm_num) hQ_cal_S hqft_bd h4kN_S hgate_bd hwkt_le
      simpa only [C_work, show (2 : ℝ) * 1500000 + 1 = 3000001 by norm_num] using hass
    · intro _
      refine ⟨rfl, fun t => ?_, hBt_bd, by rw [Nat.cast_add]; linarith only [hlq_bd], fun ρ E _ hE => ?_⟩
      · rcases extMapProtocolOut_copies postProc rawProt t with ⟨t₀, ht₀⟩; rw [ht₀]; exact hNt_bd t₀
      · rw [extMapProtocolOut_event_prob]
        exact (hacc_t ρ).trans (probEvent_mono _ fun t ht => hE _ ht)
  · push Not at hbig
    refine ⟨0, 0, n + 1 + a_H, 0, .halt (fun _ => 0), ?_,
      fun hgt => (not_lt_of_ge hbig hgt).elim,
      fun _ => ⟨rfl, rfl, rfl, fun t => by cases t; rfl, fun ρ E _ hE => by rw [protocolEventProb_halt]; simp [hE]⟩⟩
    intro tr
    have h0q : ((4 * (2 * 0 + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤
        18432 * gtomo.constC * S_base ^ 9 := by
      cases tr; change ((0 : ℕ) : ℝ) ≤ _; rw [Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) gtomo.constC_pos.le) (pow_nonneg (by linarith only [hS1]) _)
    have hass := compiled_work_assemble (q_exp := 9) (D_work := D_work) (K_q := 1500000) (K_tomo := 18432)
      hS1 gtomo.constC_pos.le gtomo.timeConst_pos.le sk.constC_pos.le (by omega) (le_max_right _ _)
      (by norm_num) (by norm_num) hQ_cal_S hqft_bd h0q hgate_bd
      (by
        rw [Nat.cast_zero]
        exact mul_nonneg (mul_nonneg gtomo.timeConst_pos.le (pow_nonneg (by norm_num) _))
          (pow_nonneg (by linarith only [hS1]) _))
    simpa only [C_work, show (2 : ℝ) * 1500000 + 1 = 3000001 by norm_num] using hass

private lemma cor_adapt_uccsd_compiled_general_fresh_of_tomo (sk : SolovayKitaevSpec)
    (gtomo : GeneralTomoCompiledOracle sk)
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
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 3000001 * (1 + gtomo.constC + gtomo.timeConst) *
      (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (1 + β * L) + paperLog (1 / δ)
    ∃ (P_fresh : TwoStageGradProtocol n (Fin B_tied → ℝ)) (workOps : P_fresh.Transcript → ℕ),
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
          (∀ b : Fin B_tied, |P_fresh.output τ b - target b| ≤ ε / 2)) := by
  intro L D_work C_work S_base
  let τ_thr : ℝ := ε / (2 * β * T)
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  let A : ℝ := lamH / τ_thr
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hε.ne', hT.ne', hβ0]
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hlogM_ge1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
  have hS_ge4 : 4 ≤ S_base := by
    dsimp only [S_base]
    have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
    have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hβL0 : 0 ≤ β * L := by positivity
    have hpl1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    linarith
  have hCw_pos : 0 < C_work := by
    dsimp only [C_work]; have := gtomo.constC_pos; have := gtomo.timeConst_pos; have := sk.constC_pos; positivity
  by_cases hA_le : A ≤ 1
  · let P0 : TwoStageGradProtocol n (Fin B_tied → ℝ) := TwoStageGradProtocol.constZero n 0 (fun _ => 0)
    refine ⟨P0, fun _ => 0, fun _ => by rw [Nat.cast_zero]; positivity, fun ψ compDist _ => ?_⟩
    intro E Δ x target
    have hΔ_le_τ : Δ ≤ τ_thr := (grover_residual_aa_identity H hlam U_H hBE_H ψ).2.1.2.2.1.trans ((div_le_one hτ).mp hA_le)
    let Ev : P0.Transcript → Prop := fun τ =>
      (P0.totalQueries τ : ℝ) ≤
        (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
      (P0.batchSize τ : ℝ) ≤
        (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
      (P0.liveQubits τ : ℝ) ≤
        (576 * (1 + gtomo.constC)) * ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
      ∀ b : Fin B_tied, |P0.output τ b - target b| ≤ ε / 2
    have hok : ∀ τ, Ev τ := by
      intro τ; dsimp only [Ev, P0]
      rw [TwoStageGradProtocol.constZero_totalQueries, TwoStageGradProtocol.constZero_output]
      change ((0 : ℕ) : ℝ) ≤ _ ∧ ((0 : ℕ) : ℝ) ≤ _ ∧ ((0 : ℕ) : ℝ) ≤ _ ∧ _
      have hC := gtomo.constC_pos; have hlogMδ := paperLog_pos ((M : ℝ) / δ); have hx_ge1 : 1 ≤ x := le_max_left _ _
      refine ⟨by rw [Nat.cast_zero]; positivity, by rw [Nat.cast_zero]; positivity,
        by rw [Nat.cast_zero]; positivity, fun b => ?_⟩
      rw [zero_sub, abs_neg]
      calc |target b|
          ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ Q hQ p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
        _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_le_τ (by positivity)
        _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hT.ne', hβ0]
    have h1 : probEvent compDist Ev = 1 := by
      unfold probEvent; rw [Finset.filter_true_of_mem (fun τ _ => hok τ)]; exact compDist.normalized
    change 1 - δ ≤ probEvent compDist Ev
    rw [h1]; linarith
  push Not at hA_le
  let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
  let M_grid := 2 ^ m_bits
  let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
  let CalType := Fin (2 * k_med + 1) → Fin M_grid
  let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
  let liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j => liftFlagHerm (negYFlagOp (Q j))
  have hlifted_norm : ∀ j : Fin M, ‖(liftedObs j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (hQ j)
  let p_prec : ℕ := max 1 (m_bits + k_med + n + a_H + 8)
  let gateCost : ℕ := (n + a_H + 1) + sk.gateCount 2 p_prec + sk.bitOps 2 p_prec
  have hQ_cal_bd : ((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ) ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) :=
    compiled_cal_queries_bd hM hδ0 hδ1 hA_le hA_eq
  choose rOf batchOf lqOf wkOf protOf hwk_of hbig_of hsmall_of using
    compiled_general_fresh_stage2 sk gtomo (a_H := a_H) hM hSQ hlam hT hβ hε hδ0 hδ1 Q hQ U_Q hBE_Q β_mat hA_le
  let P_fresh : TwoStageGradProtocol n (Fin B_tied → ℝ) :=
    { m_bits := m_bits, k_med := k_med, rOf := rOf, batchOf := batchOf,
      liveQubitsOf := lqOf, protOf := protOf }
  let workOps : P_fresh.Transcript → ℕ := fun τ =>
    (P_fresh.totalQueries τ + (2 * k_med + 1) * m_bits ^ 2) * gateCost + wkOf τ.1
  refine ⟨P_fresh, workOps, fun τ => by
    simpa only [workOps, TwoStageGradProtocol.totalQueries, TwoStageGradProtocol.calQueries, P_fresh, M_grid] using
      hwk_of τ.1 τ.2,
    fun ψ compDist htv => ?_⟩
  intro E Δ x target
  have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _; have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
  have ht0 : 0 ≤ Real.arcsin (Δ / lamH) / Real.pi := hAA.2.1.2.2.2.1
  have ht1 : Real.arcsin (Δ / lamH) / Real.pi ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
  have hQPE := grover_qpe_calibration H hlam hA_le hδ0 U_H hBE_H ψ
  let t : ℝ := Real.arcsin (Δ / lamH) / Real.pi
  let QBound : ℝ := (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
    (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)
  let BBound : ℝ := (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2
  let LQBound : ℝ := (576 * (1 + gtomo.constC)) *
    ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2)
  have hx_ge1 : 1 ≤ x := le_max_left _ _
  have hcal_dom : (P_fresh.calQueries : ℝ) ≤ 1441792 * β ^ 3 * L * x *
      (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by
    have hmul1 : 1 ≤ β ^ 2 * x * (paperLog (M : ℝ)) ^ 5 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) hx_ge1) (one_le_pow₀ hlogM_ge1)
    have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
    have hbase : 0 ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by positivity
    calc (P_fresh.calQueries : ℝ)
        ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := hQ_cal_bd
      _ = (1441792 * β * L * paperLog ((M : ℝ) / δ)) * 1 := by ring
      _ ≤ (1441792 * β * L * paperLog ((M : ℝ) / δ)) * (β ^ 2 * x * (paperLog (M : ℝ)) ^ 5) :=
          mul_le_mul_of_nonneg_left hmul1 hbase
      _ = 1441792 * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by ring
  let Good : P_fresh.CalRuns → Prop := fun runs => |t_hat runs - t| ≤ 1 / (1024 * A)
  let GoodEv : P_fresh.Transcript → Prop := fun τ =>
    (P_fresh.totalQueries τ : ℝ) ≤ QBound ∧ (P_fresh.batchSize τ : ℝ) ≤ BBound ∧
    (P_fresh.liveQubits τ : ℝ) ≤ LQBound ∧ ∀ b : Fin B_tied, |P_fresh.output τ b - target b| ≤ ε / 2
  let Bad : P_fresh.Transcript → Prop := fun τ => ¬ GoodEv τ
  have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_fresh.m_bits P_fresh.k_med ψ) (fun runs => ¬ Good runs) ≤ δ / 4 := by
    refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
    have hgt : 1 / (1024 * A) < |t_hat runs - t| := by dsimp only [Good] at hng; linarith
    exact lt_of_lt_of_le hgt (abs_clip0_half_sub_le ht0 ht1)
  have hcond_fail : ∀ runs : P_fresh.CalRuns, Good runs →
      probEvent ((P_fresh.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩) ≤ δ / 4 := by
    intro runs hgood
    have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
    have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    by_cases hbig : 1 / 4 < A * t_hat runs
    · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
      let k : ℕ := 2 * r + 1
      let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
      let y : ℕ := Nat.ceil (f_tilde / τ_thr)
      let η : ℝ := 1 / (4 * (y : ℝ))
      rcases hbig_of runs hbig with ⟨hr_eq, hN_tr, hBt_bd, hlq_bd, hacc_r⟩
      have hprops := calib_least_odd_props hε hT hβ hlam hΔ0 hΔ_le hA_le hth_lo hth_hi hbig
      rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd, hsin_kt, _, ⟨_, hft_err⟩, hy_bd⟩
      have hy_ge1 : 1 ≤ y := hprops.1.2.2.2.1
      have hη0 : 0 < η := by
        dsimp only [η]
        have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
        positivity
      have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
      have hy_bd' : (y : ℝ) ≤ 6 * β * x := hy_bd
      have hη_le : η⁻¹ ≤ 24 * β * x := by rw [hη_inv]; linarith only [hy_bd']
      have hη2_le : η⁻¹ ^ 2 ≤ 576 * β ^ 2 * x ^ 2 := by
        have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_le 2
        linarith only [h1, show (24 * β * x) ^ 2 = 576 * β ^ 2 * x ^ 2 by ring]
      have hlog_4 : paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * paperLog ((M : ℝ) / δ) := by
        have hMδ_ge1 : (1 : ℝ) ≤ (M : ℝ) / δ := by
          rw [one_le_div hδ0]; have hM2 : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); linarith only [hM2, hδ1]
        rw [show (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) by field_simp [hδ0.ne']]
        exact paperLog_four_mul_le hMδ_ge1
      have hC0 := gtomo.constC_pos.le
      have hlogM2 : 0 ≤ (paperLog (M : ℝ)) ^ 2 := pow_nonneg (paperLog_pos _).le 2
      have hlogM5 : 0 ≤ (paperLog (M : ℝ)) ^ 5 := pow_nonneg (paperLog_pos _).le 5
      have hlog4_nn : 0 ≤ paperLog ((M : ℝ) / (δ / 4)) := (paperLog_pos _).le
      have hB_tot : (batchOf runs : ℝ) ≤ BBound := by
        dsimp only [BBound]
        calc (batchOf runs : ℝ) ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := hBt_bd
          _ ≤ gtomo.constC * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hC0) hlogM2
          _ = 576 * gtomo.constC * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by ring
      have hLQ_tot : (lqOf runs : ℝ) ≤ LQBound := by
        dsimp only [LQBound]
        have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
        have haH0 : (0 : ℝ) ≤ (a_H : ℝ) := Nat.cast_nonneg a_H
        have hn10 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hterm : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by positivity
        have hstep1 : gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) ≤
            gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hn10) hlogM2
          have hcm := mul_le_mul_of_nonneg_left (show (S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ≤
            (S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2 by linarith only [hmul]) hC0
          linarith only [hcm]
        have hC_SQ : gtomo.constC * (S_Q : ℝ) ≤ 576 * (1 + gtomo.constC) * (S_Q : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hC0]) hSQ0
        have hC_aH : (a_H : ℝ) ≤ 576 * (1 + gtomo.constC) * (a_H : ℝ) :=
          le_mul_of_one_le_left haH0 (by linarith only [hC0])
        have hC_n : gtomo.constC * (((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) ≤
            576 * (1 + gtomo.constC) * (((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
          rw [show gtomo.constC * (((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) =
              (576 * gtomo.constC) * (((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith only [hC0]) hterm
        have hlq_bd' : (lqOf runs : ℝ) ≤
            gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) := hlq_bd
        have h1_rhs : (576 * (1 + gtomo.constC)) * ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) =
            576 * (1 + gtomo.constC) * (S_Q : ℝ) + 576 * (1 + gtomo.constC) * (a_H : ℝ) +
              576 * (1 + gtomo.constC) * (((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
          push_cast; ring
        have h1_lhs : gtomo.constC * ((S_Q : ℝ) + ((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) + (a_H : ℝ) =
            gtomo.constC * (S_Q : ℝ) + (a_H : ℝ) +
              gtomo.constC * (((n + 1 : ℕ) : ℝ) * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 2) := by ring
        linarith only [hlq_bd', hstep1, hC_SQ, hC_aH, hC_n, h1_lhs, h1_rhs]
      have hQ_all : ∀ tr : (P_fresh.protOf runs).Transcript, (P_fresh.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hNt' := (hN_tr tr).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hC0) hlogM5) hlog_4 hlog4_nn (by positivity))
        have hk_bd' : (k : ℝ) ≤ 6 * β * (L / x) := hk_bd
        have h4k_bd : ((4 * k : ℕ) : ℝ) ≤ 24 * β * (L / x) := by push_cast; linarith only [hk_bd']
        have htomo_q : ((4 * (2 * P_fresh.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤
            41472 * gtomo.constC * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by
          change ((4 * (2 * rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ _
          rw [hr_eq, Nat.cast_mul]
          have h1 := mul_le_mul h4k_bd hNt' (Nat.cast_nonneg _) (by positivity)
          have hx0 : x ≠ 0 := (by linarith only [hx_ge1])
          linarith only [h1, show 24 * β * (L / x) * (gtomo.constC * (576 * β ^ 2 * x ^ 2) *
              (paperLog (M : ℝ)) ^ 5 * (3 * paperLog ((M : ℝ) / δ))) =
            41472 * gtomo.constC * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) by
            field_simp [hx0]; ring]
        change ((P_fresh.calQueries + 4 * (2 * P_fresh.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ QBound
        rw [Nat.cast_add]
        have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
        have hcore : 0 ≤ β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by positivity
        dsimp only [QBound]
        have hres := add_le_one_add_bound hC0 hcore
          (by simpa [mul_assoc] using hcal_dom) (by simpa [mul_assoc] using htomo_q)
          (K := 1500000) (by norm_num) (by norm_num)
        simpa [mul_assoc] using hres
      let ρ_tomo := ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf r ψ
      have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
          (lamH * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
            (negYFlagOp D) = gradDir H (MState.pure ψ) D := by
        intro D
        rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
        have hsin_t : Real.sin (Real.pi * t) = Δ / lamH := hAA.2.1.2.2.2.2.2
        have hsin_kt' : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) := hsin_kt
        have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt']
        unfold calibRatio; rw [hsin_t]
        change lamH * (Δ / lamH / Real.sin (Real.pi * (k : ℝ) * t)) *
          (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
        field_simp [hlam.ne', hΔ_pos.ne', hsin_k_ne]
      have hcommon := grad_common_suffix_identity H (MState.pure ψ)
        (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
        (lamH * calibRatio k t) T hSigma p_suf V_suf hV_suf
      have hmean : ∀ j : Fin M,
          T * probExpect p_suf (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))) =
          T * (lamH * calibRatio k t) * ρ_tomo.exp_val (liftedObs j) := fun j => by
        rw [hcommon (Q j)]; dsimp only [liftedObs, ρ_tomo, ampSuffixState]; rw [liftFlagState_exp_val]
      have hsucc : 1 - δ / 4 ≤ probEvent ((P_fresh.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
          (fun tr => ¬ Bad ⟨runs, tr⟩) := by
        have hstate : ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ = ρ_tomo := by
          dsimp only [P_fresh, ρ_tomo]; rw [hr_eq]
        rw [hstate]
        let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
        have hacc' : 1 - δ / 4 ≤ protocolEventProb (P_fresh.protOf runs) ρ_tomo E_est := by
          refine hacc_r ρ_tomo E_est fun raw hraw b => ?_
          rw [show target b = ∑ j : Fin M, β_mat b j * (T * (lamH * calibRatio k t) * ρ_tomo.exp_val (liftedObs j)) by
            dsimp only [target]; simp_rw [hmean]]
          have hft_η : f_tilde * η ≤ τ_thr / 4 := by
            dsimp only [η]
            have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hft_le_yt : f_tilde ≤ (y : ℝ) * τ_thr := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
            linarith only [hft_le_yt]
          exact stage2_tied_clip_err_le hT hε hβ rfl (hβ_row b)
            (le_trans (by positivity) hprops.1.2.2.1.1) hft_η hft_err
            (fun j => (exp_val_abs_le_opNorm ρ_tomo (liftedObs j)).trans (hlifted_norm j))
            (fun j => hraw j)
        exact hacc'.trans (probEvent_mono _ fun tr htr => by
          rw [not_not]; exact ⟨hQ_all tr, hB_tot, hLQ_tot, htr⟩)
      have hcompl := probEvent_compl ((P_fresh.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl]
    · push Not at hbig
      rcases hsmall_of runs hbig with ⟨_, hB0, hLQ0, hcp0, hout0⟩
      have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith only [hτ]) hA_le hΔ0 hΔ_le hgood).1 hbig
      have hΔ_lt_τ : Δ < τ_thr := lt_of_le_of_lt hcal.1 hcal.2
      have hC0 := gtomo.constC_pos.le
      have hQ_all : ∀ tr : (P_fresh.protOf runs).Transcript, (P_fresh.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hzero_tr : P_fresh.totalQueries ⟨runs, tr⟩ = P_fresh.calQueries := by
          dsimp only [TwoStageGradProtocol.totalQueries]; rw [hcp0 tr]; simp
        rw [hzero_tr]
        have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
        have hcore : 0 ≤ β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by positivity
        dsimp only [QBound]
        have hres := le_one_add_bound hC0 hcore (by simpa [mul_assoc] using hcal_dom)
          (K := 1500000) (by norm_num) (by norm_num)
        simpa [mul_assoc] using hres
      have hB_tot : (batchOf runs : ℝ) ≤ BBound := by rw [hB0, Nat.cast_zero]; dsimp only [BBound]; positivity
      have hLQ_tot : (lqOf runs : ℝ) ≤ LQBound := by
        rw [hLQ0]; dsimp only [LQBound]
        have h1 : (1 : ℝ) ≤ β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) (one_le_pow₀ hx_ge1))
            (one_le_pow₀ hlogM_ge1)
        have h2' : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
          simpa only [mul_assoc] using le_mul_of_one_le_right (Nat.cast_nonneg _) h1
        have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
        have haH0 : (0 : ℝ) ≤ (a_H : ℝ) := Nat.cast_nonneg a_H
        have hn10 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hsum1 : ((n + 1 : ℕ) : ℝ) + (a_H : ℝ) ≤
            (S_Q : ℝ) + (a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
          linarith only [h2', hSQ0]
        rw [Nat.cast_add]
        exact hsum1.trans (le_mul_of_one_le_left (by linarith only [hsum1, hn10, haH0]) (by linarith only [hC0]))
      have hsucc : 1 ≤ probEvent ((P_fresh.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
          (fun tr => ¬ Bad ⟨runs, tr⟩) := by
        let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
        have h0_ok : E_est (fun _ => 0) := fun b => by
          dsimp only [E_est]; rw [zero_sub, abs_neg]
          calc |target b|
              ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ Q hQ p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
            _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_lt_τ.le (by positivity)
            _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hT.ne', hβ0]
        have h1 : protocolEventProb (P_fresh.protOf runs)
            (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ) E_est = 1 :=
          hout0 _ E_est h0_ok
        calc (1 : ℝ)
            = protocolEventProb (P_fresh.protOf runs)
                (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ) E_est := h1.symm
          _ ≤ probEvent ((P_fresh.protOf runs).transcriptLaw
                (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
                (fun tr => ¬ Bad ⟨runs, tr⟩) := probEvent_mono _ fun tr htr => by
                  rw [not_not]; exact ⟨hQ_all tr, hB_tot, hLQ_tot, htr⟩
      have hcompl := probEvent_compl ((P_fresh.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_fresh.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl, hδ0]
  have hbad_le : probEvent (P_fresh.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad ≤ δ / 4 + δ / 4 :=
    probEvent_bindSigma_le _ _ Good Bad (by positivity) hcal_fail hcond_fail
  have hcompl := probEvent_compl (P_fresh.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad
  have hnn : probEvent (P_fresh.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ => ¬ Bad τ) =
      probEvent (P_fresh.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv := by
    unfold probEvent; refine Finset.sum_congr ?_ fun _ _ => rfl; ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, not_not]
  have hideal : 1 - δ / 2 ≤ probEvent (P_fresh.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv := by
    rw [← hnn, hcompl]; linarith only [hbad_le]
  have hdiff := abs_event_diff_le_tvDist compDist (P_fresh.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv
  have hlo : probEvent (P_fresh.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv - probEvent compDist GoodEv ≤ δ / 4 :=
    (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hdiff.trans htv))
  linarith only [hideal, hlo, hδ0]

/-- Stage-2 compiled general retained-batch tomography family (`1 < A`). -/
private lemma compiled_general_retained_stage2 (sk : SolovayKitaevSpec) (gtomo : GeneralTomoCompiledOracle sk)
    {n M a_H a_Q S_Q B_tied : ℕ} (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    {lamH T β ε δ : ℝ} (hlam : 0 < lamH) (hT : 0 < T) (hβ : 1 ≤ β)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (β_mat : Fin B_tied → Fin M → ℝ)
    (hA_le : 1 < lamH / (ε / (2 * β * T))) :
    let L := lamH * T / ε
    let τ_thr := ε / (2 * β * T)
    let A := lamH / τ_thr
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 3000001 * (1 + gtomo.constC + gtomo.timeConst) *
      (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (1 + β * L) + paperLog (1 / δ)
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let M_grid := 2 ^ m_bits
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    let CalType := Fin (2 * k_med + 1) → Fin M_grid
    let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
    let liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j => liftFlagHerm (negYFlagOp (Q j))
    let p_prec : ℕ := max 1 (m_bits + k_med + n + a_H + 8)
    let gateCost : ℕ := (n + a_H + 1) + sk.gateCount 2 p_prec + sk.bitOps 2 p_prec
    ∀ runs : CalType,
      ∃ (r_r B_r wk_r : ℕ) (prot_r : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_r),
        (∀ t : prot_r.Transcript,
          (((4 * ((2 * k_med + 1) * (M_grid - 1)) + 4 * (2 * r_r + 1) * AdaptiveBatchProtocol.transcriptCopies t +
            (2 * k_med + 1) * m_bits ^ 2) * gateCost + wk_r : ℕ) : ℝ) ≤ C_work * S_base ^ D_work) ∧
        (1 / 4 < A * t_hat runs →
          let r := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
          let k := 2 * r + 1
          let f_tilde := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
          let y := Nat.ceil (f_tilde / τ_thr)
          let η := 1 / (4 * (y : ℝ))
          r_r = r ∧
          (∀ t : prot_r.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤
              gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 4))) ∧
          (B_r : ℝ) ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            (∀ raw : Fin M → ℝ,
              (∀ i : Fin M, |raw i - ρ.exp_val (liftedObs i)| ≤ η) →
              E (fun b => ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (raw j))))) →
            1 - δ / 4 ≤ protocolEventProb prot_r ρ E) ∧
        (A * t_hat runs ≤ 1 / 4 →
          r_r = 0 ∧ B_r = 0 ∧
          (∀ t : prot_r.Transcript, AdaptiveBatchProtocol.transcriptCopies t = 0) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            E (fun _ => 0) → protocolEventProb prot_r ρ E = 1) := by
  intro L τ_thr A D_work C_work S_base m_bits M_grid k_med CalType t_hat liftedObs p_prec gateCost runs
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hε.ne', hT.ne', hβ0]
  have hset := compiled_general_setup sk gtomo (n := n) (a_H := a_H) (S_Q := S_Q) hM hδ0 hδ1 hA_le hA_eq (by positivity)
  rcases hset with ⟨hS_ge4, hlogM_S, hlog4Mδ_S, hQ_cal_S, hqft_bd, hgate_bd, harg_le⟩
  have hS1 : 1 ≤ S_base := by linarith only [hS_ge4]
  let liftedBE : Fin M → Matrix (QubitVec a_Q × QubitVec (n + 1)) (QubitVec a_Q × QubitVec (n + 1)) ℂ :=
    fun j => liftFlagBlockEnc (U_Q j)
  have hlifted_norm : ∀ j : Fin M, ‖(liftedObs j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (hQ j)
  have hlifted_BE : ∀ j : Fin M, IsBlockEncoding (liftedBE j) (liftedObs j).mat 1 0 := fun j =>
    liftFlagBlockEnc_isBlockEncoding (Q j) (U_Q j) (hBE_Q j)
  have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
  have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  by_cases hbig : 1 / 4 < A * t_hat runs
  · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
    let k : ℕ := 2 * r + 1
    let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
    let y : ℕ := Nat.ceil (f_tilde / τ_thr)
    let η : ℝ := 1 / (4 * (y : ℝ))
    have hprops0 := (calib_least_odd_props hε hT hβ hlam (le_refl (0 : ℝ)) hlam.le hA_le hth_lo hth_hi hbig).1
    have hk_lt_3A : (k : ℝ) < 3 * A := hprops0.2.1
    have hy_ge1 : 1 ≤ y := hprops0.2.2.2.1
    have hy_worst : (y : ℝ) ≤ 2 * A + 1 := hprops0.2.2.2.2
    have hη0 : 0 < η := by
      dsimp only [η]
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
      positivity
    have hη1 : η < 1 := by
      dsimp only [η]; have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
      rw [div_lt_one (by linarith only [hyR])]; linarith only [hyR]
    rcases gtomo.estimateRetainedCompiled (n + 1) M a_Q S_Q hM hSQ liftedObs hlifted_norm liftedBE hlifted_BE
        η (δ / 4) hη0 hη1 (by linarith only [hδ0]) (by linarith only [hδ1]) with
      ⟨B_t, wk_t, rawProt, hNt_bd, hBt_bd, hwk_bd, hacc_t⟩
    let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
      ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (raw j)))
    have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
    have hη_worst : η⁻¹ ≤ 16 * S_base := by
      have h1 : η⁻¹ ≤ 16 * β * L + 4 := by rw [hη_inv]; rw [hA_eq] at hy_worst; linarith only [hy_worst]
      dsimp only [S_base]
      have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
      have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hpl : 0 ≤ paperLog (1 / δ) := (paperLog_pos _).le
      linarith only [h1, hn0, hSQ0, hM0, hpl]
    have h4k_S : ((4 * k : ℕ) : ℝ) ≤ 24 * S_base := by
      push_cast; rw [hA_eq] at hk_lt_3A; dsimp only [S_base]
      have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
      have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hpl : 0 ≤ paperLog (1 / δ) := (paperLog_pos _).le
      linarith only [hk_lt_3A, hn0, hSQ0, hM0, hpl]
    refine ⟨r, B_t, wk_t, extMapProtocolOut postProc rawProt, ?_, ?_, fun hle => (not_lt_of_ge hle hbig).elim⟩
    · intro tr
      rcases extMapProtocolOut_copies postProc rawProt tr with ⟨t₀, ht₀⟩
      rw [ht₀]
      have hC0 := gtomo.constC_pos.le
      have hS0 : 0 ≤ S_base := by linarith only [hS1]
      have hNt_S : (AdaptiveBatchProtocol.transcriptCopies t₀ : ℝ) ≤ 768 * gtomo.constC * S_base ^ 8 := by
        have hpow2 : η⁻¹ ^ 2 ≤ (16 * S_base) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_worst 2
        have hpow4 : (paperLog (M : ℝ)) ^ 4 ≤ S_base ^ 5 :=
          (pow_le_pow_left₀ (paperLog_pos _).le hlogM_S 4).trans (pow_le_pow_right₀ hS1 (by omega))
        have h1 := (hNt_bd t₀).trans (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hC0) hpow4 (pow_nonneg (paperLog_pos _).le 4)
            (mul_nonneg hC0 (sq_nonneg _)))
          hlog4Mδ_S (paperLog_pos _).le (mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) (pow_nonneg hS0 5)))
        have h2 : gtomo.constC * (16 * S_base) ^ 2 * S_base ^ 5 * (3 * S_base) =
            768 * gtomo.constC * S_base ^ 8 := by generalize S_base = S; ring
        exact h1.trans_eq h2
      have h4kN_S : ((4 * (2 * r + 1) * AdaptiveBatchProtocol.transcriptCopies t₀ : ℕ) : ℝ) ≤
          18432 * gtomo.constC * S_base ^ 9 := by
        rw [Nat.cast_mul]
        have h1 := mul_le_mul h4k_S hNt_S (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hS0)
        have h2 : 24 * S_base * (768 * gtomo.constC * S_base ^ 8) = 18432 * gtomo.constC * S_base ^ 9 := by
          generalize S_base = S; ring
        exact h1.trans_eq h2
      have hwkt_le : (wk_t : ℝ) ≤ gtomo.timeConst * (32 : ℝ) ^ D_work * S_base ^ D_work := by
        have hT0 := gtomo.timeConst_pos.le
        calc (wk_t : ℝ) ≤ gtomo.timeConst * _ := hwk_bd
          _ ≤ gtomo.timeConst * ((32 : ℝ) ^ D_work * S_base ^ D_work) :=
              mul_le_mul_of_nonneg_left (harg_le hη0 hη_worst) hT0
          _ = gtomo.timeConst * (32 : ℝ) ^ D_work * S_base ^ D_work := by rw [mul_assoc]
      have hass := compiled_work_assemble (q_exp := 9) (D_work := D_work) (K_q := 1500000) (K_tomo := 18432)
        hS1 hC0 gtomo.timeConst_pos.le sk.constC_pos.le (by omega) (le_max_right _ _)
        (by norm_num) (by norm_num) hQ_cal_S hqft_bd h4kN_S hgate_bd hwkt_le
      simpa only [C_work, show (2 : ℝ) * 1500000 + 1 = 3000001 by norm_num] using hass
    · intro _
      refine ⟨rfl, fun t => ?_, hBt_bd, fun ρ E _ hE => ?_⟩
      · rcases extMapProtocolOut_copies postProc rawProt t with ⟨t₀, ht₀⟩; rw [ht₀]; exact hNt_bd t₀
      · rw [extMapProtocolOut_event_prob]
        exact (hacc_t ρ).trans (probEvent_mono _ fun t ht => hE _ ht)
  · push Not at hbig
    refine ⟨0, 0, 0, .halt (fun _ => 0), ?_,
      fun hgt => (not_lt_of_ge hbig hgt).elim,
      fun _ => ⟨rfl, rfl, fun t => by cases t; rfl, fun ρ E _ hE => by rw [protocolEventProb_halt]; simp [hE]⟩⟩
    intro tr
    have h0q : ((4 * (2 * 0 + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤
        18432 * gtomo.constC * S_base ^ 9 := by
      cases tr; change ((0 : ℕ) : ℝ) ≤ _; rw [Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) gtomo.constC_pos.le) (pow_nonneg (by linarith only [hS1]) _)
    have hass := compiled_work_assemble (q_exp := 9) (D_work := D_work) (K_q := 1500000) (K_tomo := 18432)
      hS1 gtomo.constC_pos.le gtomo.timeConst_pos.le sk.constC_pos.le (by omega) (le_max_right _ _)
      (by norm_num) (by norm_num) hQ_cal_S hqft_bd h0q hgate_bd
      (by
        rw [Nat.cast_zero]
        exact mul_nonneg (mul_nonneg gtomo.timeConst_pos.le (pow_nonneg (by norm_num) _))
          (pow_nonneg (by linarith only [hS1]) _))
    simpa only [C_work, show (2 : ℝ) * 1500000 + 1 = 3000001 by norm_num] using hass

private lemma cor_adapt_uccsd_compiled_general_retained_of_tomo (sk : SolovayKitaevSpec)
    (gtomo : GeneralTomoCompiledOracle sk)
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
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 3000001 * (1 + gtomo.constC + gtomo.timeConst) *
      (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (1 + β * L) + paperLog (1 / δ)
    ∃ (P_ret : TwoStageGradProtocol n (Fin B_tied → ℝ)) (workOps : P_ret.Transcript → ℕ),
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
          (∀ b : Fin B_tied, |P_ret.output τ b - target b| ≤ ε / 2)) := by
  intro L D_work C_work S_base
  let τ_thr : ℝ := ε / (2 * β * T)
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  let A : ℝ := lamH / τ_thr
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hε.ne', hT.ne', hβ0]
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hlogM_ge1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
  have hS_ge4 : 4 ≤ S_base := by
    dsimp only [S_base]
    have hn0 : (0 : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := Nat.cast_nonneg _
    have hSQ0 : (0 : ℝ) ≤ (S_Q : ℝ) := Nat.cast_nonneg S_Q
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hβL0 : 0 ≤ β * L := by positivity
    have hpl1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    linarith
  have hCw_pos : 0 < C_work := by
    dsimp only [C_work]; have := gtomo.constC_pos; have := gtomo.timeConst_pos; have := sk.constC_pos; positivity
  by_cases hA_le : A ≤ 1
  · let P0 : TwoStageGradProtocol n (Fin B_tied → ℝ) := TwoStageGradProtocol.constZero n 0 (fun _ => 0)
    refine ⟨P0, fun _ => 0, fun _ => by rw [Nat.cast_zero]; positivity, fun ψ compDist _ => ?_⟩
    intro E Δ x target
    have hΔ_le_τ : Δ ≤ τ_thr := (grover_residual_aa_identity H hlam U_H hBE_H ψ).2.1.2.2.1.trans ((div_le_one hτ).mp hA_le)
    let Ev : P0.Transcript → Prop := fun τ =>
      (P0.totalQueries τ : ℝ) ≤
        (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
      (P0.batchSize τ : ℝ) ≤
        (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
      ∀ b : Fin B_tied, |P0.output τ b - target b| ≤ ε / 2
    have hok : ∀ τ, Ev τ := by
      intro τ; dsimp only [Ev, P0]
      rw [TwoStageGradProtocol.constZero_totalQueries, TwoStageGradProtocol.constZero_output]
      change ((0 : ℕ) : ℝ) ≤ _ ∧ ((0 : ℕ) : ℝ) ≤ _ ∧ _
      have hC := gtomo.constC_pos; have hlogMδ := paperLog_pos ((M : ℝ) / δ); have hx_ge1 : 1 ≤ x := le_max_left _ _
      refine ⟨by rw [Nat.cast_zero]; positivity, by rw [Nat.cast_zero]; positivity, fun b => ?_⟩
      rw [zero_sub, abs_neg]
      calc |target b|
          ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ Q hQ p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
        _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_le_τ (by positivity)
        _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith); field_simp [hT.ne', hβ0]
    have h1 : probEvent compDist Ev = 1 := by
      unfold probEvent; rw [Finset.filter_true_of_mem (fun τ _ => hok τ)]; exact compDist.normalized
    change 1 - δ ≤ probEvent compDist Ev
    rw [h1]; linarith
  push Not at hA_le
  let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
  let M_grid := 2 ^ m_bits
  let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
  let CalType := Fin (2 * k_med + 1) → Fin M_grid
  let t_hat : CalType → ℝ := fun runs => max 0 (min (1 / 2) (realMedian (fun i => circTurnDist (runs i))))
  let liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ := fun j => liftFlagHerm (negYFlagOp (Q j))
  have hlifted_norm : ∀ j : Fin M, ‖(liftedObs j).mat‖ ≤ 1 := fun j =>
    ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (hQ j)
  let p_prec : ℕ := max 1 (m_bits + k_med + n + a_H + 8)
  let gateCost : ℕ := (n + a_H + 1) + sk.gateCount 2 p_prec + sk.bitOps 2 p_prec
  have hQ_cal_bd : ((4 * ((2 * k_med + 1) * (M_grid - 1)) : ℕ) : ℝ) ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) :=
    compiled_cal_queries_bd hM hδ0 hδ1 hA_le hA_eq
  choose rOf batchOf wkOf protOf hwk_of hbig_of hsmall_of using
    compiled_general_retained_stage2 sk gtomo (a_H := a_H) hM hSQ hlam hT hβ hε hδ0 hδ1 Q hQ U_Q hBE_Q β_mat hA_le
  let P_ret : TwoStageGradProtocol n (Fin B_tied → ℝ) :=
    { m_bits := m_bits, k_med := k_med, rOf := rOf, batchOf := batchOf,
      liveQubitsOf := fun _ => 0, protOf := protOf }
  let workOps : P_ret.Transcript → ℕ := fun τ =>
    (P_ret.totalQueries τ + (2 * k_med + 1) * m_bits ^ 2) * gateCost + wkOf τ.1
  refine ⟨P_ret, workOps, fun τ => by
    simpa only [workOps, TwoStageGradProtocol.totalQueries, TwoStageGradProtocol.calQueries, P_ret, M_grid] using
      hwk_of τ.1 τ.2,
    fun ψ compDist htv => ?_⟩
  intro E Δ x target
  have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _; have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
  have ht0 : 0 ≤ Real.arcsin (Δ / lamH) / Real.pi := hAA.2.1.2.2.2.1
  have ht1 : Real.arcsin (Δ / lamH) / Real.pi ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
  have hQPE := grover_qpe_calibration H hlam hA_le hδ0 U_H hBE_H ψ
  let t : ℝ := Real.arcsin (Δ / lamH) / Real.pi
  let QBound : ℝ := (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
    (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)
  let BBound : ℝ := (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4
  have hx_ge1 : 1 ≤ x := le_max_left _ _
  have hcal_dom : (P_ret.calQueries : ℝ) ≤ 1441792 * β ^ 3 * L * x *
      (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by
    have hmul1 : 1 ≤ β ^ 2 * x * (paperLog (M : ℝ)) ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) hx_ge1) (one_le_pow₀ hlogM_ge1)
    have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
    have hbase : 0 ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by positivity
    calc (P_ret.calQueries : ℝ)
        ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := hQ_cal_bd
      _ = (1441792 * β * L * paperLog ((M : ℝ) / δ)) * 1 := by ring
      _ ≤ (1441792 * β * L * paperLog ((M : ℝ) / δ)) * (β ^ 2 * x * (paperLog (M : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hmul1 hbase
      _ = 1441792 * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by ring
  let Good : P_ret.CalRuns → Prop := fun runs => |t_hat runs - t| ≤ 1 / (1024 * A)
  let GoodEv : P_ret.Transcript → Prop := fun τ =>
    (P_ret.totalQueries τ : ℝ) ≤ QBound ∧ (P_ret.batchSize τ : ℝ) ≤ BBound ∧
    ∀ b : Fin B_tied, |P_ret.output τ b - target b| ≤ ε / 2
  let Bad : P_ret.Transcript → Prop := fun τ => ¬ GoodEv τ
  have hcal_fail : probEvent (qpeCalDist U_H hBE_H.1 P_ret.m_bits P_ret.k_med ψ) (fun runs => ¬ Good runs) ≤ δ / 4 := by
    refine (probEvent_mono _ fun runs hng => ?_).trans hQPE.2.1
    have hgt : 1 / (1024 * A) < |t_hat runs - t| := by dsimp only [Good] at hng; linarith
    exact lt_of_lt_of_le hgt (abs_clip0_half_sub_le ht0 ht1)
  have hcond_fail : ∀ runs : P_ret.CalRuns, Good runs →
      probEvent ((P_ret.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩) ≤ δ / 4 := by
    intro runs hgood
    have hth_lo : 0 ≤ t_hat runs := le_max_left _ _
    have hth_hi : t_hat runs ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    by_cases hbig : 1 / 4 < A * t_hat runs
    · let r : ℕ := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
      let k : ℕ := 2 * r + 1
      let f_tilde : ℝ := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
      let y : ℕ := Nat.ceil (f_tilde / τ_thr)
      let η : ℝ := 1 / (4 * (y : ℝ))
      rcases hbig_of runs hbig with ⟨hr_eq, hN_tr, hBt_bd, hacc_r⟩
      have hprops := calib_least_odd_props hε hT hβ hlam hΔ0 hΔ_le hA_le hth_lo hth_hi hbig
      rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd, hsin_kt, _, ⟨_, hft_err⟩, hy_bd⟩
      have hy_ge1 : 1 ≤ y := hprops.1.2.2.2.1
      have hη0 : 0 < η := by
        dsimp only [η]
        have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
        positivity
      have hη_inv : η⁻¹ = 4 * (y : ℝ) := by dsimp only [η]; simp
      have hy_bd' : (y : ℝ) ≤ 6 * β * x := hy_bd
      have hη_le : η⁻¹ ≤ 24 * β * x := by rw [hη_inv]; linarith only [hy_bd']
      have hη2_le : η⁻¹ ^ 2 ≤ 576 * β ^ 2 * x ^ 2 := by
        have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hη0.le) hη_le 2
        linarith only [h1, show (24 * β * x) ^ 2 = 576 * β ^ 2 * x ^ 2 by ring]
      have hlog_4 : paperLog ((M : ℝ) / (δ / 4)) ≤ 3 * paperLog ((M : ℝ) / δ) := by
        have hMδ_ge1 : (1 : ℝ) ≤ (M : ℝ) / δ := by
          rw [one_le_div hδ0]; have hM2 : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); linarith only [hM2, hδ1]
        rw [show (M : ℝ) / (δ / 4) = 4 * ((M : ℝ) / δ) by field_simp [hδ0.ne']]
        exact paperLog_four_mul_le hMδ_ge1
      have hC0 := gtomo.constC_pos.le
      have hlogM4 : 0 ≤ (paperLog (M : ℝ)) ^ 4 := pow_nonneg (paperLog_pos _).le 4
      have hlog4_nn : 0 ≤ paperLog ((M : ℝ) / (δ / 4)) := (paperLog_pos _).le
      have hB_tot : (batchOf runs : ℝ) ≤ BBound := by
        dsimp only [BBound]
        calc (batchOf runs : ℝ) ≤ gtomo.constC * η⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 := hBt_bd
          _ ≤ gtomo.constC * (576 * β ^ 2 * x ^ 2) * (paperLog (M : ℝ)) ^ 4 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hC0) hlogM4
          _ = 576 * gtomo.constC * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 := by ring
      have hQ_all : ∀ tr : (P_ret.protOf runs).Transcript, (P_ret.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hNt' := (hN_tr tr).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le hC0) hlogM4) hlog_4 hlog4_nn (by positivity))
        have hk_bd' : (k : ℝ) ≤ 6 * β * (L / x) := hk_bd
        have h4k_bd : ((4 * k : ℕ) : ℝ) ≤ 24 * β * (L / x) := by push_cast; linarith only [hk_bd']
        have htomo_q : ((4 * (2 * P_ret.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤
            41472 * gtomo.constC * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by
          change ((4 * (2 * rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ _
          rw [hr_eq, Nat.cast_mul]
          have h1 := mul_le_mul h4k_bd hNt' (Nat.cast_nonneg _) (by positivity)
          have hx0 : x ≠ 0 := (by linarith only [hx_ge1])
          linarith only [h1, show 24 * β * (L / x) * (gtomo.constC * (576 * β ^ 2 * x ^ 2) *
              (paperLog (M : ℝ)) ^ 4 * (3 * paperLog ((M : ℝ) / δ))) =
            41472 * gtomo.constC * β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) by
            field_simp [hx0]; ring]
        change ((P_ret.calQueries + 4 * (2 * P_ret.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ QBound
        rw [Nat.cast_add]
        have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
        have hcore : 0 ≤ β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by positivity
        dsimp only [QBound]
        have hres := add_le_one_add_bound hC0 hcore
          (by simpa [mul_assoc] using hcal_dom) (by simpa [mul_assoc] using htomo_q)
          (K := 1500000) (by norm_num) (by norm_num)
        simpa [mul_assoc] using hres
      let ρ_tomo := ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf r ψ
      have hSigma : ∀ D : HermitianMat (QubitVec n) ℂ,
          (lamH * calibRatio k t) * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r))).exp_val
            (negYFlagOp D) = gradDir H (MState.pure ψ) D := by
        intro D
        rw [partialTraceAncilla_exp_val, (hAA.2.2 r D).2.1 hΔ_pos]
        have hsin_t : Real.sin (Real.pi * t) = Δ / lamH := hAA.2.1.2.2.2.2.2
        have hsin_kt' : 1 / 2 ≤ Real.sin (Real.pi * (k : ℝ) * t) := hsin_kt
        have hsin_k_ne : Real.sin (Real.pi * (k : ℝ) * t) ≠ 0 := by linarith only [hsin_kt']
        unfold calibRatio; rw [hsin_t]
        change lamH * (Δ / lamH / Real.sin (Real.pi * (k : ℝ) * t)) *
          (Real.sin (Real.pi * (k : ℝ) * t) / Δ * gradDir H (MState.pure ψ) D) = _
        field_simp [hlam.ne', hΔ_pos.ne', hsin_k_ne]
      have hcommon := grad_common_suffix_identity H (MState.pure ψ)
        (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ r)))
        (lamH * calibRatio k t) T hSigma p_suf V_suf hV_suf
      have hmean : ∀ j : Fin M,
          T * probExpect p_suf (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))) =
          T * (lamH * calibRatio k t) * ρ_tomo.exp_val (liftedObs j) := fun j => by
        rw [hcommon (Q j)]; dsimp only [liftedObs, ρ_tomo, ampSuffixState]; rw [liftFlagState_exp_val]
      have hsucc : 1 - δ / 4 ≤ probEvent ((P_ret.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
          (fun tr => ¬ Bad ⟨runs, tr⟩) := by
        have hstate : ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ = ρ_tomo := by
          dsimp only [P_ret, ρ_tomo]; rw [hr_eq]
        rw [hstate]
        let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
        have hacc' : 1 - δ / 4 ≤ protocolEventProb (P_ret.protOf runs) ρ_tomo E_est := by
          refine hacc_r ρ_tomo E_est fun raw hraw b => ?_
          rw [show target b = ∑ j : Fin M, β_mat b j * (T * (lamH * calibRatio k t) * ρ_tomo.exp_val (liftedObs j)) by
            dsimp only [target]; simp_rw [hmean]]
          have hft_η : f_tilde * η ≤ τ_thr / 4 := by
            dsimp only [η]
            have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hft_le_yt : f_tilde ≤ (y : ℝ) * τ_thr := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
            linarith only [hft_le_yt]
          exact stage2_tied_clip_err_le hT hε hβ rfl (hβ_row b)
            (le_trans (by positivity) hprops.1.2.2.1.1) hft_η hft_err
            (fun j => (exp_val_abs_le_opNorm ρ_tomo (liftedObs j)).trans (hlifted_norm j))
            (fun j => hraw j)
        exact hacc'.trans (probEvent_mono _ fun tr htr => by
          rw [not_not]; exact ⟨hQ_all tr, hB_tot, htr⟩)
      have hcompl := probEvent_compl ((P_ret.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl]
    · push Not at hbig
      rcases hsmall_of runs hbig with ⟨_, hB0, hcp0, hout0⟩
      have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith only [hτ]) hA_le hΔ0 hΔ_le hgood).1 hbig
      have hΔ_lt_τ : Δ < τ_thr := lt_of_le_of_lt hcal.1 hcal.2
      have hC0 := gtomo.constC_pos.le
      have hQ_all : ∀ tr : (P_ret.protOf runs).Transcript, (P_ret.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hzero_tr : P_ret.totalQueries ⟨runs, tr⟩ = P_ret.calQueries := by
          dsimp only [TwoStageGradProtocol.totalQueries]; rw [hcp0 tr]; simp
        rw [hzero_tr]
        have hlogMδ0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
        have hcore : 0 ≤ β ^ 3 * L * x * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by positivity
        dsimp only [QBound]
        have hres := le_one_add_bound hC0 hcore (by simpa [mul_assoc] using hcal_dom)
          (K := 1500000) (by norm_num) (by norm_num)
        simpa [mul_assoc] using hres
      have hB_tot : (batchOf runs : ℝ) ≤ BBound := by rw [hB0, Nat.cast_zero]; dsimp only [BBound]; positivity
      have hsucc : 1 ≤ probEvent ((P_ret.protOf runs).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
          (fun tr => ¬ Bad ⟨runs, tr⟩) := by
        let E_est : (Fin B_tied → ℝ) → Prop := fun est => ∀ b : Fin B_tied, |est b - target b| ≤ ε / 2
        have h0_ok : E_est (fun _ => 0) := fun b => by
          dsimp only [E_est]; rw [zero_sub, abs_neg]
          calc |target b|
              ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ Q hQ p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
            _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_lt_τ.le (by positivity)
            _ = ε / 2 := by dsimp only [τ_thr]; have hβ0 : β ≠ 0 := (by linarith only [hβ]); field_simp [hT.ne', hβ0]
        have h1 : protocolEventProb (P_ret.protOf runs)
            (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ) E_est = 1 :=
          hout0 _ E_est h0_ok
        calc (1 : ℝ)
            = protocolEventProb (P_ret.protOf runs)
                (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ) E_est := h1.symm
          _ ≤ probEvent ((P_ret.protOf runs).transcriptLaw
                (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
                (fun tr => ¬ Bad ⟨runs, tr⟩) := probEvent_mono _ fun tr htr => by
                  rw [not_not]; exact ⟨hQ_all tr, hB_tot, htr⟩
      have hcompl := probEvent_compl ((P_ret.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_ret.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl, hδ0]
  have hbad_le : probEvent (P_ret.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad ≤ δ / 4 + δ / 4 :=
    probEvent_bindSigma_le _ _ Good Bad (by positivity) hcal_fail hcond_fail
  have hcompl := probEvent_compl (P_ret.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad
  have hnn : probEvent (P_ret.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ => ¬ Bad τ) =
      probEvent (P_ret.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv := by
    unfold probEvent; refine Finset.sum_congr ?_ fun _ _ => rfl; ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, not_not]
  have hideal : 1 - δ / 2 ≤ probEvent (P_ret.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv := by
    rw [← hnn, hcompl]; linarith only [hbad_le]
  have hdiff := abs_event_diff_le_tvDist compDist (P_ret.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv
  have hlo : probEvent (P_ret.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) GoodEv - probEvent compDist GoodEv ≤ δ / 4 :=
    (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hdiff.trans htv))
  linarith only [hideal, hlo, hδ0]

/-- **Compiled Polynomial-Time Corollary L.1 — General Fresh & Retained Branches
    (`cor_adapt_uccsd_compiled_general_of_tomo`, `app_extensions.tex:98–99, 255–260`):**
    Under `SolovayKitaevSpec` and `GeneralTomoCompiledOracle sk`, constructs state-independent
    `TwoStageGradProtocol`s + full worst-case compiled work counts `workOps τ ≤ poly(S_base)`
    (including Stage 1 QPE, Stage 2 worst-case amplification/reflection, Solovay-Kitaev synthesis,
    and compiled general tomography work, even on calibration failure) with TV synthesis robustness
    `≤ δ / 4` for BOTH the fresh-batch and retained-batch branches! -/
theorem cor_adapt_uccsd_compiled_general_of_tomo (sk : SolovayKitaevSpec)
    (gtomo : GeneralTomoCompiledOracle sk)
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
    let D_work : ℕ := max gtomo.polyDeg (sk.polyDeg + 10)
    let C_work : ℝ := 3000001 * (1 + gtomo.constC + gtomo.timeConst) *
      (1 + sk.constC * (4 : ℝ) ^ sk.polyDeg) * (32 : ℝ) ^ D_work
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (1 + β * L) + paperLog (1 / δ)
    -- Compiled fresh-batch branch (`O(β^3 L x log^5 M log(M/δ))` queries, TV-robust `≤ δ/4`).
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
    -- Compiled retained-batch branch (`O(β^3 L x log^4 M log(M/δ))` queries, TV-robust `≤ δ/4`).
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
  ⟨cor_adapt_uccsd_compiled_general_fresh_of_tomo sk gtomo hM hSQ H hlam U_H hBE_H Q hQ U_Q hBE_Q
      p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1,
   cor_adapt_uccsd_compiled_general_retained_of_tomo sk gtomo hM hSQ H hlam U_H hBE_H Q hQ U_Q hBE_Q
      p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1⟩

/-- **Product-Formula Pauli Path Query Companion (`cor_product_formula_pauli_queries`,
    `app_extensions.tex:278–320`):**
    Connects `product_formula_deriv`, `product_formula_pauli_path_sampling`,
    `pauli_product_comm_rank_le`, and `cor_adapt_uccsd_core_pauli_of_tomo`:
    1. For EVERY reference state `ψ_ref` and generator `j : Fin M`, the exact product-formula
       derivative `∂_{θ_j} E` equals the `jointDist_j`-averaged Pauli path expectation;
    2. For ANY finite sampled list `R_list : Fin K → PauliString n` (`K ≥ 2`) drawn from the
       product-formula Pauli paths, the commutation rank (with or without the `-Y` flag) is `≤ 2 d₀`;
    3. Constructs ONE state-independent `TwoStageGradProtocol n (Fin K → ℝ)` before seeing `ψ_ref`,
       using `B ≤ 2`, `2(n+1) + a_H` live qubits, and `O(L x^3 log(2 + d₀) log(K / δ))` queries
       to estimate all `3 T E_s[g(V_s R_a V_s†)]` simultaneously within `ε` on EVERY `ψ_ref`! -/
theorem cor_product_formula_pauli_queries (ptomo : PauliTomoOracle)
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
    -- Part 1: Exact `HasDerivAt` product-formula derivative = randomized Pauli path average.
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
    -- Part 2: Commutation rank preservation for sampled path Paulis (with `-Y` flag).
    ((pauliCommMatrix R_list).rank ≤ (pauliCommMatrix Q).rank ∧
     (pauliCommMatrix (fun a : Fin K => Fin.cons Pauli1.Y (R_list a))).rank ≤ (pauliCommMatrix Q).rank) ∧
    -- Part 3: State-independent `TwoStageGradProtocol` bounded solely by `d₀ = rank(C₀) / 2`.
    (∃ P_prot : TwoStageGradProtocol n (Fin K → ℝ),
      (∀ τ : P_prot.Transcript, P_prot.batchSize τ ≤ 2 ∧ P_prot.liveQubits τ ≤ 2 * (n + 1) + a_H) ∧
      ∀ (ψ_ref : Ket (QubitVec n)),
        let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU0 ψ_ref
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        1 - δ ≤ probEvent (P_prot.runLaw U_H hBE_H.1 (finUniformDist R hR) V_s hV_s_u ψ) (fun τ =>
          (P_prot.totalQueries τ : ℝ) ≤ (6200000000 * (1 + ptomo.constC)) * L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((K : ℝ) / δ) ∧
          (∀ a : Fin K, |P_prot.output τ a - 3 * (T * probExpect (finUniformDist R hR) (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (pauliHerm (R_list a)))))| ≤ ε))) := by
  intro h S₀ hU0 L d₀ V_s hV_s_u
  have hPart1 : ∀ (ψ_ref : Ket (QubitVec n)) (j : Fin M),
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
          (θ j) := by
    intro ψ_ref j ψ ev
    have hρ0_eq : unitaryConjState (S₀ ^ R * U_ref) hU0 (MState.pure ψ_ref) = MState.pure ψ :=
      unitaryConjState_pure (S₀ ^ R * U_ref) hU0 ψ_ref
    rcases product_formula_pauli_path_sampling Q θ h r hr_lo hr_hi hr_prod j with
      ⟨_, jointDist, _, _, _, hround, _⟩
    refine ⟨jointDist, ?_⟩
    have hpd := product_formula_deriv H H₀ Q θ T hR U_ref hU_ref (MState.pure ψ_ref) j
    refine hpd.congr_deriv ?_
    have hupd : Function.update θ j (θ j) = θ := Function.update_eq_self j θ
    have hρj_eq : unitaryConjState ((unitaryEvol H₀ h *
        pauliRotProd Q (Function.update θ j (θ j)) h 0 M) ^ R * U_ref)
        (Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
          (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q (Function.update θ j (θ j)) h 0 M)) R) hU_ref)
        (MState.pure ψ_ref) = MState.pure ψ := by
      convert hρ0_eq using 2; simp only [S₀, hupd]
    let W_j := pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
    let D_j := unitaryConjHerm W_j (pauliHerm (Q j))
    let coeff : (Fin (M - 1 - j.val) → Bool) × Bool → ℝ := fun bc =>
      (jointDist bc : ℝ) * (3 * (if bc.2 then (ev bc.1).sign else -(ev bc.1).sign))
    have hDj_eq : D_j = ∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
        coeff bc • pauliHerm (ev bc.1).pauli := by
      apply HermitianMat.ext_iff.mpr
      rw [HermitianMat.mat_finset_sum]
      simp only [D_j, unitaryConjHerm_mat, pauliHerm_mat, HermitianMat.mat_smul, coeff]
      dsimp only [W_j]; rw [← hround]
      refine Finset.sum_congr rfl fun bc _ => ?_
      ext x y; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; rfl
    have hgrad_lin : ∀ s : Fin R,
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) D_j) =
        ∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
          coeff bc * gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (pauliHerm (ev bc.1).pauli)) := by
      intro s
      have hconj : unitaryConjHerm (V_s s) D_j =
          ∑ bc, coeff bc • unitaryConjHerm (V_s s) (pauliHerm (ev bc.1).pauli) := by
        apply HermitianMat.ext_iff.mpr
        rw [hDj_eq, unitaryConjHerm_mat, HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum,
          Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun bc _ => ?_
        rw [HermitianMat.mat_smul, HermitianMat.mat_smul, unitaryConjHerm_mat, Matrix.mul_smul, Matrix.smul_mul]
      have hcomm : hermCommutator (unitaryConjHerm (V_s s) D_j) H =
          ∑ bc, coeff bc • hermCommutator (unitaryConjHerm (V_s s) (pauliHerm (ev bc.1).pauli)) H := by
        apply HermitianMat.ext_iff.mpr
        rw [hconj, hermCommutator_mat, HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum,
          Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun bc _ => ?_
        rw [HermitianMat.mat_smul, HermitianMat.mat_smul, hermCommutator_mat,
          Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm]
      change (MState.pure ψ).exp_val (hermCommutator (unitaryConjHerm (V_s s) D_j) H) = _
      rw [hcomm, MState.exp_val, inner_sum]
      refine Finset.sum_congr rfl fun bc _ => ?_
      rw [real_inner_smul_right]; rfl
    have hVs_eq : ∀ s : Fin R,
        (unitaryEvol H₀ h * pauliRotProd Q (Function.update θ j (θ j)) h 0 M) ^ (R - 1 - s.val) *
          unitaryEvol H₀ h = V_s s := fun s => by simp only [V_s, S₀, hupd]
    have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
    have hUnif_eq : probExpect (ProbDistribution.uniform (α := Fin R))
        (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) D_j)) =
        (R : ℝ)⁻¹ * ∑ s : Fin R, gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) D_j) := by
      unfold probExpect; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hunif : (ProbDistribution.uniform (α := Fin R) s : ℝ) = (R : ℝ)⁻¹ := by simp [ProbDistribution.uniform]
      rw [hunif]
    trans (T * probExpect (ProbDistribution.uniform (α := Fin R))
        (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) D_j)))
    · refine congrArg (T * ·) ?_; unfold probExpect
      refine Finset.sum_congr rfl fun s _ => congrArg (_ * ·) ?_
      dsimp only; rw [show T / (R : ℝ) = h from rfl, hρj_eq, hVs_eq s]
    · rw [hUnif_eq]; simp_rw [hgrad_lin]; rw [Finset.sum_comm]
      unfold probExpect; simp only [finUniformDist_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bc _ => Finset.sum_congr rfl fun s _ => ?_
      dsimp only [coeff]; ring
  choose jOf bOf hR_eq using hR_paths
  let J : Matrix (Fin K) (Fin M) (ZMod 2) := Matrix.of fun a i =>
    let ev := pauliPathEval Q θ h r (jOf a) (M - 1 - (jOf a).val) (by omega)
    if i ∈ insert (jOf a) (ev (bOf a)).sineSet then (1 : ZMod 2) else 0
  have hinc : ∀ a : Fin K, pauliToSympVec (R_list a) = ∑ i : Fin M, J a i • pauliToSympVec (Q i) := by
    intro a; rw [hR_eq a]
    rcases product_formula_pauli_path_sampling Q θ h r hr_lo hr_hi hr_prod (jOf a) with
      ⟨_, _, _, _, _, _, hsymp⟩
    exact hsymp (bOf a)
  have hrank := pauli_product_comm_rank_le Q R_list J hinc
  let β_mat : Fin K → Fin K → ℝ := fun a a' => if a = a' then 3 else 0
  have hβ_row : ∀ a : Fin K, ∑ a' : Fin K, |β_mat a a'| ≤ 3 := fun a => by
    rw [Finset.sum_eq_single a]
    · simp [β_mat]
    · intro a' _ ha'; simp [β_mat, Ne.symm ha']
    · simp
  rcases cor_adapt_uccsd_core_pauli_of_tomo ptomo hK H hlam U_H hBE_H R_list
      (finUniformDist R hR) V_s hV_s_u hT β_mat (by norm_num : (1 : ℝ) ≤ 3) hβ_row hε hδ0 hδ1 with
    ⟨P_prot, hdet, hacc⟩
  have hd_le : (pauliCommMatrix R_list).rank / 2 ≤ d₀ := Nat.div_le_div_right hrank.2.1
  have hlog_d_le : paperLog (2 + (((pauliCommMatrix R_list).rank / 2 : ℕ) : ℝ)) ≤
      paperLog (2 + (d₀ : ℝ)) :=
    paperLog_mono (by positivity) (by
      have hcast : (((pauliCommMatrix R_list).rank / 2 : ℕ) : ℝ) ≤ (d₀ : ℝ) := (by exact_mod_cast hd_le)
      linarith)
  refine ⟨hPart1, ⟨hrank.2.1, hrank.2.2.2⟩, ⟨P_prot, hdet, fun ψ_ref => ?_⟩⟩
  set ψ := unitaryMulKet (S₀ ^ R * U_ref) hU0 ψ_ref
  set E := (MState.pure ψ).exp_val H
  set Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
  set x := max 1 (Δ * T / ε)
  refine (hacc ψ).trans (probEvent_mono _ fun τ hτ => ?_)
  refine ⟨?_, fun a => ?_⟩
  · have hq1 := hτ.1
    have hcoeff : (25500000 * (1 + ptomo.constC)) * (3 : ℝ) ^ 5 = 6196500000 * (1 + ptomo.constC) := by ring
    have hC0 := ptomo.constC_pos.le
    have hL0 : 0 ≤ L := by dsimp only [L]; positivity
    have hx0 : 0 ≤ x := le_trans zero_le_one (le_max_left _ _)
    have hlogK := (paperLog_pos ((K : ℝ) / δ)).le
    have hlogd := (paperLog_pos (2 + (d₀ : ℝ))).le
    have hstep : (P_prot.totalQueries τ : ℝ) ≤ (6196500000 * (1 + ptomo.constC)) * L * x ^ 3 *
        paperLog (2 + (d₀ : ℝ)) * paperLog ((K : ℝ) / δ) := by
      calc (P_prot.totalQueries τ : ℝ)
          ≤ (25500000 * (1 + ptomo.constC)) * (3 : ℝ) ^ 5 * L * x ^ 3 *
              paperLog (2 + (((pauliCommMatrix R_list).rank / 2 : ℕ) : ℝ)) * paperLog ((K : ℝ) / δ) := hq1
        _ = (6196500000 * (1 + ptomo.constC)) * L * x ^ 3 *
              paperLog (2 + (((pauliCommMatrix R_list).rank / 2 : ℕ) : ℝ)) * paperLog ((K : ℝ) / δ) := by
              rw [hcoeff]
        _ ≤ (6196500000 * (1 + ptomo.constC)) * L * x ^ 3 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((K : ℝ) / δ) := by gcongr
    have hcore : 0 ≤ (1 + ptomo.constC) * L * x ^ 3 * paperLog (2 + (d₀ : ℝ)) * paperLog ((K : ℝ) / δ) := by positivity
    nlinarith [hstep, hcore]
  · have ha := hτ.2 a
    have hsum_eq : ∑ a' : Fin K, β_mat a a' * (T * probExpect (finUniformDist R hR) (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (pauliHerm (R_list a'))))) =
        3 * (T * probExpect (finUniformDist R hR) (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (pauliHerm (R_list a))))) := by
      rw [Finset.sum_eq_single a]
      · simp [β_mat]
      · intro a' _ ha'; simp [β_mat, Ne.symm ha']
      · simp
    dsimp only at ha
    rw [hsum_eq] at ha
    linarith

end CorollaryL1

/-! ### 4. Proposition L.2: Optimal Copy & Query Costs for Full Signed Pool Gradients
    (`prop:gradient-cost`, `app_extensions.tex:125, 389–464`) -/

section PropositionL2

/-- Explicit cubic lower bound on the number of active double excitations emptying mode `0`:
    for all `n ≥ 6`, `r = |DoubleIdx n| ≥ 6 ≥ 2` and `96 * (r - 1) ≥ n^3`. -/
lemma card_doubleIdx_ge_cubic (n : ℕ) (hn : 6 ≤ n) :
    2 ≤ Fintype.card (DoubleIdx n) ∧ n ^ 3 ≤ 96 * (Fintype.card (DoubleIdx n) - 1) := by
  have hcard := card_doubleIdx n
  set p := n / 2
  set q := n - n / 2
  have hp3 : 3 ≤ p := by dsimp only [p]; omega
  have hq3 : 3 ≤ q := by dsimp only [q, p]; omega
  have h4p : n ≤ 4 * (p - 1) := by dsimp only [p]; omega
  have h2q : n ≤ 2 * q := by dsimp only [q, p]; omega
  have h3q : n ≤ 3 * (q - 1) := by dsimp only [q, p]; omega
  have hchoose : 2 * Nat.choose q 2 = q * (q - 1) := by
    rw [Nat.choose_two_right]
    have hev : Even (q * (q - 1)) := Nat.even_mul_pred_self q
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
  have hchoose_ge3 : 3 ≤ Nat.choose q 2 := by
    have : 6 ≤ q * (q - 1) := Nat.mul_le_mul hq3 (by omega : 2 ≤ q - 1)
    omega
  have hr_ge6 : 6 ≤ Fintype.card (DoubleIdx n) := by
    rw [hcard]
    exact Nat.mul_le_mul (by omega : 2 ≤ p - 1) hchoose_ge3
  have h48r : n ^ 3 ≤ 48 * Fintype.card (DoubleIdx n) := by
    have hmul : n * n * n ≤ (4 * (p - 1)) * (2 * q) * (3 * (q - 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul h4p h2q) h3q
    have hrhs : (4 * (p - 1)) * (2 * q) * (3 * (q - 1)) = 48 * ((p - 1) * Nat.choose q 2) := by
      have : (4 * (p - 1)) * (2 * q) * (3 * (q - 1)) = 24 * (p - 1) * (q * (q - 1)) := by ring
      rw [this, ← hchoose]
      ring
    have hn3 : n ^ 3 = n * n * n := by ring
    rw [hcard, hn3]
    linarith [hmul, hrhs]
  refine ⟨by omega, ?_⟩
  omega

/-- **Unconditional Tomography Query Upper Bound for Proposition L.2 (`Õ(L d / ε)` branch):**
    Requires NO `CoherentGradOracleSpec`! For any `n ≥ 2`, any even ≤2-body `FermionicObjective n`
    with `0 < H.lambdaH`, exact block encoding `U_H` of `H.mat / H.lambdaH` on `a_H` ancillas,
    and variance promise `d` (`ε / 2 < d`), constructs ONE state-independent
    `TwoStageGradProtocol n (FullExcPool n → ℝ)` truncated deterministically at `Q_det = ⌊QBound⌋₊`
    so EVERY transcript obeys `P.totalQueries τ ≤ O((1 + gtomo.constC) * L * (d / ε) * (paperLog n)^5)`,
    achieving simultaneous `≤ ε` error on every `e : FullExcPool n` with Born-rule probability
    `≥ 2 / 3` on EVERY pure state `ψ` with `Δ_H(ψ) ≤ d`! -/
theorem prop_gradient_cost_query_ub_tomo (gtomo : GeneralTomoOracle)
    {n a_H : ℕ} (hn : 2 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((H.lambdaH⁻¹ : ℝ) : ℂ) • H.mat.mat) 1 0)
    {d ε : ℝ} (hε : 0 < ε) (hd_gt : ε / 2 < d) :
    let L := H.lambdaH / ε
    let hV_id : ∀ _ : Fin 1, (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      fun _ => Submonoid.one_mem _
    ∃ P_prot : TwoStageGradProtocol n (FullExcPool n → ℝ),
      (∀ τ : P_prot.Transcript,
        (P_prot.totalQueries τ : ℝ) ≤ (518616000000 * (1 + gtomo.constC)) * L * (d / ε) * (paperLog (n : ℝ)) ^ 5) ∧
      ∀ (ψ : Ket (QubitVec n)),
        vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
        (2 / 3 : ℝ) ≤ probEvent (P_prot.runLaw U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id ψ) (fun τ =>
          ∀ e : FullExcPool n, |P_prot.output τ e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) := by
  intro L hV_id
  -- Expand every pool excitation into `≤ 8` Majorana words and flatten to `M_tot = 8 * K`.
  choose rE βE suppE hrE hexpE hsumE _ _ using fun e : FullExcPool n => poolExcOp_expansion e
  let K := Fintype.card (FullExcPool n)
  let ePool : Fin K ≃ FullExcPool n := (Fintype.equivFin (FullExcPool n)).symm
  have hK_pos : 1 ≤ K := by
    have hs0 : SingleExcIdx n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    have : Nonempty (FullExcPool n) := ⟨Sum.inl hs0⟩
    exact Fintype.card_pos
  let slotSupp : Fin K → Fin 8 → Finset (Fin (2 * n)) := fun j t =>
    if ht : t.val < rE (ePool j) then suppE (ePool j) ⟨t.val, ht⟩ else ∅
  let slotBeta : Fin K → Fin 8 → ℝ := fun j t =>
    if ht : t.val < rE (ePool j) then βE (ePool j) ⟨t.val, ht⟩ else 0
  let M_tot := K * 8
  have hM_ge2 : 2 ≤ M_tot := by dsimp only [M_tot]; omega
  let eFlat : Fin M_tot ≃ Fin K × Fin 8 := finProdFinEquiv.symm
  let baseObs : Fin M_tot → HermitianMat (QubitVec n) ℂ := fun idx =>
    majoranaWordHerm n (slotSupp (eFlat idx).1 (eFlat idx).2)
  let baseBE : Fin M_tot → Matrix (QubitVec 0 × QubitVec n) (QubitVec 0 × QubitVec n) ℂ :=
    fun idx => unitaryZeroAncBlockEnc (baseObs idx).mat
  have hbase_norm : ∀ idx : Fin M_tot, ‖(baseObs idx).mat‖ ≤ 1 := fun idx => by
    have hu : (baseObs idx).mat ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (baseObs idx).H.eq]
      exact majoranaWord_sq_one n _
    exact unitary_l2_opNorm_le_one hu
  have hbase_BE : ∀ idx : Fin M_tot, IsBlockEncoding (baseBE idx) (baseObs idx).mat 1 0 := fun idx =>
    unitaryZeroAncBlockEnc_isBlockEncoding (baseObs idx) (majoranaWord_sq_one n _)
  let β_mat : Fin K → Fin M_tot → ℝ := fun j idx =>
    if (eFlat idx).1 = j then slotBeta j (eFlat idx).2 else 0
  have hslot_l1 : ∀ j : Fin K, ∑ t : Fin 8, |slotBeta j t| = 2 := by
    intro j
    have h1 : ∑ t : Fin 8, |slotBeta j t| =
        ∑ t ∈ Finset.univ.filter (fun t : Fin 8 => t.val < rE (ePool j)),
          (if ht : t.val < rE (ePool j) then |βE (ePool j) ⟨t.val, ht⟩| else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [slotBeta]
      by_cases ht : t.val < rE (ePool j) <;> simp [ht]
    rw [h1]
    have hbij : ∑ t ∈ Finset.univ.filter (fun t : Fin 8 => t.val < rE (ePool j)),
          (if ht : t.val < rE (ePool j) then |βE (ePool j) ⟨t.val, ht⟩| else 0) =
        ∑ l : Fin (rE (ePool j)), |βE (ePool j) l| := by
      refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin (rE (ePool j))))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun l _ => ⟨⟨l.val, lt_of_lt_of_le l.isLt (hrE (ePool j))⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, Fin.ext rfl⟩)
        (fun t ht => by simp only [(Finset.mem_filter.mp ht).2, ↓reduceDIte])
    rw [hbij, hsumE (ePool j)]
  have hβ_row : ∀ j : Fin K, ∑ idx : Fin M_tot, |β_mat j idx| ≤ 2 := by
    intro j
    rw [← Equiv.sum_comp eFlat.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp only [β_mat, Equiv.apply_symm_apply, ↓reduceIte]; exact (hslot_l1 j).le
    · intro j' _ hj'; refine Finset.sum_eq_zero fun t _ => by simp [β_mat, hj']
    · simp
  have htarget_eq : ∀ (ψ : Ket (QubitVec n)) (j : Fin K),
      ∑ idx : Fin M_tot, β_mat j idx * ((1 : ℝ) * probExpect finDirac0 (fun _ =>
        gradDir H.mat (MState.pure ψ) (unitaryConjHerm (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (baseObs idx)))) =
      (MState.pure ψ).exp_val (poolCommOp H.mat (ePool j)) := by
    intro ψ j
    have hconj1 : ∀ idx, unitaryConjHerm (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (baseObs idx) = baseObs idx :=
      fun idx => HermitianMat.ext_iff.mpr (by simp [unitaryConjHerm_mat])
    simp_rw [hconj1, probExpect_const, one_mul]
    rw [← Equiv.sum_comp eFlat.symm, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp only [β_mat, baseObs, Equiv.apply_symm_apply, ↓reduceIte]
      have hcomm := poolCommOp_exp_val_via_expansion H.mat (ePool j) (hexpE (ePool j))
      rw [hcomm, MState.exp_val, inner_sum]
      have hflt : ∑ t : Fin 8, slotBeta j t * gradDir H.mat (MState.pure ψ) (majoranaWordHerm n (slotSupp j t)) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin 8 => t.val < rE (ePool j)),
            (if ht : t.val < rE (ePool j) then
              βE (ePool j) ⟨t.val, ht⟩ * gradDir H.mat (MState.pure ψ) (majoranaWordHerm n (suppE (ePool j) ⟨t.val, ht⟩))
            else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [slotBeta, slotSupp]
        by_cases ht : t.val < rE (ePool j) <;> simp [ht]
      rw [hflt]
      have hbij : ∑ t ∈ Finset.univ.filter (fun t : Fin 8 => t.val < rE (ePool j)),
            (if ht : t.val < rE (ePool j) then
              βE (ePool j) ⟨t.val, ht⟩ * gradDir H.mat (MState.pure ψ) (majoranaWordHerm n (suppE (ePool j) ⟨t.val, ht⟩))
            else 0) =
          ∑ l : Fin (rE (ePool j)), βE (ePool j) l *
            gradDir H.mat (MState.pure ψ) (majoranaWordHerm n (suppE (ePool j) l)) := by
        refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin (rE (ePool j))))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun l _ => ⟨⟨l.val, lt_of_lt_of_le l.isLt (hrE (ePool j))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, Fin.ext rfl⟩)
          (fun t ht => by simp only [(Finset.mem_filter.mp ht).2, ↓reduceDIte])
      rw [hbij]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_smul_right]; rfl
    · intro j' _ hj'; refine Finset.sum_eq_zero fun t _ => by simp [β_mat, hj']
    · simp
  -- Construct ONE state-independent protocol via `cor_adapt_uccsd_core_general_retained_of_tomo`,
  -- truncate deterministically at `Q_det := ⌊QBound⌋₊`, and relabel outputs to `FullExcPool n → ℝ`!
  rcases cor_adapt_uccsd_core_general_retained_of_tomo gtomo hM_ge2 (le_refl 0) H.mat hlam U_H hBE_H
      baseObs hbase_norm baseBE hbase_BE finDirac0 (fun _ => 1) hV_id zero_lt_one
      β_mat (by norm_num : (1 : ℝ) ≤ 2) hβ_row hε (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) with
    ⟨P_raw, hacc_raw⟩
  have hM_le : (M_tot : ℝ) ≤ 8 * (n : ℝ) ^ 4 := by
    have hK_le : K ≤ n ^ 4 := card_fullExcPool_le n (by omega)
    have : M_tot ≤ 8 * n ^ 4 := by dsimp only [M_tot]; omega
    exact_mod_cast this
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_n : 1 ≤ paperLog (n : ℝ) := paperLog_ge_one _
  have hlog_M : paperLog (M_tot : ℝ) ≤ 7 * paperLog (n : ℝ) := by
    have h1 : paperLog (M_tot : ℝ) ≤ paperLog (8 * (n : ℝ) ^ 4) := paperLog_mono (by positivity) hM_le
    have h2 : paperLog (8 * (n : ℝ) ^ 4) ≤ paperLog 8 + paperLog ((n : ℝ) ^ 4) :=
      paperLog_mul_le (by norm_num) (one_le_pow₀ (by linarith))
    have hlog8 : paperLog 8 = 3 := by
      rw [paperLog_eq_logb (by norm_num), show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have hlog_n4 : paperLog ((n : ℝ) ^ 4) ≤ 4 * paperLog (n : ℝ) := by
      simpa using paperLog_pow_le (by linarith : (1 : ℝ) ≤ (n : ℝ)) 4
    linarith
  have hlog_3M : paperLog ((M_tot : ℝ) / (1 / 3 : ℝ)) ≤ 9 * paperLog (n : ℝ) := by
    have h3eq : (M_tot : ℝ) / (1 / 3 : ℝ) = 3 * (M_tot : ℝ) := by ring
    rw [h3eq]
    have h3M_le : 3 * (M_tot : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by linarith
    have h1 : paperLog (3 * (M_tot : ℝ)) ≤ paperLog (32 * (n : ℝ) ^ 4) := paperLog_mono (by positivity) h3M_le
    have h2 : paperLog (32 * (n : ℝ) ^ 4) ≤ paperLog 32 + paperLog ((n : ℝ) ^ 4) :=
      paperLog_mul_le (by norm_num) (one_le_pow₀ (by linarith))
    have hlog32 : paperLog 32 = 5 := by
      rw [paperLog_eq_logb (by norm_num), show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have hlog_n4 : paperLog ((n : ℝ) ^ 4) ≤ 4 * paperLog (n : ℝ) := by
      simpa using paperLog_pow_le (by linarith : (1 : ℝ) ≤ (n : ℝ)) 4
    linarith
  let QBound : ℝ := (518616000000 * (1 + gtomo.constC)) * L * (d / ε) * (paperLog (n : ℝ)) ^ 5
  have hQBound_nn : 0 ≤ QBound := by
    have hC := gtomo.constC_pos.le
    have hL0 : 0 ≤ L := by dsimp only [L]; positivity
    have hd0 : 0 ≤ d / ε := div_nonneg (by linarith) hε.le
    positivity
  let Q_det : ℕ := Nat.floor QBound
  let P_trunc : TwoStageGradProtocol n (Fin K → ℝ) := P_raw.truncate Q_det (fun _ => 0)
  let relabelOut : (Fin K → ℝ) → FullExcPool n → ℝ := fun v e => v (ePool.symm e)
  let P_prot : TwoStageGradProtocol n (FullExcPool n → ℝ) := P_trunc.mapOut relabelOut
  refine ⟨P_prot, ?_, ?_⟩
  · intro τ
    rcases extMapProtocolOut_copies relabelOut (P_trunc.protOf τ.1) τ.2 with ⟨t₀, ht₀⟩
    have hq_eq : P_prot.totalQueries τ = P_trunc.totalQueries ⟨τ.1, t₀⟩ := by
      dsimp only [TwoStageGradProtocol.totalQueries, TwoStageGradProtocol.calQueries, P_prot,
        TwoStageGradProtocol.mapOut]
      rw [ht₀]
    rw [hq_eq]
    have hle_nat : P_trunc.totalQueries ⟨τ.1, t₀⟩ ≤ Q_det :=
      TwoStageGradProtocol.truncate_totalQueries_le Q_det (fun _ => 0) P_raw ⟨τ.1, t₀⟩
    exact (Nat.cast_le.mpr hle_nat).trans (Nat.floor_le hQBound_nn)
  · intro ψ hΔ_le_d
    set Δ := vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec)
    have hx_le : max 1 (Δ * 1 / ε) ≤ 2 * (d / ε) := by
      rw [mul_one]
      apply max_le
      · have : 1 / 2 < d / ε := by rw [div_lt_div_iff₀ (by norm_num) hε]; linarith
        linarith
      · have hle : Δ / ε ≤ d / ε := div_le_div_of_nonneg_right hΔ_le_d hε.le
        have hdpos : 0 < d / ε := div_pos (by linarith) hε
        linarith
    let E_pool : (FullExcPool n → ℝ) → Prop := fun est =>
      ∀ e : FullExcPool n, |est e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε
    -- Step A: Relate `P_prot = P_trunc.mapOut relabelOut` back to `P_trunc` via `extMapProtocolOut_event_prob`.
    have hmap_eq : probEvent (P_prot.runLaw U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id ψ)
          (fun τ => E_pool (P_prot.output τ)) =
        probEvent (P_trunc.runLaw U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id ψ)
          (fun τ => E_pool (relabelOut (P_trunc.output τ))) := by
      have hsplit : ∀ {Out' : Type} (Q : TwoStageGradProtocol n Out') (F : Out' → Prop) [DecidablePred F],
          probEvent (Q.runLaw U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id ψ) (fun τ => F (Q.output τ)) =
            ∑ runs : Q.CalRuns, (qpeCalDist U_H hBE_H.1 Q.m_bits Q.k_med ψ runs : ℝ) *
              protocolEventProb (Q.protOf runs)
                (ampSuffixState U_H hBE_H.1 finDirac0 (fun _ => 1) hV_id (Q.rOf runs) ψ) F := by
        intro Out' Q F _
        rw [probEvent_eq_expect, probExpect, TwoStageGradProtocol.runLaw, probBindSigma, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun runs _ => ?_
        rw [protocolEventProb, probEvent_eq_expect, probExpect, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        change ((qpeCalDist U_H hBE_H.1 Q.m_bits Q.k_med ψ runs : ℝ) * _) * _ = _
        exact mul_assoc _ _ _
      rw [hsplit P_prot E_pool, hsplit P_trunc (fun v => E_pool (relabelOut v))]
      refine Finset.sum_congr rfl fun runs _ => congrArg (_ * ·) ?_
      exact extMapProtocolOut_event_prob relabelOut (P_trunc.protOf runs) _ E_pool
    rw [hmap_eq]
    -- Step B: Apply `twoStage_truncate_event_prob_ge` to drop truncation on the `≤ Q_det` good event!
    refine le_trans ?_ (twoStage_truncate_event_prob_ge Q_det (fun _ => 0) P_raw U_H hBE_H.1
      finDirac0 (fun _ => 1) hV_id ψ (fun v => E_pool (relabelOut v)))
    have h23 : (2 / 3 : ℝ) = 1 - (1 / 3 : ℝ) := by norm_num
    rw [h23]
    refine (hacc_raw ψ).trans (probEvent_mono _ fun τ hτ => ?_)
    have hq_le : (P_raw.totalQueries τ : ℝ) ≤ QBound := by
      have hq0 : (P_raw.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * (2 : ℝ) ^ 3 * (H.lambdaH * 1 / ε) *
          max 1 (Δ * 1 / ε) * (paperLog (M_tot : ℝ)) ^ 4 * paperLog ((M_tot : ℝ) / (1 / 3 : ℝ)) := hτ.1
      have hL1 : H.lambdaH * 1 / ε = L := by dsimp only [L]; ring
      rw [hL1] at hq0
      have hpow4 : (paperLog (M_tot : ℝ)) ^ 4 ≤ (7 * paperLog (n : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (paperLog_pos _).le hlog_M 4
      have hC := gtomo.constC_pos.le
      have hL0 : 0 ≤ L := by dsimp only [L]; positivity
      have hfac0 : 0 ≤ (1500000 * (1 + gtomo.constC)) * (2 : ℝ) ^ 3 * L := by positivity
      have hlogM4 : 0 ≤ (paperLog (M_tot : ℝ)) ^ 4 := pow_nonneg (paperLog_pos _).le 4
      have hlog30 : 0 ≤ paperLog ((M_tot : ℝ) / (1 / 3 : ℝ)) := (paperLog_pos _).le
      calc (P_raw.totalQueries τ : ℝ)
          ≤ (1500000 * (1 + gtomo.constC)) * (2 : ℝ) ^ 3 * L * max 1 (Δ * 1 / ε) *
              (paperLog (M_tot : ℝ)) ^ 4 * paperLog ((M_tot : ℝ) / (1 / 3 : ℝ)) := hq0
        _ ≤ (1500000 * (1 + gtomo.constC)) * (2 : ℝ) ^ 3 * L * (2 * (d / ε)) *
              (7 * paperLog (n : ℝ)) ^ 4 * (9 * paperLog (n : ℝ)) := by
            have hd_pos : 0 ≤ 2 * (d / ε) := by
              have hd0' : 0 < d := (by linarith only [hd_gt, hε]); positivity
            exact mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left hx_le hfac0) hpow4 hlogM4 (mul_nonneg hfac0 hd_pos))
              hlog_3M hlog30 (by positivity)
        _ = QBound := by dsimp only [QBound]; ring
    refine ⟨Nat.le_floor hq_le, fun e => ?_⟩
    have hje := hτ.2.2 (ePool.symm e)
    dsimp only at hje
    rw [htarget_eq ψ (ePool.symm e), ePool.apply_symm_apply e] at hje
    dsimp only [relabelOut]
    linarith

/-- **Coherent Gradient Query Upper Bound for Proposition L.2 (`Õ(L n^{3/2})` branch):**
    Wires `CoherentGradOracleSpec` with our from-scratch proved `fermionic_pool_mu_l2_bound`
    (`‖μ‖_2 ≤ 10 n √n λ_H`, NOT hardcoded!) to estimate all `FullExcPool n` signed derivatives
    within `ε` with probability `≥ 2 / 3` using `Õ(L n^{3/2})` coherent queries. -/
theorem prop_gradient_cost_query_ub_coherent (coh : CoherentGradOracleSpec)
    {n : ℕ} (hn : 1 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (ψ : Ket (QubitVec n)) {ε : ℝ} (hε : 0 < ε) :
    let L := H.lambdaH / ε
    ∃ (Q Out : ℕ) (dist : ProbDistribution (Fin Out)) (est : Fin Out → FullExcPool n → ℝ),
      (Q : ℝ) ≤ (10 * coh.constC) * L * ((n : ℝ) * Real.sqrt (n : ℝ)) *
        (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp ∧
      (2 / 3 : ℝ) ≤ probEvent dist (fun z =>
        ∀ e : FullExcPool n, |est z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) := by
  intro L
  let K := Fintype.card (FullExcPool n)
  let ePool : Fin K ≃ FullExcPool n := (Fintype.equivFin (FullExcPool n)).symm
  let G : Fin K → HermitianMat (QubitVec n) ℂ := fun j => poolCommOp H.mat (ePool j)
  let μ : Fin K → ℝ := fun j => poolAnticommWeight H (ePool j)
  have hmu := fermionic_pool_mu_l2_bound hn H
  have hG_bd : ∀ j : Fin K, ‖(G j).mat‖ ≤ μ j := fun j => hmu.2.1 (ePool j)
  have hμ_nn : ∀ j : Fin K, 0 ≤ μ j := fun j => (hmu.1 (ePool j)).1
  rcases coh.estimate ψ K G μ hG_bd hμ_nn ε hε with ⟨Q, Out, dist, rawEst, hQ_bd, hacc⟩
  have hsum_eq : ∑ j : Fin K, (μ j) ^ 2 = ∑ e : FullExcPool n, (poolAnticommWeight H e) ^ 2 :=
    Equiv.sum_comp ePool (fun e => (poolAnticommWeight H e) ^ 2)
  set muL2 := Real.sqrt (∑ j : Fin K, (μ j) ^ 2)
  have hmuL2_le : muL2 ≤ 10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH := by
    dsimp only [muL2]; rw [hsum_eq]; exact hmu.2.2.2.2
  have hmuL2_div : muL2 / ε ≤ 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have h1 : muL2 / ε ≤ (10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH) / ε :=
      div_le_div_of_nonneg_right hmuL2_le hε.le
    have h2 : (10 * (n : ℝ) * Real.sqrt (n : ℝ) * H.lambdaH) / ε =
        10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)) := by dsimp only [L]; ring
    linarith
  have hK_le : (K : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast card_fullExcPool_le n hn
  have harg_le : max 2 ((K : ℝ) * (1 + muL2 / ε)) ≤
      max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))) := by
    apply max_le_max_left
    have hnn1 : 0 ≤ 1 + muL2 / ε := by positivity
    exact mul_le_mul hK_le (by linarith) hnn1 (by positivity)
  have hlog_le : paperLog (max 2 ((K : ℝ) * (1 + muL2 / ε))) ≤
      paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ))))) :=
    paperLog_mono (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)) harg_le
  refine ⟨Q, Out, dist, fun z e => rawEst z (ePool.symm e), ?_, ?_⟩
  · have hC := coh.constC_pos.le
    have hpow_le := pow_le_pow_left₀ (paperLog_pos _).le hlog_le coh.logExp
    calc (Q : ℝ)
        ≤ coh.constC * (muL2 / ε) * (paperLog (max 2 ((K : ℝ) * (1 + muL2 / ε)))) ^ coh.logExp := hQ_bd
      _ ≤ coh.constC * (10 * L * ((n : ℝ) * Real.sqrt (n : ℝ))) *
            (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmuL2_div hC) hpow_le
            (pow_nonneg (paperLog_pos _).le _) (by positivity)
      _ = (10 * coh.constC) * L * ((n : ℝ) * Real.sqrt (n : ℝ)) *
            (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp := by ring
  · refine hacc.trans (probEvent_mono dist fun z hz e => ?_)
    have h := hz (ePool.symm e)
    simpa only [G, ePool.apply_symm_apply e] using h

/-- **Proposition L.2 (`prop_gradient_cost_of_tomo`, `prop:gradient-cost`,
    `app_extensions.tex:125–141, 389–464`):**
    Complete tight characterization of both trial-copy and coherent-query complexity for
    estimating all signed derivatives `⟨[H, F_e - F_e†]⟩_ψ` of the full single+double
    fermionic excitation pool `FullExcPool n` (`n ≥ 6`) under variance promise `Δ_H ≤ d`:
    1. **`d ≤ ε / 2` (Zero-cost regime):** deterministic `0` achieves `≤ ε` error on every
       `H : FermionicObjective n` and pure state `ψ` with `Δ_H ≤ d`.
    2. **`ε / 2 < d` — Copy Lower Bound (`Ω(L^2)`):** explicit 1-body `H = lamH • Z_0` and
       exact-variance (`Δ_H = d`) pure states force `N ≥ L^2 / 36` copies for ANY adaptive
       batch protocol with unrestricted batch size `B` (`variance_promise_copy_lb`).
    3. **`ε / 2 < d` — Copy Upper Bound (`Õ(L^2)`):** for ANY `H : FermionicObjective n`
       (`H.lambdaH = lamH`) and state `ρ`, `table3_large_batch_ub_of_tomo` achieves `≤ ε` error
       with probability `≥ 2 / 3` using `O(L^2 (paperLog n)^4 paperLog(3 n))` trial copies.
    4. **`ε / 2 < d` — Query Lower Bound (`Ω(L min(d / ε, n^{3/2}))`):** explicit 1-body
       `H = lamH • Z_0` and exact-variance (`Δ_H = d`) pure states with
       `k = min(|DoubleIdx n| - 1, ⌊(max 1 (d/ε))^2⌋)` force
       `Q ≥ ((1 - √(8/9)) / (40 √2)) * L * min (d / ε) (n √n)` coherent queries
       (`variance_promise_query_lb`).
    5. **`ε / 2 < d` — Query Upper Bound (`Õ(L min(d / ε, n^{3/2}))`):** for ANY
       `H : FermionicObjective n` (`H.lambdaH = lamH`), block encoding `U_H`, and pure state `ψ`
       with `Δ_H ≤ d`, achieves `≤ ε` error with probability `≥ 2 / 3` using
       `Õ(L min(d / ε, n^{3/2}))` coherent queries (combining unconditional
       `prop_gradient_cost_query_ub_tomo` and `prop_gradient_cost_query_ub_coherent` with
       our proved `fermionic_pool_mu_l2_bound`)! -/
theorem prop_gradient_cost_of_tomo (gtomo : GeneralTomoOracle) (coh : CoherentGradOracleSpec)
    (n : ℕ) (hn : 6 ≤ n) {lamH d ε : ℝ} (hlam : 0 < lamH) (_hd0 : 0 ≤ d)
    (hd_le : d ≤ lamH) (hε : 0 < ε) :
    let hn0 : 0 < n := by omega
    let L := lamH / ε
    let H_lb : HermitianMat (QubitVec n) ℂ := lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z)
    -- Part 1: `d ≤ ε / 2` zero-cost branch.
    (d ≤ ε / 2 →
      ∀ (H : FermionicObjective n) (ψ : Ket (QubitVec n)),
        vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
        ∀ e : FullExcPool n, |(0 : ℝ) - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) ∧
    -- Parts 2–5: `ε / 2 < d` tight copy `Θ̃(L^2)` and query `Θ̃(L min(d/ε, n^{3/2}))` bounds.
    (ε / 2 < d →
      let b : ℝ := max 1 (d / ε)
      let hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let θ : ℝ := Real.arcsin (d / lamH) / 2
      let k : ℕ := min (Fintype.card (DoubleIdx n) - 1) (Nat.floor (b ^ 2))
      -- Part 2: Unconditional copy lower bound `L^2 / 36 ≤ N`.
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
      -- Part 3: State-independent copy upper bound `O(L^2 (paperLog n)^4 paperLog(3 n))`.
      (∀ (H : FermionicObjective n), H.lambdaH = lamH →
        ∃ (B : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (FullExcPool n → ℝ) B),
          (∀ τ : P.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
              (268912 * gtomo.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog (3 * (n : ℝ))) ∧
          (B : ℝ) ≤ (38416 * gtomo.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 ∧
          ∀ (ρ : MState (QubitVec n)),
            (2 / 3 : ℝ) ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ e : FullExcPool n, |AdaptiveBatchProtocol.transcriptOut τ e - ρ.exp_val (poolCommOp H.mat e)| ≤ ε)) ∧
      -- Part 4: Unconditional coherent query lower bound `Ω(L min(d / ε, n √n))`.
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
      -- Part 5: Matching coherent query upper bound `Õ(L min(d / ε, n √n))`
      -- (state-independent `TwoStageGradProtocol` in the `d / ε ≤ n √n` tomography regime +
      --  `CoherentGradOracleSpec` wired with proved `fermionic_pool_mu_l2_bound` in the `n √n < d / ε` regime).
      (∀ (H : FermionicObjective n), H.lambdaH = lamH →
        ∀ (a_H : ℕ) (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
          (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat.mat) 1 0),
          let QBound_min : ℝ := (518616000000 * (1 + gtomo.constC) + 10 * coh.constC) * L *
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
                  ∀ e : FullExcPool n, |est z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)))) := by
  intro hn0 L H_lb
  constructor
  · -- Part 1: `d ≤ ε / 2` zero-cost branch via `poolCommOp_pure_abs_le_two_Delta`.
    intro hd_small H ψ hΔ e
    rw [zero_sub, abs_neg]
    have h1 := poolCommOp_pure_abs_le_two_Delta H.mat ψ e
    linarith
  · -- Parts 2–5: `ε / 2 < d`.
    intro hd_gt b hb θ k
    have hd_pos : 0 < d := lt_trans (by positivity) hd_gt
    have hε_lt : ε < 2 * d := by linarith
    have hL_gt_half : 1 / 2 < L := by
      dsimp only [L]
      rw [div_lt_div_iff₀ (by norm_num) hε]
      linarith [hd_le]
    have hcard_cub := card_doubleIdx_ge_cubic n hn
    -- Part 2: Copy lower bound via `variance_promise_copy_lb` at `k = 1`.
    have hPart2 : ∃ (hk1_b : ((1 : ℕ) : ℝ) ≤ b ^ 2) (idxOf : Fin 2 ↪ DoubleIdx n),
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
          L ^ 2 / 36 ≤ (N : ℝ) := by
      have hk1_b : ((1 : ℕ) : ℝ) ≤ b ^ 2 := by
        have hb1 : (1 : ℝ) ≤ b := le_max_left _ _
        simpa using one_le_pow₀ hb1 (n := 2)
      rcases variance_promise_copy_lb n (by omega) hlam hd_pos hd_le hε hε_lt
          zero_lt_one hcard_cub.1 hk1_b with ⟨idxOf, hvar, _, hlb⟩
      refine ⟨hk1_b, idxOf, hvar, ?_⟩
      intro Out _ _ est B N P hle hacc
      refine hlb est P hle fun s => ?_
      refine (hacc s).trans (probEvent_mono _ fun out hg j => ?_)
      have heq_op : poolCommOp H_lb (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc))) =
          ⟨H_lb.mat * (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) -
            (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) * H_lb.mat, by
            change (H_lb.mat * (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) -
              (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) * H_lb.mat)ᴴ = _
            simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, H_lb.H.eq,
              Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub]
            abel⟩ := by
        apply HermitianMat.ext_iff.mpr
        change H_lb.mat * (poolExcOp (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc))) -
            (poolExcOp (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc))))ᴴ) -
          (poolExcOp (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc))) -
            (poolExcOp (Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc))))ᴴ) * H_lb.mat = _
        rw [poolExcOp_doubleIdxToPool hn0 (idxOf j.castSucc)]
        rfl
      have hj := hg j
      dsimp only at hj ⊢
      rwa [heq_op] at hj
    -- Part 3: State-independent copy upper bound via `table3_large_batch_ub_of_tomo` at `δ = 1 / 3`.
    have hPart3 : ∀ (H : FermionicObjective n), H.lambdaH = lamH →
        ∃ (B : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (FullExcPool n → ℝ) B),
          (∀ τ : P.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
              (268912 * gtomo.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog (3 * (n : ℝ))) ∧
          (B : ℝ) ≤ (38416 * gtomo.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 ∧
          ∀ (ρ : MState (QubitVec n)),
            (2 / 3 : ℝ) ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ e : FullExcPool n, |AdaptiveBatchProtocol.transcriptOut τ e - ρ.exp_val (poolCommOp H.mat e)| ≤ ε) := by
      intro H hH_lam
      have hlamH : 0 < H.lambdaH := by rwa [hH_lam]
      have hL_gt : 1 / 4 < H.lambdaH / ε := by rw [hH_lam]; linarith [hL_gt_half]
      rcases table3_large_batch_ub_of_tomo gtomo (by omega) H hlamH hε hL_gt
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) with
        ⟨B, P, hN_bd, hB_bd, hacc⟩
      have h3n : (n : ℝ) / (1 / 3 : ℝ) = 3 * (n : ℝ) := by ring
      have h23 : (1 - 1 / 3 : ℝ) = 2 / 3 := by norm_num
      refine ⟨B, P, fun τ => ?_, ?_, fun ρ => ?_⟩
      · have h := hN_bd τ; rwa [hH_lam, h3n] at h
      · rwa [hH_lam] at hB_bd
      · have h := hacc ρ; rwa [h23] at h
    -- Part 4: Query lower bound via `variance_promise_query_lb` at `k = min (r - 1) ⌊b^2⌋`.
    have hPart4 : ∃ (hk_b : (k : ℝ) ≤ b ^ 2) (idxOf : Fin (k + 1) ↪ DoubleIdx n),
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
              min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ (Q : ℝ) := by
      have hk_r : k + 1 ≤ Fintype.card (DoubleIdx n) := by
        have h1 : k ≤ Fintype.card (DoubleIdx n) - 1 := Nat.min_le_left _ _
        have h2 := hcard_cub.1
        omega
      have hk_b : (k : ℝ) ≤ b ^ 2 := by
        have h1 : (k : ℝ) ≤ (Nat.floor (b ^ 2) : ℝ) := by exact_mod_cast Nat.min_le_right _ _
        exact h1.trans (Nat.floor_le (by positivity))
      -- Lower bound `Real.sqrt k ≥ (1 / 10) * min (d / ε) (n * √n)`.
      have hsqrt_k : (1 / 10 : ℝ) * min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ Real.sqrt (k : ℝ) := by
        set m := min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ))
        have hm0 : 0 ≤ m := le_min (div_nonneg hd_pos.le hε.le) (by positivity)
        have hm_sq_le_k : (m / 10) ^ 2 ≤ (k : ℝ) := by
          have hm_le_d : m ≤ d / ε := min_le_left _ _
          have hm_le_n : m ≤ (n : ℝ) * Real.sqrt (n : ℝ) := min_le_right _ _
          have hm2_d : m ^ 2 ≤ (d / ε) ^ 2 := pow_le_pow_left₀ hm0 hm_le_d 2
          have hm2_n : m ^ 2 ≤ (n : ℝ) ^ 3 := by
            have h1 : m ^ 2 ≤ ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ hm0 hm_le_n 2
            have h2 : ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
            linarith
          rcases le_total (Fintype.card (DoubleIdx n) - 1) (Nat.floor (b ^ 2)) with hle | hle
          · have hk_eq : k = Fintype.card (DoubleIdx n) - 1 := Nat.min_eq_left hle
            have hr_cub : (n : ℝ) ^ 3 ≤ 96 * (k : ℝ) := by
              rw [hk_eq]; exact_mod_cast hcard_cub.2
            nlinarith [hm2_n, hr_cub]
          · have hk_eq : k = Nat.floor (b ^ 2) := Nat.min_eq_right hle
            have hb2_ge1 : (1 : ℝ) ≤ b ^ 2 := one_le_pow₀ (le_max_left _ _)
            have hfl_ge : b ^ 2 / 2 ≤ (k : ℝ) := by
              rw [hk_eq]
              have hlt := Nat.lt_floor_add_one (b ^ 2)
              have hfl_ge1 : (1 : ℝ) ≤ (Nat.floor (b ^ 2) : ℝ) := by
                have : 1 ≤ Nat.floor (b ^ 2) := Nat.le_floor (by simpa using hb2_ge1)
                exact_mod_cast this
              linarith
            have hd_le_b : (d / ε) ^ 2 ≤ b ^ 2 :=
              pow_le_pow_left₀ (div_nonneg hd_pos.le hε.le) (le_max_right _ _) 2
            nlinarith [hm2_d, hd_le_b, hfl_ge]
        calc (1 / 10 : ℝ) * m
            = m / 10 := by ring
          _ = Real.sqrt ((m / 10) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hm_sq_le_k
      rcases variance_promise_query_lb n (by omega) hlam hd_pos hd_le hε hε_lt k hk_r hk_b with
        ⟨idxOf, hvar, hu, hlb⟩
      refine ⟨hk_b, idxOf, hvar, hu, ?_⟩
      intro w _ _ Q φ₀ ctrl Vloc hV_u B hB_norm O
      rcases hlb Q φ₀ ctrl Vloc hV_u B hB_norm with ⟨hO_u, hq⟩
      refine ⟨hO_u, fun hsucc => ?_⟩
      have hq1 := hq hsucc
      have hconst_pos : 0 < (1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2) := by
        have hsqrt_lt : Real.sqrt (8 / 9) < 1 := by
          rw [Real.sqrt_lt' zero_lt_one]; norm_num
        positivity
      have hL0 : 0 ≤ L := by dsimp only [L]; positivity
      have h2 : ((1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2)) * L *
          ((1 / 10 : ℝ) * min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
          ((1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2)) * L * Real.sqrt (k : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_k (mul_nonneg hconst_pos.le hL0)
      have hEq : ((1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2)) * L *
          ((1 / 10 : ℝ) * min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ))) =
          ((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
          min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      linarith [h2, hq1, hEq]
    -- Part 5: Query upper bound combining state-independent `prop_gradient_cost_query_ub_tomo`
    -- (`d / ε ≤ n √n`) and `prop_gradient_cost_query_ub_coherent` (`n √n < d / ε`).
    have hPart5 : ∀ (H : FermionicObjective n), H.lambdaH = lamH →
        ∀ (a_H : ℕ) (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
          (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat.mat) 1 0),
          let QBound_min : ℝ := (518616000000 * (1 + gtomo.constC) + 10 * coh.constC) * L *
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
                  ∀ e : FullExcPool n, |est z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)) := by
      intro H hH_lam a_H U_H hBE_H QBound_min hV_id
      have hlamH : 0 < H.lambdaH := by rwa [hH_lam]
      have hC1 : 0 ≤ 518616000000 * (1 + gtomo.constC) := by have := gtomo.constC_pos; positivity
      have hC2 : 0 ≤ 10 * coh.constC := by have := coh.constC_pos; positivity
      have hL0 : 0 ≤ L := by dsimp only [L]; positivity
      have hP1 : 0 ≤ (paperLog (n : ℝ)) ^ 5 := pow_nonneg (paperLog_pos _).le 5
      have hP2 : 0 ≤ (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp :=
        pow_nonneg (paperLog_pos _).le _
      constructor
      · intro hcmp
        have hmin : min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) = d / ε := min_eq_left hcmp
        have hBE' : IsBlockEncoding U_H (((H.lambdaH⁻¹ : ℝ) : ℂ) • H.mat.mat) 1 0 := by rwa [hH_lam]
        rcases prop_gradient_cost_query_ub_tomo gtomo (by omega) H hlamH U_H hBE' hε hd_gt with
          ⟨P_prot, hQ, hacc⟩
        refine ⟨P_prot, fun τ => ?_, hacc⟩
        have hQτ := hQ τ; rw [hH_lam] at hQτ
        dsimp only [QBound_min]; rw [hmin]
        have hd0' : 0 ≤ d / ε := div_nonneg hd_pos.le hε.le
        have h1 : (518616000000 * (1 + gtomo.constC)) * L * (d / ε) * (paperLog (n : ℝ)) ^ 5 ≤
            (518616000000 * (1 + gtomo.constC) + 10 * coh.constC) * L * (d / ε) *
              ((paperLog (n : ℝ)) ^ 5 +
                (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp) := by
          have hA : (518616000000 * (1 + gtomo.constC)) * (paperLog (n : ℝ)) ^ 5 ≤
              (518616000000 * (1 + gtomo.constC) + 10 * coh.constC) *
                ((paperLog (n : ℝ)) ^ 5 +
                  (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp) :=
            mul_le_mul (by linarith) (by linarith) hP1 (by linarith)
          have hmul := mul_le_mul_of_nonneg_right hA (mul_nonneg hL0 hd0')
          linarith
        exact hQτ.trans h1
      · intro hcmp ψ _
        have hmin : min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) = (n : ℝ) * Real.sqrt (n : ℝ) :=
          min_eq_right hcmp.le
        rcases prop_gradient_cost_query_ub_coherent coh (by omega) H hlamH ψ hε with
          ⟨Q, Out, dist, est, hQ, hacc⟩
        rw [hH_lam] at hQ
        refine ⟨Q, Out, dist, est, ?_, hacc⟩
        dsimp only [QBound_min]; rw [hmin]
        have hn0' : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
        have h1 : (10 * coh.constC) * L * ((n : ℝ) * Real.sqrt (n : ℝ)) *
              (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp ≤
            (518616000000 * (1 + gtomo.constC) + 10 * coh.constC) * L * ((n : ℝ) * Real.sqrt (n : ℝ)) *
              ((paperLog (n : ℝ)) ^ 5 +
                (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp) := by
          have hA : (10 * coh.constC) *
                (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp ≤
              (518616000000 * (1 + gtomo.constC) + 10 * coh.constC) *
                ((paperLog (n : ℝ)) ^ 5 +
                  (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp) :=
            mul_le_mul (by linarith) (by linarith) hP2 (by linarith)
          have hmul := mul_le_mul_of_nonneg_right hA (mul_nonneg hL0 hn0')
          linarith
        exact hQ.trans h1
    exact ⟨hPart2, hPart3, hPart4, hPart5⟩

end PropositionL2


end WUP.ADAPTGradients
