import WUP.ADAPTGradients
import WUP.ADAPTGradients.PaperClaimsClosureCore

/-!
# Paper Claims Closure — Finite-Precision Path & Step Sampling (`PATH` Core)

Self-contained closure for the `PATH` correspondence finding from the paper correspondence review
(`app_extensions.tex:262–331`, zero edits to any of the 116 certified `WUP.*` modules):

1. **Section 1 (`FinitePrecision4Branch`):**
   - `dyadicRound4Dist` & `dyadicRound4Dist_err_le`: exact `b_coin`-bit dyadic rounding of any
     4 nonnegative weights (`|q d - w d / S| ≤ 3 / 2^{b_coin}`) with **ZERO equality-to-zero test**.
   - `FinitePathApprox`, `finitePathWeights4`, `finitePathPHat`, `finitePathApprox_bounds`:
     positive/negative-part 4-branch weights `![c_+, c_-, (r s)_+, (r s)_-]` using finite-precision
     approximations `(ĉ_ℓ, ŝ_ℓ, r̂_ℓ)` with uniform error `δ_a` (`256 * max 1 M * δ_a ≤ 1`).
   - `finitePathStep4`, `finitePathEval4`, `finitePathJointDist`, `finitePathSign4`,
     `finitePathPauli4`: finite-precision 4-branch propagation tree + `b_coin`-bit final sign coin.
   - `finitePathJointDist_bias_norm_le`: telescoping operator-norm bias
     `≤ M · (6 δ_a + 120 / 2^{b_coin}) + 6 / 2^{b_coin}` with uniform branch weight `< 3`
     (**ZERO `4^M` blowup!**).
   - `finitePathPauli4_in_symp_span`: every sampled Pauli lies in the `ℤ₂`-span of `{Q_0, ..., Q_{M-1}}`,
     preserving commutation rank `≤ 2 d₀`.
   - `dyadicUnifStepDist`, `dyadicUnifStepDist_pointwise_err`, `tvDist_dyadicUnifStepDist_le`,
     `probExpect_dyadicUnifStepDist_sub_unif_le`: `b_step`-bit uniform step draw `u ↦ u % R` over
     `Fin R` with exact TV bound `≤ R / 2^{b_step}` and expectation error `≤ (R / 2^{b_step}) · B_f`.

2. **Section 2 (`FinitePrecisionProductFormula`):**
   - `finitePath_hoeffding_simultaneous`: simultaneous `M`-coordinate Hoeffding + precision bias
     bound for `K_p` i.i.d. finite-precision path draws on any `(n + 1)`-qubit flag state `σ`.
   - `finite_precision_single_product_trial_copies`: `R = 1, T = 1, H₀ = 0` trial-copy
     specialization combining finite-precision path draws + unflagged `≤ 2 n`-qubit Theorem 1
     reduction (`B ≤ 2`, `≤ 2 n` live qubits, exact `HasDerivAt`, `O(L⁴ log(2 + d₀) log(M K_p / δ))`
     copies).
   - `finite_precision_product_formula_two_stage`: general multi-step `R ≥ 1, T > 0, H₀` product
     formula combining BOTH `dyadicUnifStepDist R hR b_step` AND `finitePathJointDist` with
     `TwoStageGradProtocol` (`cor_adapt_uccsd_core_pauli_of_tomo pauliTomoOracle`), proving exact
     `HasDerivAt`, `B ≤ 2`, `≤ 2 (n + 1) + a_H` live qubits, actual query bound
     `O(L x³ log(2 + d₀) log(M K_p / δ))`, and simultaneous `≥ 1 - δ` error `≤ ε` accounting for
     step-draw TV bias + path precision bias + path Monte Carlo error + tomography error.

3. **Section 3 (`PathRegression`):**
   - `regression_PATH_R3_XZ_nondyadic`: concrete `R = 3`, noncommuting `X, Z`, strictly non-dyadic
     angle `h θ₁ = 1 / 9`, concrete rational `(ĉ, ŝ, r̂) = (![1, 161/162], ![0, 1/9], ![2783/1024, 1])`
     (`δ_a = 1 / 1024, b_coin = 12, b_step = 8`), verifying non-dyadicity, anticommutation,
     path operator-norm bias `< 1 / 12` on both `j = 0, 1`, and `R = 3` step TV `< 1 / 64`.
-/

open BigOperators Complex Matrix WUP.Foundations WUP.PauliTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

namespace WUP.ADAPTGradients

noncomputable section

/-! ## Shared Private Helpers -/

private lemma prod_le_prod_real {ι : Type} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        hfs hga

private lemma one_le_prod_real {ι : Type} [DecidableEq ι] (s : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ s, 1 ≤ g i) : 1 ≤ ∏ i ∈ s, g i := by
  simpa using prod_le_prod_real s (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hg

/-- Structural batch-bound lift for `CostedBatchProtocol` (`B₁ ≤ B₂`), preserving copies,
    peak live qubits, and exact transcript output distribution. -/
private def costedLiftBatch {d Out : Type} [Fintype d] [DecidableEq d] {B₁ B₂ : ℕ}
    (hle : B₁ ≤ B₂) : CostedBatchProtocol d Out B₁ → CostedBatchProtocol d Out B₂
  | .halt out b q => .halt out b q
  | .step k hk m hm Λ g o b q next =>
      .step k (hk.trans hle) m hm Λ g o b q (fun y => costedLiftBatch hle (next y))

private lemma costedLiftBatch_resources {d Out : Type} [Fintype d] [DecidableEq d] {B₁ B₂ : ℕ}
    (hle : B₁ ≤ B₂) (P : CostedBatchProtocol d Out B₁) (τ : (costedLiftBatch hle P).Transcript) :
    ∃ τ₀ : P.Transcript,
      CostedBatchProtocol.transcriptCopies τ = CostedBatchProtocol.transcriptCopies τ₀ ∧
      CostedBatchProtocol.transcriptPeakQubits τ = CostedBatchProtocol.transcriptPeakQubits τ₀ := by
  induction P with
  | halt out b q =>
      exact ⟨PUnit.unit, rfl, rfl⟩
  | step k hk m hm Λ g o b q next ih =>
      rcases τ with ⟨y, t⟩
      obtain ⟨t₀, hc, hq⟩ := ih y t
      exact ⟨⟨y, t₀⟩, by change k + CostedBatchProtocol.transcriptCopies t = k + CostedBatchProtocol.transcriptCopies t₀; rw [hc],
        by change max q _ = max q _; rw [hq]⟩

private lemma costedLiftBatch_probEvent {d Out : Type} [Fintype d] [DecidableEq d] {B₁ B₂ : ℕ}
    (hle : B₁ ≤ B₂) (P : CostedBatchProtocol d Out B₁)
    (ρ : MState d) (E : Out → Prop) [DecidablePred E] :
    probEvent ((costedLiftBatch hle P).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => E (CostedBatchProtocol.transcriptOut τ)) =
    probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => E (CostedBatchProtocol.transcriptOut τ)) := by
  induction P with
  | halt out b q => rfl
  | step k hk m hm Λ g o b q next ih =>
      unfold probEvent
      rw [Finset.sum_filter, Finset.sum_filter]
      change ∑ x : Σ y : Fin m, (costedLiftBatch hle (next y)).Transcript, _ =
        ∑ x : Σ y : Fin m, (next y).Transcript, _
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hstep : ∀ (α : Type) [Fintype α] (w : ℝ) (f : α → ℝ) (p : α → Prop) [DecidablePred p],
          ∑ a : α, (if p a then w * f a else 0) = w * ∑ a : α, (if p a then f a else 0) := by
        intro α _ w f p _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      change ∑ a, (if E (CostedBatchProtocol.transcriptOut a) then
          (Λ.measure (ρ ⊗ᴹ^ k) y : ℝ) *
            ((costedLiftBatch hle (next y)).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ) a : ℝ) else 0) =
        ∑ a, (if E (CostedBatchProtocol.transcriptOut a) then
          (Λ.measure (ρ ⊗ᴹ^ k) y : ℝ) *
            ((next y).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ) a : ℝ) else 0)
      rw [hstep, hstep]
      congr 1
      have hi := ih y
      unfold probEvent at hi
      rwa [Finset.sum_filter, Finset.sum_filter] at hi

/-! ## Section 1: Four-Branch Dyadic Rounding, Path Propagation, and Uniform Step Draws -/

section FinitePrecision4Branch

/-- Exact `b_coin`-bit dyadic probability distribution rounding any 4 nonnegative weights
    `w : Fin 4 → ℝ` with positive sum `S = ∑ d, w d > 0`. Every branch probability is an exact
    multiple of `2^{-b_coin}` with `|q d - w d / S| ≤ 3 / 2^{b_coin}` and ZERO equality-to-zero test! -/
def dyadicRound4Dist (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d) (hS : 0 < ∑ d : Fin 4, w d)
    (b_coin : ℕ) : ProbDistribution (Fin 4) :=
  let N : ℕ := 2 ^ b_coin
  let S : ℝ := ∑ d : Fin 4, w d
  let k0 : ℕ := Nat.floor ((w 0 / S) * (N : ℝ))
  let k1 : ℕ := Nat.floor ((w 1 / S) * (N : ℝ))
  let k2 : ℕ := Nat.floor ((w 2 / S) * (N : ℝ))
  have hsum_le : k0 + k1 + k2 ≤ N := by
    have hR : (k0 : ℝ) + (k1 : ℝ) + (k2 : ℝ) ≤ (N : ℝ) := by
      have h0 : (k0 : ℝ) ≤ (w 0 / S) * (N : ℝ) :=
        Nat.floor_le (mul_nonneg (div_nonneg (hw 0) hS.le) (Nat.cast_nonneg N))
      have h1 : (k1 : ℝ) ≤ (w 1 / S) * (N : ℝ) :=
        Nat.floor_le (mul_nonneg (div_nonneg (hw 1) hS.le) (Nat.cast_nonneg N))
      have h2 : (k2 : ℝ) ≤ (w 2 / S) * (N : ℝ) :=
        Nat.floor_le (mul_nonneg (div_nonneg (hw 2) hS.le) (Nat.cast_nonneg N))
      have hS_eq : S = w 0 + w 1 + w 2 + w 3 := by
        dsimp only [S]; rw [Fin.sum_univ_four]
      have h3 : 0 ≤ w 3 := hw 3
      have hfrac : (w 0 + w 1 + w 2) / S ≤ 1 := by
        rw [div_le_one hS]; linarith [hS_eq, h3]
      calc (k0 : ℝ) + (k1 : ℝ) + (k2 : ℝ)
          ≤ (w 0 / S) * (N : ℝ) + (w 1 / S) * (N : ℝ) + (w 2 / S) * (N : ℝ) := by linarith
        _ = ((w 0 + w 1 + w 2) / S) * (N : ℝ) := by ring
        _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg N)
        _ = (N : ℝ) := one_mul _
    exact_mod_cast hR
  let k : Fin 4 → ℕ := ![k0, k1, k2, N - (k0 + k1 + k2)]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos b_coin)
  ProbDistribution.mk' (fun d => (k d : ℝ) / (N : ℝ))
    (fun d => by positivity)
    (by
      rw [Fin.sum_univ_four]
      simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcast : ((N - (k0 + k1 + k2) : ℕ) : ℝ) = (N : ℝ) - ((k0 : ℝ) + (k1 : ℝ) + (k2 : ℝ)) := by
        rw [Nat.cast_sub hsum_le]; push_cast; ring
      rw [hcast]
      field_simp [hNpos.ne']
      ring)

lemma dyadicRound4Dist_err_le (w : Fin 4 → ℝ) (hw : ∀ d, 0 ≤ w d) (hS : 0 < ∑ d : Fin 4, w d)
    (b_coin : ℕ) (d : Fin 4) :
    |(dyadicRound4Dist w hw hS b_coin d : ℝ) - w d / (∑ i : Fin 4, w i)| ≤
      (if d.val < 3 then (1 : ℝ) else 3) / ((2 ^ b_coin : ℕ) : ℝ) := by
  set N : ℕ := 2 ^ b_coin
  set S : ℝ := ∑ i : Fin 4, w i
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos b_coin)
  have hfl : ∀ i : Fin 4,
      (w i / S) - 1 / (N : ℝ) < (Nat.floor ((w i / S) * (N : ℝ)) : ℝ) / (N : ℝ) ∧
      (Nat.floor ((w i / S) * (N : ℝ)) : ℝ) / (N : ℝ) ≤ w i / S := fun i => by
    have hnn : 0 ≤ (w i / S) * (N : ℝ) := mul_nonneg (div_nonneg (hw i) hS.le) (Nat.cast_nonneg N)
    have hlo := Nat.sub_one_lt_floor ((w i / S) * (N : ℝ))
    have hhi := Nat.floor_le hnn
    constructor
    · rw [lt_div_iff₀ hNpos]; linarith [show (w i / S - 1 / (N : ℝ)) * (N : ℝ) = (w i / S) * (N : ℝ) - 1 by
        field_simp [hNpos.ne']]
    · rw [div_le_iff₀ hNpos]; exact hhi
  have h0 := hfl 0; have h1 := hfl 1; have h2 := hfl 2
  fin_cases d
  · change |(Nat.floor ((w 0 / S) * (N : ℝ)) : ℝ) / (N : ℝ) - w 0 / S| ≤ 1 / (N : ℝ)
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
  · change |(Nat.floor ((w 1 / S) * (N : ℝ)) : ℝ) / (N : ℝ) - w 1 / S| ≤ 1 / (N : ℝ)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · change |(Nat.floor ((w 2 / S) * (N : ℝ)) : ℝ) / (N : ℝ) - w 2 / S| ≤ 1 / (N : ℝ)
    rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  · have hnorm : ∑ i : Fin 4, (dyadicRound4Dist w hw hS b_coin i : ℝ) = 1 := by
      exact_mod_cast (dyadicRound4Dist w hw hS b_coin).normalized
    have hnormW : ∑ i : Fin 4, w i / S = 1 := by rw [← Finset.sum_div, div_self hS.ne']
    rw [Fin.sum_univ_four] at hnorm hnormW
    have hd3 : (dyadicRound4Dist w hw hS b_coin 3 : ℝ) - w 3 / S =
        (w 0 / S - (dyadicRound4Dist w hw hS b_coin 0 : ℝ)) +
        (w 1 / S - (dyadicRound4Dist w hw hS b_coin 1 : ℝ)) +
        (w 2 / S - (dyadicRound4Dist w hw hS b_coin 2 : ℝ)) := by linarith
    have he0 : (dyadicRound4Dist w hw hS b_coin 0 : ℝ) = (Nat.floor ((w 0 / S) * (N : ℝ)) : ℝ) / (N : ℝ) := rfl
    have he1 : (dyadicRound4Dist w hw hS b_coin 1 : ℝ) = (Nat.floor ((w 1 / S) * (N : ℝ)) : ℝ) / (N : ℝ) := rfl
    have he2 : (dyadicRound4Dist w hw hS b_coin 2 : ℝ) = (Nat.floor ((w 2 / S) * (N : ℝ)) : ℝ) / (N : ℝ) := rfl
    change |(dyadicRound4Dist w hw hS b_coin 3 : ℝ) - w 3 / S| ≤ 3 / (N : ℝ)
    have h3N : 3 * (1 / (N : ℝ)) = 3 / (N : ℝ) := by ring
    have hNnn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    rw [hd3, he0, he1, he2, abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3N, hNnn]

/-- Finite-precision approximation bundle `(c_hat, s_hat, r_hat)` for Pauli path sampling
    with uniform precision `δ_a` satisfying `256 * max 1 M * δ_a ≤ 1`. -/
structure FinitePathApprox {n M : ℕ} (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ)
    (r : Fin M → ℝ) (δ_a : ℝ) where
  c_hat : Fin M → ℝ
  s_hat : Fin M → ℝ
  r_hat : Fin M → ℝ
  hδ_nn : 0 ≤ δ_a
  hδ_small : 256 * ((max 1 M : ℕ) : ℝ) * δ_a ≤ 1
  hc : ∀ ℓ : Fin M, |c_hat ℓ - Real.cos (h * θ ℓ)| ≤ δ_a
  hs : ∀ ℓ : Fin M, |s_hat ℓ - Real.sin (h * θ ℓ)| ≤ δ_a
  hr : ∀ ℓ : Fin M, |r_hat ℓ - r ℓ| ≤ δ_a

/-- Four nonnegative branch weights `w = ![c_+, c_-, (r s)_+, (r s)_-]` with ZERO equality-to-zero test! -/
def finitePathWeights4 {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a) (ℓ : Fin M) : Fin 4 → ℝ :=
  ![max 0 (ap.c_hat ℓ), max 0 (-ap.c_hat ℓ),
    max 0 (ap.r_hat ℓ * ap.s_hat ℓ), max 0 (-(ap.r_hat ℓ * ap.s_hat ℓ))]

/-- Approximate branching normalizing constant `p̂_ℓ = |ĉ_ℓ| + |r̂_ℓ ŝ_ℓ|`. -/
def finitePathPHat {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a) (ℓ : Fin M) : ℝ :=
  |ap.c_hat ℓ| + |ap.r_hat ℓ * ap.s_hat ℓ|

lemma finitePathWeights4_nonneg {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a) (ℓ : Fin M) (d : Fin 4) :
    0 ≤ finitePathWeights4 ap ℓ d := by
  fin_cases d <;> simp [finitePathWeights4]

lemma finitePathWeights4_sum {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a) (ℓ : Fin M) :
    ∑ d : Fin 4, finitePathWeights4 ap ℓ d = finitePathPHat ap ℓ := by
  rw [Fin.sum_univ_four]
  simp only [finitePathWeights4, finitePathPHat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have habs : ∀ x : ℝ, max 0 x + max 0 (-x) = |x| := fun x => by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx, max_eq_left (by linarith), add_zero, abs_of_nonneg hx]
    · rw [max_eq_left hx, max_eq_right (by linarith), zero_add, abs_of_nonpos hx]
  linarith [habs (ap.c_hat ℓ), habs (ap.r_hat ℓ * ap.s_hat ℓ)]

lemma finitePathApprox_bounds {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1) (ℓ : Fin M) :
    δ_a ≤ 1 / 256 ∧
    1 / 2 ≤ ap.r_hat ℓ ∧
    ap.r_hat ℓ ≤ 11 / 4 ∧
    |ap.r_hat ℓ * ap.s_hat ℓ - r ℓ * Real.sin (h * θ ℓ)| ≤ 4 * δ_a ∧
    |finitePathPHat ap ℓ - pauliPathP θ h r ℓ| ≤ 5 * δ_a ∧
    1 / 2 ≤ finitePathPHat ap ℓ ∧
    finitePathPHat ap ℓ ≤ 4 ∧
    finitePathPHat ap ℓ / pauliPathP θ h r ℓ ≤ 1 + 5 * δ_a := by
  have hM1 : (1 : ℝ) ≤ ((max 1 M : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 M
  have hδ256 : δ_a ≤ 1 / 256 := by nlinarith [ap.hδ_nn, ap.hδ_small]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hrl : 1 ≤ r ℓ := hr_lo ℓ
  have hrl_pos : 0 < r ℓ := by linarith
  have hrh : r ℓ ≤ Real.exp 1 := hr_hi ℓ
  have hr_err := abs_le.mp (ap.hr ℓ)
  have hr_lo' : 1 / 2 ≤ ap.r_hat ℓ := by linarith
  have hr_hi' : ap.r_hat ℓ ≤ 11 / 4 := by linarith
  have hs_err := ap.hs ℓ
  have hsin1 : |Real.sin (h * θ ℓ)| ≤ 1 := Real.abs_sin_le_one _
  have hcos1 : |Real.cos (h * θ ℓ)| ≤ 1 := Real.abs_cos_le_one _
  have hrs_err : |ap.r_hat ℓ * ap.s_hat ℓ - r ℓ * Real.sin (h * θ ℓ)| ≤ 4 * δ_a := by
    have hsplit : ap.r_hat ℓ * ap.s_hat ℓ - r ℓ * Real.sin (h * θ ℓ) =
        (ap.r_hat ℓ - r ℓ) * Real.sin (h * θ ℓ) + ap.r_hat ℓ * (ap.s_hat ℓ - Real.sin (h * θ ℓ)) := by ring
    rw [hsplit]
    calc |(ap.r_hat ℓ - r ℓ) * Real.sin (h * θ ℓ) + ap.r_hat ℓ * (ap.s_hat ℓ - Real.sin (h * θ ℓ))|
        ≤ |(ap.r_hat ℓ - r ℓ) * Real.sin (h * θ ℓ)| + |ap.r_hat ℓ * (ap.s_hat ℓ - Real.sin (h * θ ℓ))| :=
          abs_add_le _ _
      _ = |ap.r_hat ℓ - r ℓ| * |Real.sin (h * θ ℓ)| + |ap.r_hat ℓ| * |ap.s_hat ℓ - Real.sin (h * θ ℓ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ δ_a * 1 + (11 / 4) * δ_a := by
          have hrabs : |ap.r_hat ℓ| ≤ 11 / 4 := by rw [abs_of_nonneg (by linarith)]; exact hr_hi'
          exact add_le_add (mul_le_mul (ap.hr ℓ) hsin1 (abs_nonneg _) ap.hδ_nn)
            (mul_le_mul hrabs hs_err (abs_nonneg _) (by norm_num))
      _ ≤ 4 * δ_a := by linarith [ap.hδ_nn]
  have hp_err : |finitePathPHat ap ℓ - pauliPathP θ h r ℓ| ≤ 5 * δ_a := by
    unfold finitePathPHat pauliPathP
    have hr_abs : r ℓ * |Real.sin (h * θ ℓ)| = |r ℓ * Real.sin (h * θ ℓ)| := by
      rw [abs_mul, abs_of_pos hrl_pos]
    rw [hr_abs]
    have hsplit : (|ap.c_hat ℓ| + |ap.r_hat ℓ * ap.s_hat ℓ|) -
        (|Real.cos (h * θ ℓ)| + |r ℓ * Real.sin (h * θ ℓ)|) =
        (|ap.c_hat ℓ| - |Real.cos (h * θ ℓ)|) +
        (|ap.r_hat ℓ * ap.s_hat ℓ| - |r ℓ * Real.sin (h * θ ℓ)|) := by ring
    rw [hsplit]
    calc _ ≤ |(|ap.c_hat ℓ| - |Real.cos (h * θ ℓ)|)| +
          |(|ap.r_hat ℓ * ap.s_hat ℓ| - |r ℓ * Real.sin (h * θ ℓ)|)| := abs_add_le _ _
      _ ≤ |ap.c_hat ℓ - Real.cos (h * θ ℓ)| + |ap.r_hat ℓ * ap.s_hat ℓ - r ℓ * Real.sin (h * θ ℓ)| :=
          add_le_add (abs_abs_sub_abs_le _ _) (abs_abs_sub_abs_le _ _)
      _ ≤ δ_a + 4 * δ_a := add_le_add (ap.hc ℓ) hrs_err
      _ = 5 * δ_a := by ring
  have hp1 : 1 ≤ pauliPathP θ h r ℓ := pauliPathP_ge_one θ h r ℓ hrl
  have hp_hi : pauliPathP θ h r ℓ ≤ 1 + Real.exp 1 := by
    unfold pauliPathP; nlinarith [hcos1, hsin1, hrl, hrh, abs_nonneg (Real.sin (h * θ ℓ))]
  have hp_err' := abs_le.mp hp_err
  have hph_lo : 1 / 2 ≤ finitePathPHat ap ℓ := by linarith
  have hph_hi : finitePathPHat ap ℓ ≤ 4 := by linarith
  have hratio : finitePathPHat ap ℓ / pauliPathP θ h r ℓ ≤ 1 + 5 * δ_a := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hp1, hp_err'.2, ap.hδ_nn]
  exact ⟨hδ256, hr_lo', hr_hi', hrs_err, hp_err, hph_lo, hph_hi, hratio⟩

/-- Single finite-precision 4-branch propagation step (ZERO equality-to-zero test!). -/
def finitePathStep4 {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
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
      dyadicRound4Dist (finitePathWeights4 ap ℓ) (finitePathWeights4_nonneg ap ℓ) hS b_coin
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
def finitePathEval4 {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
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
      finitePathStep4 ap hr_lo hr_hi b_coin ⟨j.val + 1 + k, by omega⟩ (b ⟨k, by omega⟩)
        (finitePathEval4 ap hr_lo hr_hi b_coin j k (by omega) (fun i => b ⟨i.val, by omega⟩))

private lemma exp_33_div_32_lt_three : Real.exp (33 / 32 : ℝ) < 3 := by
  have h1 : (31 / 32 : ℝ) ≤ Real.exp (-(1 / 32 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 32 : ℝ))
    linarith
  have h2 : Real.exp (1 / 32 : ℝ) ≤ 32 / 31 := by
    have hexp_pos : 0 < Real.exp (1 / 32 : ℝ) := Real.exp_pos _
    rw [Real.exp_neg] at h1
    have h3 : (31 / 32 : ℝ) * Real.exp (1 / 32 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      rwa [inv_mul_cancel₀ hexp_pos.ne'] at this
    linarith
  have h3 : Real.exp (33 / 32 : ℝ) = (Real.exp (1 / 32 : ℝ)) ^ (33 : ℕ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h3]
  have h4 : (Real.exp (1 / 32 : ℝ)) ^ (33 : ℕ) ≤ (32 / 31 : ℝ) ^ (33 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 33
  have h5 : (32 / 31 : ℝ) ^ (33 : ℕ) < 3 := by norm_num
  linarith

private lemma finitePathStep4_opNorm_err {n M : ℕ}
    {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ} {r : Fin M → ℝ} {δ_a : ℝ}
    (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (b_coin : ℕ) (ℓ₀ : Fin M) (st : PauliPathState n M)
    (hp_nn : 0 ≤ st.prob) (hw_nn : 0 ≤ st.weight) (hs_pm : st.sign = 1 ∨ st.sign = -1) :
    let G := pauliRotGate (Q ℓ₀) (h * θ ℓ₀)
    ‖(∑ d : Fin 4,
        (((finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d st).prob *
          (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d st).weight *
          (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d st).sign : ℝ) : ℂ) •
          pauliMat (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d st).pauli) -
      G * (((st.prob * st.weight * st.sign : ℝ) : ℂ) • pauliMat st.pauli) * Gᴴ‖ ≤
      st.prob * st.weight * (2 * δ_a + 40 / ((2 ^ b_coin : ℕ) : ℝ)) := by
  intro G
  have hδ_nn : 0 ≤ δ_a := ap.hδ_nn
  have hbd0 := finitePathApprox_bounds ap hr_lo hr_hi ℓ₀
  have hS0 : 0 < ∑ i : Fin 4, finitePathWeights4 ap ℓ₀ i := by
    rw [finitePathWeights4_sum]; linarith [hbd0.2.2.2.2.2.1]
  let q0 : ProbDistribution (Fin 4) :=
    dyadicRound4Dist (finitePathWeights4 ap ℓ₀) (finitePathWeights4_nonneg ap ℓ₀) hS0 b_coin
  rw [Fin.sum_univ_four, Matrix.mul_smul, Matrix.smul_mul]
  unfold finitePathStep4
  by_cases hcomm : pauliSymplectic (Q ℓ₀) st.pauli = 0
  · simp only [hcomm, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 0 by decide, zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
    rw [show G * pauliMat st.pauli * Gᴴ = pauliMat st.pauli from
      pauli_rot_conj_comm (Q ℓ₀) st.pauli (h * θ ℓ₀ / 2) hcomm, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hp_nn hw_nn) (by positivity)
  · simp only [hcomm, ↓reduceIte]
    have hanti : pauliSymplectic (Q ℓ₀) st.pauli = 1 := by
      generalize hz : pauliSymplectic (Q ℓ₀) st.pauli = z at hcomm ⊢
      fin_cases z
      · exact (hcomm rfl).elim
      · rfl
    have hconj := pauli_rot_conj_anticomm (Q ℓ₀) st.pauli (h * θ ℓ₀ / 2) hanti
    have h2a : 2 * (h * θ ℓ₀ / 2) = h * θ ℓ₀ := by ring
    rw [h2a, (pauliAntiSign_spec hanti).2] at hconj
    change ‖(((st.prob * (q0 0 : ℝ) * (st.weight * finitePathPHat ap ℓ₀) * st.sign : ℝ) : ℂ) • pauliMat st.pauli +
        ((st.prob * (q0 1 : ℝ) * (st.weight * finitePathPHat ap ℓ₀) * (-st.sign) : ℝ) : ℂ) • pauliMat st.pauli +
        ((st.prob * (q0 2 : ℝ) * (st.weight * (finitePathPHat ap ℓ₀ / ap.r_hat ℓ₀)) *
          (st.sign * pauliAntiSign (Q ℓ₀) st.pauli) : ℝ) : ℂ) • pauliMat (pauliMul (Q ℓ₀) st.pauli) +
        ((st.prob * (q0 3 : ℝ) * (st.weight * (finitePathPHat ap ℓ₀ / ap.r_hat ℓ₀)) *
          (-(st.sign * pauliAntiSign (Q ℓ₀) st.pauli)) : ℝ) : ℂ) • pauliMat (pauliMul (Q ℓ₀) st.pauli)) -
      ((st.prob * st.weight * st.sign : ℝ) : ℂ) • (G * pauliMat st.pauli * Gᴴ)‖ ≤ _
    have hGeq : G * pauliMat st.pauli * Gᴴ =
        (Real.cos (h * θ ℓ₀) : ℂ) • pauliMat st.pauli +
        ((Real.sin (h * θ ℓ₀) * pauliAntiSign (Q ℓ₀) st.pauli : ℝ) : ℂ) • pauliMat (pauliMul (Q ℓ₀) st.pauli) := by
      change unitaryEvol (pauliHerm (Q ℓ₀)) (h * θ ℓ₀ / 2) * pauliMat st.pauli *
        (unitaryEvol (pauliHerm (Q ℓ₀)) (h * θ ℓ₀ / 2))ᴴ = _
      rw [hconj, smul_smul]; congr 2; push_cast; ring
    rw [hGeq]
    set α_c : ℝ := ((q0 0 : ℝ) - (q0 1 : ℝ)) * finitePathPHat ap ℓ₀ - Real.cos (h * θ ℓ₀)
    set α_s : ℝ := ((q0 2 : ℝ) - (q0 3 : ℝ)) * (finitePathPHat ap ℓ₀ / ap.r_hat ℓ₀) - Real.sin (h * θ ℓ₀)
    have hcomb :
        (((st.prob * (q0 0 : ℝ) * (st.weight * finitePathPHat ap ℓ₀) * st.sign : ℝ) : ℂ) • pauliMat st.pauli +
          ((st.prob * (q0 1 : ℝ) * (st.weight * finitePathPHat ap ℓ₀) * (-st.sign) : ℝ) : ℂ) • pauliMat st.pauli +
          ((st.prob * (q0 2 : ℝ) * (st.weight * (finitePathPHat ap ℓ₀ / ap.r_hat ℓ₀)) *
            (st.sign * pauliAntiSign (Q ℓ₀) st.pauli) : ℝ) : ℂ) • pauliMat (pauliMul (Q ℓ₀) st.pauli) +
          ((st.prob * (q0 3 : ℝ) * (st.weight * (finitePathPHat ap ℓ₀ / ap.r_hat ℓ₀)) *
            (-(st.sign * pauliAntiSign (Q ℓ₀) st.pauli)) : ℝ) : ℂ) • pauliMat (pauliMul (Q ℓ₀) st.pauli)) -
        ((st.prob * st.weight * st.sign : ℝ) : ℂ) •
          ((Real.cos (h * θ ℓ₀) : ℂ) • pauliMat st.pauli +
            ((Real.sin (h * θ ℓ₀) * pauliAntiSign (Q ℓ₀) st.pauli : ℝ) : ℂ) • pauliMat (pauliMul (Q ℓ₀) st.pauli)) =
        ((st.prob * st.weight * st.sign * α_c : ℝ) : ℂ) • pauliMat st.pauli +
        ((st.prob * st.weight * st.sign * pauliAntiSign (Q ℓ₀) st.pauli * α_s : ℝ) : ℂ) •
          pauliMat (pauliMul (Q ℓ₀) st.pauli) := by
      ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, α_c, α_s]
      push_cast; ring
    rw [hcomb]
    have hS_eq : ∑ i : Fin 4, finitePathWeights4 ap ℓ₀ i = finitePathPHat ap ℓ₀ :=
      finitePathWeights4_sum ap ℓ₀
    have hph_pos : 0 < finitePathPHat ap ℓ₀ := by linarith [hbd0.2.2.2.2.2.1]
    have hrh_pos : 0 < ap.r_hat ℓ₀ := by linarith [hbd0.2.1]
    have hsub_id : ∀ x : ℝ, max 0 x - max 0 (-x) = x := fun x => by
      rcases le_total 0 x with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith), sub_zero]
      · rw [max_eq_left hx, max_eq_right (by linarith), zero_sub, neg_neg]
    have hq0_err : |(q0 0 : ℝ) - finitePathWeights4 ap ℓ₀ 0 / finitePathPHat ap ℓ₀| ≤
        1 / ((2 ^ b_coin : ℕ) : ℝ) := by
      have h' := dyadicRound4Dist_err_le (finitePathWeights4 ap ℓ₀) (finitePathWeights4_nonneg ap ℓ₀) hS0 b_coin 0
      rw [hS_eq] at h'; simpa [q0] using h'
    have hq1_err : |(q0 1 : ℝ) - finitePathWeights4 ap ℓ₀ 1 / finitePathPHat ap ℓ₀| ≤
        1 / ((2 ^ b_coin : ℕ) : ℝ) := by
      have h' := dyadicRound4Dist_err_le (finitePathWeights4 ap ℓ₀) (finitePathWeights4_nonneg ap ℓ₀) hS0 b_coin 1
      rw [hS_eq] at h'; simpa [q0] using h'
    have hq2_err : |(q0 2 : ℝ) - finitePathWeights4 ap ℓ₀ 2 / finitePathPHat ap ℓ₀| ≤
        1 / ((2 ^ b_coin : ℕ) : ℝ) := by
      have h' := dyadicRound4Dist_err_le (finitePathWeights4 ap ℓ₀) (finitePathWeights4_nonneg ap ℓ₀) hS0 b_coin 2
      rw [hS_eq] at h'; simpa [q0] using h'
    have hq3_err : |(q0 3 : ℝ) - finitePathWeights4 ap ℓ₀ 3 / finitePathPHat ap ℓ₀| ≤
        3 / ((2 ^ b_coin : ℕ) : ℝ) := by
      have h' := dyadicRound4Dist_err_le (finitePathWeights4 ap ℓ₀) (finitePathWeights4_nonneg ap ℓ₀) hS0 b_coin 3
      rw [hS_eq] at h'; simpa [q0] using h'
    have h2N : 1 / ((2 ^ b_coin : ℕ) : ℝ) + 1 / ((2 ^ b_coin : ℕ) : ℝ) = 2 / ((2 ^ b_coin : ℕ) : ℝ) := by ring
    have h4N : 1 / ((2 ^ b_coin : ℕ) : ℝ) + 3 / ((2 ^ b_coin : ℕ) : ℝ) = 4 / ((2 ^ b_coin : ℕ) : ℝ) := by ring
    have h40N : 8 / ((2 ^ b_coin : ℕ) : ℝ) + 32 / ((2 ^ b_coin : ℕ) : ℝ) = 40 / ((2 ^ b_coin : ℕ) : ℝ) := by ring
    have hαc : |α_c| ≤ δ_a + 8 / ((2 ^ b_coin : ℕ) : ℝ) := by
      have hsp : α_c = (((q0 0 : ℝ) - finitePathWeights4 ap ℓ₀ 0 / finitePathPHat ap ℓ₀) -
          ((q0 1 : ℝ) - finitePathWeights4 ap ℓ₀ 1 / finitePathPHat ap ℓ₀)) * finitePathPHat ap ℓ₀ +
          (ap.c_hat ℓ₀ - Real.cos (h * θ ℓ₀)) := by
        have hdiff : finitePathWeights4 ap ℓ₀ 0 - finitePathWeights4 ap ℓ₀ 1 = ap.c_hat ℓ₀ := by
          simpa [finitePathWeights4] using hsub_id (ap.c_hat ℓ₀)
        dsimp only [α_c]; field_simp [hph_pos.ne']; linarith
      rw [hsp]
      have h1' : |((q0 0 : ℝ) - finitePathWeights4 ap ℓ₀ 0 / finitePathPHat ap ℓ₀) -
          ((q0 1 : ℝ) - finitePathWeights4 ap ℓ₀ 1 / finitePathPHat ap ℓ₀)| ≤
          2 / ((2 ^ b_coin : ℕ) : ℝ) := by
        have := abs_sub ((q0 0 : ℝ) - finitePathWeights4 ap ℓ₀ 0 / finitePathPHat ap ℓ₀)
          ((q0 1 : ℝ) - finitePathWeights4 ap ℓ₀ 1 / finitePathPHat ap ℓ₀)
        linarith [hq0_err, hq1_err, h2N]
      calc _ ≤ |(((q0 0 : ℝ) - finitePathWeights4 ap ℓ₀ 0 / finitePathPHat ap ℓ₀) -
              ((q0 1 : ℝ) - finitePathWeights4 ap ℓ₀ 1 / finitePathPHat ap ℓ₀)) * finitePathPHat ap ℓ₀| +
            |ap.c_hat ℓ₀ - Real.cos (h * θ ℓ₀)| := abs_add_le _ _
        _ = |((q0 0 : ℝ) - finitePathWeights4 ap ℓ₀ 0 / finitePathPHat ap ℓ₀) -
              ((q0 1 : ℝ) - finitePathWeights4 ap ℓ₀ 1 / finitePathPHat ap ℓ₀)| * finitePathPHat ap ℓ₀ +
            |ap.c_hat ℓ₀ - Real.cos (h * θ ℓ₀)| := by rw [abs_mul, abs_of_pos hph_pos]
        _ ≤ (2 / ((2 ^ b_coin : ℕ) : ℝ)) * 4 + δ_a :=
            add_le_add (mul_le_mul h1' hbd0.2.2.2.2.2.2.1 hph_pos.le (by positivity)) (ap.hc ℓ₀)
        _ = δ_a + 8 / ((2 ^ b_coin : ℕ) : ℝ) := by ring
    have hαs : |α_s| ≤ δ_a + 32 / ((2 ^ b_coin : ℕ) : ℝ) := by
      have hsp : α_s = (((q0 2 : ℝ) - finitePathWeights4 ap ℓ₀ 2 / finitePathPHat ap ℓ₀) -
          ((q0 3 : ℝ) - finitePathWeights4 ap ℓ₀ 3 / finitePathPHat ap ℓ₀)) *
            (finitePathPHat ap ℓ₀ / ap.r_hat ℓ₀) +
          (ap.s_hat ℓ₀ - Real.sin (h * θ ℓ₀)) := by
        have hdiff : finitePathWeights4 ap ℓ₀ 2 - finitePathWeights4 ap ℓ₀ 3 = ap.r_hat ℓ₀ * ap.s_hat ℓ₀ := by
          simpa [finitePathWeights4] using hsub_id (ap.r_hat ℓ₀ * ap.s_hat ℓ₀)
        dsimp only [α_s]; field_simp [hph_pos.ne', hrh_pos.ne']; linarith
      rw [hsp]
      have h1' : |((q0 2 : ℝ) - finitePathWeights4 ap ℓ₀ 2 / finitePathPHat ap ℓ₀) -
          ((q0 3 : ℝ) - finitePathWeights4 ap ℓ₀ 3 / finitePathPHat ap ℓ₀)| ≤
          4 / ((2 ^ b_coin : ℕ) : ℝ) := by
        have := abs_sub ((q0 2 : ℝ) - finitePathWeights4 ap ℓ₀ 2 / finitePathPHat ap ℓ₀)
          ((q0 3 : ℝ) - finitePathWeights4 ap ℓ₀ 3 / finitePathPHat ap ℓ₀)
        linarith [hq2_err, hq3_err, h4N]
      have hrat8 : finitePathPHat ap ℓ₀ / ap.r_hat ℓ₀ ≤ 8 := by
        rw [div_le_iff₀ hrh_pos]; linarith [hbd0.2.1, hbd0.2.2.2.2.2.2.1]
      calc _ ≤ |(((q0 2 : ℝ) - finitePathWeights4 ap ℓ₀ 2 / finitePathPHat ap ℓ₀) -
              ((q0 3 : ℝ) - finitePathWeights4 ap ℓ₀ 3 / finitePathPHat ap ℓ₀)) *
              (finitePathPHat ap ℓ₀ / ap.r_hat ℓ₀)| +
            |ap.s_hat ℓ₀ - Real.sin (h * θ ℓ₀)| := abs_add_le _ _
        _ = |((q0 2 : ℝ) - finitePathWeights4 ap ℓ₀ 2 / finitePathPHat ap ℓ₀) -
              ((q0 3 : ℝ) - finitePathWeights4 ap ℓ₀ 3 / finitePathPHat ap ℓ₀)| *
              (finitePathPHat ap ℓ₀ / ap.r_hat ℓ₀) +
            |ap.s_hat ℓ₀ - Real.sin (h * θ ℓ₀)| := by rw [abs_mul, abs_of_pos (div_pos hph_pos hrh_pos)]
        _ ≤ (4 / ((2 ^ b_coin : ℕ) : ℝ)) * 8 + δ_a :=
            add_le_add (mul_le_mul h1' hrat8 (div_pos hph_pos hrh_pos).le (by positivity)) (ap.hs ℓ₀)
        _ = δ_a + 32 / ((2 ^ b_coin : ℕ) : ℝ) := by ring
    have hst_sgn : |st.sign| = 1 := by rcases hs_pm with h' | h' <;> rw [h'] <;> norm_num
    have ha_sgn : |pauliAntiSign (Q ℓ₀) st.pauli| = 1 := by
      rcases (pauliAntiSign_spec hanti).1 with h' | h' <;> rw [h'] <;> norm_num
    have hP1 : ‖pauliMat st.pauli‖ ≤ 1 := l2_opNorm_unitary_le_one_core (pauliMat_unitary _)
    have hP2 : ‖pauliMat (pauliMul (Q ℓ₀) st.pauli)‖ ≤ 1 := l2_opNorm_unitary_le_one_core (pauliMat_unitary _)
    calc ‖((st.prob * st.weight * st.sign * α_c : ℝ) : ℂ) • pauliMat st.pauli +
            ((st.prob * st.weight * st.sign * pauliAntiSign (Q ℓ₀) st.pauli * α_s : ℝ) : ℂ) •
              pauliMat (pauliMul (Q ℓ₀) st.pauli)‖
        ≤ ‖((st.prob * st.weight * st.sign * α_c : ℝ) : ℂ) • pauliMat st.pauli‖ +
          ‖((st.prob * st.weight * st.sign * pauliAntiSign (Q ℓ₀) st.pauli * α_s : ℝ) : ℂ) •
            pauliMat (pauliMul (Q ℓ₀) st.pauli)‖ := norm_add_le _ _
      _ ≤ st.prob * st.weight * |α_c| + st.prob * st.weight * |α_s| := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg hp_nn, abs_of_nonneg hw_nn, hst_sgn, ha_sgn]
          have h1' : st.prob * st.weight * 1 * |α_c| * ‖pauliMat st.pauli‖ ≤ st.prob * st.weight * |α_c| := by
            calc _ ≤ st.prob * st.weight * 1 * |α_c| * 1 :=
                  mul_le_mul_of_nonneg_left hP1
                    (mul_nonneg (mul_nonneg (mul_nonneg hp_nn hw_nn) zero_le_one) (abs_nonneg _))
              _ = st.prob * st.weight * |α_c| := by ring
          have h2' : st.prob * st.weight * 1 * 1 * |α_s| * ‖pauliMat (pauliMul (Q ℓ₀) st.pauli)‖ ≤
              st.prob * st.weight * |α_s| := by
            calc _ ≤ st.prob * st.weight * 1 * 1 * |α_s| * 1 :=
                  mul_le_mul_of_nonneg_left hP2
                    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp_nn hw_nn) zero_le_one) zero_le_one) (abs_nonneg _))
              _ = st.prob * st.weight * |α_s| := by ring
          linarith
      _ = st.prob * st.weight * (|α_c| + |α_s|) := by ring
      _ ≤ st.prob * st.weight * (2 * δ_a + 40 / ((2 ^ b_coin : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [hαc, hαs, h40N]) (mul_nonneg hp_nn hw_nn)

private lemma finitePathEval4_core_invariants {n M : ℕ}
    {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ} {r : Fin M → ℝ} {δ_a : ℝ}
    (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (b_coin : ℕ) (j : Fin M) :
    ∀ (k : ℕ) (hk : j.val + 1 + k ≤ M),
      let ev := finitePathEval4 ap hr_lo hr_hi b_coin j k hk
      let W := pauliRotProd Q θ h (j.val + 1) k
      (∀ b, 0 ≤ (ev b).prob) ∧
      (∑ b : Fin k → Fin 4, (ev b).prob = 1) ∧
      (∀ b, (ev b).sign = 1 ∨ (ev b).sign = -1) ∧
      (∀ b, 0 ≤ (ev b).weight ∧ (ev b).weight < 3) ∧
      (∀ b,
        (ev b).weight = (∏ ℓ ∈ (ev b).unskipped, finitePathPHat ap ℓ) / (∏ i ∈ (ev b).sineSet, ap.r_hat i) ∧
        (∀ i ∈ (ev b).sineSet, j.val < i.val ∧ i.val < j.val + 1 + k) ∧
        (∀ ℓ ∈ (ev b).unskipped, j.val < ℓ.val ∧ ℓ.val < j.val + 1 + k) ∧
        pauliToSympVec (ev b).pauli = ∑ i ∈ insert j (ev b).sineSet, pauliToSympVec (Q i) ∧
        (∀ ℓ ∈ (ev b).unskipped, ∃ i ∈ insert j (ev b).sineSet, ℓ ∈ pauliPathSucc Q i)) ∧
      ‖(∑ b : Fin k → Fin 4,
          (((ev b).prob * (ev b).weight * (ev b).sign : ℝ) : ℂ) • pauliMat (ev b).pauli) -
        W * pauliMat (Q j) * Wᴴ‖ ≤
          (k : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) := by
  have hδ_nn : 0 ≤ δ_a := ap.hδ_nn
  intro k
  induction k with
  | zero =>
      intro hk ev W
      have hW1 : W = 1 := by simp [W, pauliRotProd]
      refine ⟨fun _ => zero_le_one, by simp [ev, finitePathEval4], fun _ => Or.inl rfl,
        fun _ => ⟨zero_le_one, by norm_num [ev, finitePathEval4]⟩,
        fun _ => ⟨by simp [ev, finitePathEval4], by simp [ev, finitePathEval4],
          by simp [ev, finitePathEval4], by simp [ev, finitePathEval4], by simp [ev, finitePathEval4]⟩, ?_⟩
      rw [hW1, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
      have hsum1 : (∑ b : Fin 0 → Fin 4,
          (((ev b).prob * (ev b).weight * (ev b).sign : ℝ) : ℂ) • pauliMat (ev b).pauli) =
          pauliMat (Q j) := by
        rw [Fintype.sum_unique]; simp [ev, finitePathEval4]
      rw [hsum1, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | succ k ih =>
      intro hk ev W
      have hk' : j.val + 1 + k ≤ M := by omega
      obtain ⟨hprob_nn, hprob_sum, hsign, hwt_bd, hstruct, hnorm_ih⟩ := ih hk'
      let ℓ₀ : Fin M := ⟨j.val + 1 + k, by omega⟩
      let ev' := finitePathEval4 ap hr_lo hr_hi b_coin j k hk'
      let W' := pauliRotProd Q θ h (j.val + 1) k
      let eSplit : ((Fin k → Fin 4) × Fin 4) ≃ (Fin (k + 1) → Fin 4) :=
        { toFun := fun p i => if hi : i.val < k then p.1 ⟨i.val, hi⟩ else p.2
          invFun := fun b => (fun i => b ⟨i.val, by omega⟩, b ⟨k, by omega⟩)
          left_inv := fun ⟨f, c⟩ => Prod.ext (funext fun i => by simp [i.isLt]) (by simp)
          right_inv := fun b => funext fun i => by
            by_cases hi : i.val < k
            · simp [hi]
            · have hi_eq : i.val = k := by have := i.isLt; omega
              have heq : i = ⟨k, by omega⟩ := Fin.ext hi_eq
              rw [heq]; simp }
      have heval_split : ∀ (b : Fin k → Fin 4) (d : Fin 4),
          ev (eSplit (b, d)) = finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b) := fun b d => by
        change finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ (eSplit (b, d) ⟨k, by omega⟩)
          (finitePathEval4 ap hr_lo hr_hi b_coin j k hk' (fun i => eSplit (b, d) ⟨i.val, by omega⟩)) = _
        have hlast : eSplit (b, d) ⟨k, by omega⟩ = d := by simp [eSplit]
        have hinit : (fun i : Fin k => eSplit (b, d) ⟨i.val, by omega⟩) = b :=
          funext fun i => by simp [eSplit, i.isLt]
        rw [hlast, hinit]
      have hbd0 := finitePathApprox_bounds ap hr_lo hr_hi ℓ₀
      have hS0 : 0 < ∑ i : Fin 4, finitePathWeights4 ap ℓ₀ i := by
        rw [finitePathWeights4_sum]; linarith [hbd0.2.2.2.2.2.1]
      let q0 : ProbDistribution (Fin 4) :=
        dyadicRound4Dist (finitePathWeights4 ap ℓ₀) (finitePathWeights4_nonneg ap ℓ₀) hS0 b_coin
      -- 1. Nonnegativity of `prob`
      have h1 : ∀ b, 0 ≤ (ev b).prob := fun b => by
        have hp := hprob_nn (fun i => b ⟨i.val, by omega⟩)
        change 0 ≤ (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ (b ⟨k, by omega⟩) _).prob
        unfold finitePathStep4
        split_ifs
        · exact hp
        · exact le_rfl
        · generalize hd : b ⟨k, by omega⟩ = d
          fin_cases d <;> exact mul_nonneg hp (prob_nonneg _ _)
      -- 2. Sum of `prob` = 1
      have h2 : ∑ b : Fin (k + 1) → Fin 4, (ev b).prob = 1 := by
        rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
        simp_rw [heval_split]
        have hstep : ∀ b : Fin k → Fin 4,
            ∑ d : Fin 4, (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).prob = (ev' b).prob := fun b => by
          rw [Fin.sum_univ_four]
          unfold finitePathStep4
          by_cases hcomm : pauliSymplectic (Q ℓ₀) (ev' b).pauli = 0
          · simp [hcomm]
          · simp only [hcomm, ↓reduceIte]
            have hnorm : (q0 0 : ℝ) + (q0 1 : ℝ) + (q0 2 : ℝ) + (q0 3 : ℝ) = 1 := by
              have h := (show ∑ d : Fin 4, (q0 d : ℝ) = 1 from by exact_mod_cast q0.normalized)
              rwa [Fin.sum_univ_four] at h
            have heq : (ev' b).prob * (q0 0 : ℝ) + (ev' b).prob * (q0 1 : ℝ) +
                (ev' b).prob * (q0 2 : ℝ) + (ev' b).prob * (q0 3 : ℝ) =
                (ev' b).prob * ((q0 0 : ℝ) + (q0 1 : ℝ) + (q0 2 : ℝ) + (q0 3 : ℝ)) := by ring
            change (ev' b).prob * (q0 0 : ℝ) + (ev' b).prob * (q0 1 : ℝ) +
                (ev' b).prob * (q0 2 : ℝ) + (ev' b).prob * (q0 3 : ℝ) = (ev' b).prob
            rw [heq, hnorm, mul_one]
        simp_rw [hstep]; exact hprob_sum
      -- 3. `sign ∈ {1, -1}`
      have h3 : ∀ b, (ev b).sign = 1 ∨ (ev b).sign = -1 := fun b => by
        set b' : Fin k → Fin 4 := fun i => b ⟨i.val, by omega⟩
        have hs := hsign b'
        change (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ (b ⟨k, by omega⟩) (ev' b')).sign = 1 ∨
          (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ (b ⟨k, by omega⟩) (ev' b')).sign = -1
        unfold finitePathStep4
        by_cases hcomm : pauliSymplectic (Q ℓ₀) (ev' b').pauli = 0
        · simpa [hcomm] using hs
        · simp only [hcomm, ↓reduceIte]
          have hanti : pauliSymplectic (Q ℓ₀) (ev' b').pauli = 1 := by
            generalize hz : pauliSymplectic (Q ℓ₀) (ev' b').pauli = z at hcomm ⊢
            fin_cases z
            · exact (hcomm rfl).elim
            · rfl
          have has := (pauliAntiSign_spec hanti).1
          dsimp only [ev'] at hs has ⊢
          generalize hd : b ⟨k, by omega⟩ = d
          fin_cases d
          · rcases hs with h1' | h1' <;> simp [h1']
          · rcases hs with h1' | h1' <;> simp [h1']
          · rcases hs with h1' | h1' <;> rcases has with h2' | h2'
            · left; change _ * _ = 1; rw [h1', h2']; norm_num
            · right; change _ * _ = -1; rw [h1', h2']; norm_num
            · right; change _ * _ = -1; rw [h1', h2']; norm_num
            · left; change _ * _ = 1; rw [h1', h2']; norm_num
          · rcases hs with h1' | h1' <;> rcases has with h2' | h2'
            · right; change -(_ * _) = -1; rw [h1', h2']; norm_num
            · left; change -(_ * _) = 1; rw [h1', h2']; norm_num
            · left; change -(_ * _) = 1; rw [h1', h2']; norm_num
            · right; change -(_ * _) = -1; rw [h1', h2']; norm_num
      -- 5. Structural invariants (weight formula, sineSet/unskipped bounds, sympVec, anticommuting witness)
      have h5 : ∀ b : Fin (k + 1) → Fin 4,
          (ev b).weight = (∏ ℓ ∈ (ev b).unskipped, finitePathPHat ap ℓ) / (∏ i ∈ (ev b).sineSet, ap.r_hat i) ∧
          (∀ i ∈ (ev b).sineSet, j.val < i.val ∧ i.val < j.val + 1 + (k + 1)) ∧
          (∀ ℓ ∈ (ev b).unskipped, j.val < ℓ.val ∧ ℓ.val < j.val + 1 + (k + 1)) ∧
          pauliToSympVec (ev b).pauli = ∑ i ∈ insert j (ev b).sineSet, pauliToSympVec (Q i) ∧
          (∀ ℓ ∈ (ev b).unskipped, ∃ i ∈ insert j (ev b).sineSet, ℓ ∈ pauliPathSucc Q i) := by
        intro b
        set b' : Fin k → Fin 4 := fun i => b ⟨i.val, by omega⟩
        set st := ev' b'
        obtain ⟨hwt_p, hsine_p, hunsk_p, hvec_p, hsucc_p⟩ := hstruct b'
        have hnot_sine : ℓ₀ ∉ st.sineSet := fun hm => by have := (hsine_p ℓ₀ hm).2; dsimp [ℓ₀] at this; omega
        have hnot_unsk : ℓ₀ ∉ st.unskipped := fun hm => by have := (hunsk_p ℓ₀ hm).2; dsimp [ℓ₀] at this; omega
        have hnot_ins : ℓ₀ ∉ insert j st.sineSet := by
          simp only [Finset.mem_insert, not_or]; refine ⟨fun he => ?_, hnot_sine⟩
          have := congrArg Fin.val he; dsimp [ℓ₀] at this; omega
        change (let st1 := finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ (b ⟨k, by omega⟩) st;
          st1.weight = (∏ ℓ ∈ st1.unskipped, finitePathPHat ap ℓ) / (∏ i ∈ st1.sineSet, ap.r_hat i) ∧
          (∀ i ∈ st1.sineSet, j.val < i.val ∧ i.val < j.val + 1 + (k + 1)) ∧
          (∀ ℓ ∈ st1.unskipped, j.val < ℓ.val ∧ ℓ.val < j.val + 1 + (k + 1)) ∧
          pauliToSympVec st1.pauli = ∑ i ∈ insert j st1.sineSet, pauliToSympVec (Q i) ∧
          (∀ ℓ ∈ st1.unskipped, ∃ i ∈ insert j st1.sineSet, ℓ ∈ pauliPathSucc Q i))
        dsimp only
        unfold finitePathStep4
        by_cases hcomm : pauliSymplectic (Q ℓ₀) st.pauli = 0
        · simp only [hcomm, ↓reduceIte]
          exact ⟨hwt_p, fun i hi => ⟨(hsine_p i hi).1, by have := (hsine_p i hi).2; omega⟩,
            fun ℓ hℓ => ⟨(hunsk_p ℓ hℓ).1, by have := (hunsk_p ℓ hℓ).2; omega⟩, hvec_p, hsucc_p⟩
        · simp only [hcomm, ↓reduceIte]
          have hanti : pauliSymplectic (Q ℓ₀) st.pauli = 1 := by
            generalize hz : pauliSymplectic (Q ℓ₀) st.pauli = z at hcomm ⊢
            fin_cases z
            · exact (hcomm rfl).elim
            · rfl
          have hex_succ : ∃ i ∈ insert j st.sineSet, ℓ₀ ∈ pauliPathSucc Q i := by
            have hsymp_sum : pauliSymplectic (Q ℓ₀) st.pauli =
                ∑ i ∈ insert j st.sineSet, pauliSymplectic (Q ℓ₀) (Q i) :=
              pauliSymplectic_of_sympVec_sum (insert j st.sineSet) (Q ℓ₀) Q st.pauli hvec_p
            rw [hanti] at hsymp_sum
            by_contra hall; push Not at hall
            have hzero : ∀ i ∈ insert j st.sineSet, pauliSymplectic (Q ℓ₀) (Q i) = 0 := by
              intro i hi
              have hi_lt : i.val < ℓ₀.val := by
                rcases Finset.mem_insert.mp hi with rfl | his
                · dsimp [ℓ₀]; omega
                · have := (hsine_p i his).2; dsimp [ℓ₀]; omega
              have hne1 : pauliSymplectic (Q ℓ₀) (Q i) ≠ 1 := fun h1' =>
                hall i hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt, h1'⟩)
              generalize hz : pauliSymplectic (Q ℓ₀) (Q i) = z at hne1 ⊢
              fin_cases z
              · rfl
              · exact (hne1 rfl).elim
            rw [Finset.sum_eq_zero hzero] at hsymp_sum
            exact one_ne_zero hsymp_sum
          have hwt_st : st.weight = (∏ ℓ ∈ st.unskipped, finitePathPHat ap ℓ) / (∏ i ∈ st.sineSet, ap.r_hat i) := hwt_p
          have hrh_pos : 0 < ap.r_hat ℓ₀ := by linarith [hbd0.2.1]
          have hprod_rh_pos : 0 < ∏ i ∈ st.sineSet, ap.r_hat i :=
            Finset.prod_pos fun i _ => by linarith [(finitePathApprox_bounds ap hr_lo hr_hi i).2.1]
          generalize hd : b ⟨k, by omega⟩ = d
          fin_cases d
          · -- d = 0 (`+cos`)
            refine ⟨?_, ?_, ?_, hvec_p, ?_⟩
            · change st.weight * finitePathPHat ap ℓ₀ =
                (∏ ℓ ∈ insert ℓ₀ st.unskipped, finitePathPHat ap ℓ) / (∏ i ∈ st.sineSet, ap.r_hat i)
              rw [hwt_st, Finset.prod_insert hnot_unsk]; ring
            · intro i hi; exact ⟨(hsine_p i hi).1, by have := (hsine_p i hi).2; omega⟩
            · intro ℓ hℓ; rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
              · dsimp [ℓ₀]; omega
              · exact ⟨(hunsk_p ℓ hℓ').1, by have := (hunsk_p ℓ hℓ').2; omega⟩
            · intro ℓ hℓ; rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
              · exact hex_succ
              · exact hsucc_p ℓ hℓ'
          · -- d = 1 (`-cos`)
            refine ⟨?_, ?_, ?_, hvec_p, ?_⟩
            · change st.weight * finitePathPHat ap ℓ₀ =
                (∏ ℓ ∈ insert ℓ₀ st.unskipped, finitePathPHat ap ℓ) / (∏ i ∈ st.sineSet, ap.r_hat i)
              rw [hwt_st, Finset.prod_insert hnot_unsk]; ring
            · intro i hi; exact ⟨(hsine_p i hi).1, by have := (hsine_p i hi).2; omega⟩
            · intro ℓ hℓ; rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
              · dsimp [ℓ₀]; omega
              · exact ⟨(hunsk_p ℓ hℓ').1, by have := (hunsk_p ℓ hℓ').2; omega⟩
            · intro ℓ hℓ; rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
              · exact hex_succ
              · exact hsucc_p ℓ hℓ'
          · -- d = 2 (`+sin`)
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · change st.weight * (finitePathPHat ap ℓ₀ / ap.r_hat ℓ₀) =
                (∏ ℓ ∈ insert ℓ₀ st.unskipped, finitePathPHat ap ℓ) / (∏ i ∈ insert ℓ₀ st.sineSet, ap.r_hat i)
              rw [hwt_st, Finset.prod_insert hnot_unsk, Finset.prod_insert hnot_sine]
              field_simp [hrh_pos.ne', hprod_rh_pos.ne']
            · intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi'
              · dsimp [ℓ₀]; omega
              · exact ⟨(hsine_p i hi').1, by have := (hsine_p i hi').2; omega⟩
            · intro ℓ hℓ; rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
              · dsimp [ℓ₀]; omega
              · exact ⟨(hunsk_p ℓ hℓ').1, by have := (hunsk_p ℓ hℓ').2; omega⟩
            · dsimp only
              rw [pauliToSympVec_mul, hvec_p, Finset.insert_comm, Finset.sum_insert hnot_ins]
            · intro ℓ hℓ; rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
              · obtain ⟨i, hi, hsi⟩ := hex_succ
                exact ⟨i, by rw [Finset.insert_comm]; exact Finset.mem_insert_of_mem hi, hsi⟩
              · obtain ⟨i, hi, hsi⟩ := hsucc_p ℓ hℓ'
                exact ⟨i, by rw [Finset.insert_comm]; exact Finset.mem_insert_of_mem hi, hsi⟩
          · -- d = 3 (`-sin`)
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · change st.weight * (finitePathPHat ap ℓ₀ / ap.r_hat ℓ₀) =
                (∏ ℓ ∈ insert ℓ₀ st.unskipped, finitePathPHat ap ℓ) / (∏ i ∈ insert ℓ₀ st.sineSet, ap.r_hat i)
              rw [hwt_st, Finset.prod_insert hnot_unsk, Finset.prod_insert hnot_sine]
              field_simp [hrh_pos.ne', hprod_rh_pos.ne']
            · intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi'
              · dsimp [ℓ₀]; omega
              · exact ⟨(hsine_p i hi').1, by have := (hsine_p i hi').2; omega⟩
            · intro ℓ hℓ; rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
              · dsimp [ℓ₀]; omega
              · exact ⟨(hunsk_p ℓ hℓ').1, by have := (hunsk_p ℓ hℓ').2; omega⟩
            · dsimp only
              rw [pauliToSympVec_mul, hvec_p, Finset.insert_comm, Finset.sum_insert hnot_ins]
            · intro ℓ hℓ; rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
              · obtain ⟨i, hi, hsi⟩ := hex_succ
                exact ⟨i, by rw [Finset.insert_comm]; exact Finset.mem_insert_of_mem hi, hsi⟩
              · obtain ⟨i, hi, hsi⟩ := hsucc_p ℓ hℓ'
                exact ⟨i, by rw [Finset.insert_comm]; exact Finset.mem_insert_of_mem hi, hsi⟩
      -- 4. Weight bound `0 ≤ weight < 3` (ZERO `4^M` blowup!)
      have h4 : ∀ b : Fin (k + 1) → Fin 4, 0 ≤ (ev b).weight ∧ (ev b).weight < 3 := by
        intro b
        obtain ⟨hwt_eq, hsine_lt, _, _, hsucc_b⟩ := h5 b
        have hph_nn : ∀ ℓ : Fin M, 0 ≤ finitePathPHat ap ℓ := fun ℓ => by
          linarith [(finitePathApprox_bounds ap hr_lo hr_hi ℓ).2.2.2.2.2.1]
        have hrh_pos : ∀ i : Fin M, 0 < ap.r_hat i := fun i => by
          linarith [(finitePathApprox_bounds ap hr_lo hr_hi i).2.1]
        have hw_nn : 0 ≤ (ev b).weight := by
          rw [hwt_eq]; exact div_nonneg (Finset.prod_nonneg fun ℓ _ => hph_nn ℓ)
            (Finset.prod_nonneg fun i _ => (hrh_pos i).le)
        refine ⟨hw_nn, ?_⟩
        rw [hwt_eq]
        have hnum_le : ∏ ℓ ∈ (ev b).unskipped, finitePathPHat ap ℓ ≤
            (1 + 5 * δ_a) ^ (ev b).unskipped.card * ∏ ℓ ∈ (ev b).unskipped, pauliPathP θ h r ℓ := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine prod_le_prod_real _ (fun ℓ _ => hph_nn ℓ) fun ℓ _ => ?_
          have hrat := (finitePathApprox_bounds ap hr_lo hr_hi ℓ).2.2.2.2.2.2.2
          have hp_pos : 0 < pauliPathP θ h r ℓ := by linarith [pauliPathP_ge_one θ h r ℓ (hr_lo ℓ)]
          have := (div_le_iff₀ hp_pos).mp hrat
          linarith
        have hden_ge : (1 - δ_a) ^ (ev b).sineSet.card * ∏ i ∈ (ev b).sineSet, r i ≤
            ∏ i ∈ (ev b).sineSet, ap.r_hat i := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine prod_le_prod_real _ (fun i _ => by
            have h1d : δ_a ≤ 1 / 256 := (finitePathApprox_bounds ap hr_lo hr_hi i).1
            exact mul_nonneg (by linarith) (by linarith [hr_lo i])) fun i _ => ?_
          have hre := (abs_le.mp (ap.hr i)).1
          have hri := hr_lo i
          nlinarith [hδ_nn]
        have hsub : (ev b).unskipped ⊆ (insert j (ev b).sineSet).biUnion (pauliPathSucc Q) := by
          intro ℓ hℓ; rw [Finset.mem_biUnion]; exact hsucc_b ℓ hℓ
        have hprod_sub : ∏ ℓ ∈ (ev b).unskipped, pauliPathP θ h r ℓ ≤
            ∏ ℓ ∈ (insert j (ev b).sineSet).biUnion (pauliPathSucc Q), pauliPathP θ h r ℓ := by
          rw [← Finset.prod_sdiff hsub]
          have h1' : 1 ≤ ∏ ℓ ∈ (insert j (ev b).sineSet).biUnion (pauliPathSucc Q) \ (ev b).unskipped,
              pauliPathP θ h r ℓ :=
            one_le_prod_real _ fun ℓ _ => pauliPathP_ge_one θ h r ℓ (hr_lo ℓ)
          have h0' : 0 ≤ ∏ ℓ ∈ (ev b).unskipped, pauliPathP θ h r ℓ :=
            Finset.prod_nonneg fun ℓ _ => le_trans zero_le_one (pauliPathP_ge_one θ h r ℓ (hr_lo ℓ))
          nlinarith
        have hprod_biU : ∏ ℓ ∈ (insert j (ev b).sineSet).biUnion (pauliPathSucc Q), pauliPathP θ h r ℓ ≤
            ∏ i ∈ insert j (ev b).sineSet, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ := by
          classical
          have hgen : ∀ (S : Finset (Fin M)),
              ∏ ℓ ∈ S.biUnion (pauliPathSucc Q), pauliPathP θ h r ℓ ≤
                ∏ i ∈ S, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a S ha ihS =>
                rw [Finset.biUnion_insert, Finset.prod_insert ha]
                have hdiff : (pauliPathSucc Q a ∪ S.biUnion (pauliPathSucc Q)) =
                    (pauliPathSucc Q a \ S.biUnion (pauliPathSucc Q)) ∪ S.biUnion (pauliPathSucc Q) := by
                  ext x; simp
                rw [hdiff, Finset.prod_union disjoint_sdiff_self_left]
                have hle1 : ∏ ℓ ∈ pauliPathSucc Q a \ S.biUnion (pauliPathSucc Q), pauliPathP θ h r ℓ ≤
                    ∏ ℓ ∈ pauliPathSucc Q a, pauliPathP θ h r ℓ := by
                  have hsd := Finset.prod_sdiff (s₁ := pauliPathSucc Q a \ S.biUnion (pauliPathSucc Q))
                    (s₂ := pauliPathSucc Q a) Finset.sdiff_subset (f := pauliPathP θ h r)
                  have h1' : 1 ≤ ∏ ℓ ∈ pauliPathSucc Q a \ (pauliPathSucc Q a \ S.biUnion (pauliPathSucc Q)),
                      pauliPathP θ h r ℓ :=
                    one_le_prod_real _ fun ℓ _ => pauliPathP_ge_one θ h r ℓ (hr_lo ℓ)
                  have h0' : 0 ≤ ∏ ℓ ∈ pauliPathSucc Q a \ S.biUnion (pauliPathSucc Q), pauliPathP θ h r ℓ :=
                    Finset.prod_nonneg fun ℓ _ => le_trans zero_le_one (pauliPathP_ge_one θ h r ℓ (hr_lo ℓ))
                  nlinarith [hsd]
                exact mul_le_mul hle1 ihS
                  (Finset.prod_nonneg fun ℓ _ => le_trans zero_le_one (pauliPathP_ge_one θ h r ℓ (hr_lo ℓ)))
                  (Finset.prod_nonneg fun ℓ _ => le_trans zero_le_one (pauliPathP_ge_one θ h r ℓ (hr_lo ℓ)))
          exact hgen _
        have hnot_j : j ∉ (ev b).sineSet := fun hj => by have := (hsine_lt j hj).1; omega
        have hexact_le : ∏ ℓ ∈ (ev b).unskipped, pauliPathP θ h r ℓ ≤
            r j * ∏ i ∈ (ev b).sineSet, r i := by
          calc ∏ ℓ ∈ (ev b).unskipped, pauliPathP θ h r ℓ
              ≤ ∏ i ∈ insert j (ev b).sineSet, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ :=
                hprod_sub.trans hprod_biU
            _ ≤ ∏ i ∈ insert j (ev b).sineSet, r i :=
                prod_le_prod_real _ (fun i _ => Finset.prod_nonneg fun ℓ _ =>
                  le_trans zero_le_one (pauliPathP_ge_one θ h r ℓ (hr_lo ℓ))) (fun i _ => hr_prod i)
            _ = r j * ∏ i ∈ (ev b).sineSet, r i := Finset.prod_insert hnot_j
        have hcard_u : (ev b).unskipped.card ≤ M := by
          calc (ev b).unskipped.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ _
            _ = M := Fintype.card_fin M
        have hcard_s : (ev b).sineSet.card ≤ M := by
          calc (ev b).sineSet.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ _
            _ = M := Fintype.card_fin M
        have h1m_pos : 0 < 1 - δ_a := by linarith [hbd0.1]
        have h1p_pos : 0 < 1 + 5 * δ_a := by linarith
        have hrj_nn : 0 ≤ r j := by linarith [hr_lo j]
        have hpow_u : (1 + 5 * δ_a) ^ (ev b).unskipped.card ≤ (1 + 5 * δ_a) ^ M :=
          pow_le_pow_right₀ (by linarith) hcard_u
        have hpow_s : (1 - δ_a) ^ M ≤ (1 - δ_a) ^ (ev b).sineSet.card :=
          pow_le_pow_of_le_one h1m_pos.le (by linarith) hcard_s
        have hprod_r_pos : 0 < ∏ i ∈ (ev b).sineSet, r i :=
          Finset.prod_pos fun i _ => by linarith [hr_lo i]
        have hprod_rh_pos : 0 < ∏ i ∈ (ev b).sineSet, ap.r_hat i :=
          Finset.prod_pos fun i _ => hrh_pos i
        have hratio_step : (1 + 5 * δ_a) / (1 - δ_a) ≤ Real.exp (7 * δ_a) := by
          have h1' : (1 + 5 * δ_a) / (1 - δ_a) ≤ 1 + 7 * δ_a := by
            rw [div_le_iff₀ h1m_pos]
            nlinarith [hδ_nn, hbd0.1]
          exact h1'.trans (by linarith [Real.add_one_le_exp (7 * δ_a)])
        have hM_le : (M : ℝ) ≤ ((max 1 M : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 M
        have h7M : (M : ℝ) * (7 * δ_a) ≤ 1 / 32 := by nlinarith [ap.hδ_small, hδ_nn, hM_le]
        have hexp_bd : r j * ((1 + 5 * δ_a) / (1 - δ_a)) ^ M < 3 := by
          have hpow_exp : ((1 + 5 * δ_a) / (1 - δ_a)) ^ M ≤ Real.exp ((M : ℝ) * (7 * δ_a)) := by
            rw [Real.exp_nat_mul]
            exact pow_le_pow_left₀ (div_nonneg h1p_pos.le h1m_pos.le) hratio_step M
          calc r j * ((1 + 5 * δ_a) / (1 - δ_a)) ^ M
              ≤ Real.exp 1 * Real.exp ((M : ℝ) * (7 * δ_a)) :=
                mul_le_mul (hr_hi j) hpow_exp (pow_nonneg (div_nonneg h1p_pos.le h1m_pos.le) M) (Real.exp_pos 1).le
            _ = Real.exp (1 + (M : ℝ) * (7 * δ_a)) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (33 / 32 : ℝ) := Real.exp_le_exp.mpr (by linarith)
            _ < 3 := exp_33_div_32_lt_three
        have hdiv_le : (∏ ℓ ∈ (ev b).unskipped, finitePathPHat ap ℓ) / (∏ i ∈ (ev b).sineSet, ap.r_hat i) ≤
            r j * ((1 + 5 * δ_a) / (1 - δ_a)) ^ M := by
          rw [div_pow, div_le_iff₀ hprod_rh_pos]
          have h1' : (∏ ℓ ∈ (ev b).unskipped, finitePathPHat ap ℓ) ≤
              (1 + 5 * δ_a) ^ M * (r j * ∏ i ∈ (ev b).sineSet, r i) := by
            calc _ ≤ (1 + 5 * δ_a) ^ (ev b).unskipped.card * ∏ ℓ ∈ (ev b).unskipped, pauliPathP θ h r ℓ := hnum_le
              _ ≤ (1 + 5 * δ_a) ^ M * (r j * ∏ i ∈ (ev b).sineSet, r i) :=
                  mul_le_mul hpow_u hexact_le
                    (Finset.prod_nonneg fun ℓ _ => le_trans zero_le_one (pauliPathP_ge_one θ h r ℓ (hr_lo ℓ)))
                    (pow_nonneg h1p_pos.le M)
          have h2' : (1 - δ_a) ^ M * ∏ i ∈ (ev b).sineSet, r i ≤ ∏ i ∈ (ev b).sineSet, ap.r_hat i :=
            (mul_le_mul_of_nonneg_right hpow_s hprod_r_pos.le).trans hden_ge
          have h3' : (1 + 5 * δ_a) ^ M * (r j * ∏ i ∈ (ev b).sineSet, r i) =
              r j * ((1 + 5 * δ_a) ^ M / (1 - δ_a) ^ M) * ((1 - δ_a) ^ M * ∏ i ∈ (ev b).sineSet, r i) := by
            have hne : (1 - δ_a) ^ M ≠ 0 := pow_ne_zero M h1m_pos.ne'
            field_simp [hne]
          calc _ ≤ r j * ((1 + 5 * δ_a) ^ M / (1 - δ_a) ^ M) * ((1 - δ_a) ^ M * ∏ i ∈ (ev b).sineSet, r i) := by
                linarith [h1', h3']
            _ ≤ r j * ((1 + 5 * δ_a) ^ M / (1 - δ_a) ^ M) * (∏ i ∈ (ev b).sineSet, ap.r_hat i) :=
                mul_le_mul_of_nonneg_left h2'
                  (mul_nonneg hrj_nn (div_nonneg (pow_nonneg h1p_pos.le M) (pow_nonneg h1m_pos.le M)))
        linarith
      -- 6. Telescoping operator-norm bias bound (ZERO `4^M` blowup!)
      have h6 : ‖(∑ b : Fin (k + 1) → Fin 4,
            (((ev b).prob * (ev b).weight * (ev b).sign : ℝ) : ℂ) • pauliMat (ev b).pauli) -
          W * pauliMat (Q j) * Wᴴ‖ ≤
            ((k + 1 : ℕ) : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) := by
        set G := pauliRotGate (Q ℓ₀) (h * θ ℓ₀)
        have hG_u : G ∈ Matrix.unitaryGroup (QubitVec n) ℂ := unitaryEvol_unitary _ _
        have hW_succ : W = G * W' := by
          dsimp only [W, W', pauliRotProd, G, ℓ₀]
          have hlt : j.val + 1 + k < M := by omega
          simp [hlt]
        let X_k : Matrix (QubitVec n) (QubitVec n) ℂ :=
          ∑ b : Fin k → Fin 4, (((ev' b).prob * (ev' b).weight * (ev' b).sign : ℝ) : ℂ) • pauliMat (ev' b).pauli
        let X_k1 : Matrix (QubitVec n) (QubitVec n) ℂ :=
          ∑ b : Fin (k + 1) → Fin 4, (((ev b).prob * (ev b).weight * (ev b).sign : ℝ) : ℂ) • pauliMat (ev b).pauli
        have hsplit : X_k1 - W * pauliMat (Q j) * Wᴴ =
            (X_k1 - G * X_k * Gᴴ) + G * (X_k - W' * pauliMat (Q j) * W'ᴴ) * Gᴴ := by
          rw [hW_succ, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel
        have hterm2 : ‖G * (X_k - W' * pauliMat (Q j) * W'ᴴ) * Gᴴ‖ ≤
            (k : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) := by
          have hG1 : ‖G‖ ≤ 1 := l2_opNorm_unitary_le_one_core hG_u
          have hGd_u : Gᴴ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
            simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hG_u
          have hGd1 : ‖Gᴴ‖ ≤ 1 := l2_opNorm_unitary_le_one_core hGd_u
          calc ‖G * (X_k - W' * pauliMat (Q j) * W'ᴴ) * Gᴴ‖
              ≤ ‖G * (X_k - W' * pauliMat (Q j) * W'ᴴ)‖ * ‖Gᴴ‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ (‖G‖ * ‖X_k - W' * pauliMat (Q j) * W'ᴴ‖) * 1 :=
                mul_le_mul (Matrix.l2_opNorm_mul _ _) hGd1 (norm_nonneg _) (by positivity)
            _ ≤ (1 * ‖X_k - W' * pauliMat (Q j) * W'ᴴ‖) * 1 := by
                have := mul_le_mul_of_nonneg_right hG1 (norm_nonneg (X_k - W' * pauliMat (Q j) * W'ᴴ))
                linarith
            _ = ‖X_k - W' * pauliMat (Q j) * W'ᴴ‖ := by ring
            _ ≤ (k : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) := hnorm_ih
        have hstep_err : ∀ b : Fin k → Fin 4,
            ‖(∑ d : Fin 4,
                (((finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).prob *
                  (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).weight *
                  (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).sign : ℝ) : ℂ) •
                  pauliMat (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).pauli) -
              G * ((((ev' b).prob * (ev' b).weight * (ev' b).sign : ℝ) : ℂ) • pauliMat (ev' b).pauli) * Gᴴ‖ ≤
              (ev' b).prob * (ev' b).weight * (2 * δ_a + 40 / ((2 ^ b_coin : ℕ) : ℝ)) := fun b =>
          finitePathStep4_opNorm_err ap hr_lo hr_hi b_coin ℓ₀ (ev' b) (hprob_nn b) (hwt_bd b).1 (hsign b)
        have hterm1 : ‖X_k1 - G * X_k * Gᴴ‖ ≤ 6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ) := by
          have hrew : X_k1 - G * X_k * Gᴴ =
              ∑ b : Fin k → Fin 4,
                ((∑ d : Fin 4,
                  (((finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).prob *
                    (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).weight *
                    (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).sign : ℝ) : ℂ) •
                    pauliMat (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).pauli) -
                G * ((((ev' b).prob * (ev' b).weight * (ev' b).sign : ℝ) : ℂ) • pauliMat (ev' b).pauli) * Gᴴ) := by
            dsimp only [X_k1, X_k]
            rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
            simp_rw [heval_split]
            rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_sub_distrib]
          rw [hrew]
          calc _ ≤ ∑ b : Fin k → Fin 4,
                ‖(∑ d : Fin 4,
                  (((finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).prob *
                    (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).weight *
                    (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).sign : ℝ) : ℂ) •
                    pauliMat (finitePathStep4 ap hr_lo hr_hi b_coin ℓ₀ d (ev' b)).pauli) -
                G * ((((ev' b).prob * (ev' b).weight * (ev' b).sign : ℝ) : ℂ) • pauliMat (ev' b).pauli) * Gᴴ‖ :=
                norm_sum_le _ _
            _ ≤ ∑ b : Fin k → Fin 4, (ev' b).prob * (ev' b).weight * (2 * δ_a + 40 / ((2 ^ b_coin : ℕ) : ℝ)) :=
                Finset.sum_le_sum fun b _ => hstep_err b
            _ ≤ ∑ b : Fin k → Fin 4, (ev' b).prob * 3 * (2 * δ_a + 40 / ((2 ^ b_coin : ℕ) : ℝ)) :=
                Finset.sum_le_sum fun b _ =>
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hwt_bd b).2.le (hprob_nn b)) (by positivity)
            _ = (∑ b : Fin k → Fin 4, (ev' b).prob) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
            _ = 6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ) := by rw [hprob_sum, one_mul]
        calc ‖X_k1 - W * pauliMat (Q j) * Wᴴ‖
            ≤ ‖X_k1 - G * X_k * Gᴴ‖ + ‖G * (X_k - W' * pauliMat (Q j) * W'ᴴ) * Gᴴ‖ := by
              rw [hsplit]; exact norm_add_le _ _
          _ ≤ (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) +
              (k : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) := add_le_add hterm1 hterm2
          _ = ((k + 1 : ℕ) : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) := by push_cast; ring
      exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Finite-Precision Dyadic Joint Signed-Path Distribution (`finitePathJointDist`):**
    Combines the 4-branch `b_coin`-bit dyadic propagation tree with a `b_coin`-bit dyadic final
    sign-rounding coin (`p_pos = ⌊((1 + w/3)/2) · 2^{b_coin}⌋ / 2^{b_coin}`), using ONLY finite-precision
    dyadic coin flips (ZERO exact-real branching, ZERO equality-to-zero test!). -/
def finitePathJointDist {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (b_coin : ℕ) (j : Fin M) :
    ProbDistribution ((Fin (M - 1 - j.val) → Fin 4) × Bool) :=
  let ev := finitePathEval4 ap hr_lo hr_hi b_coin j (M - 1 - j.val) (by omega)
  have hinv := finitePathEval4_core_invariants ap hr_lo hr_hi hr_prod b_coin j (M - 1 - j.val) (by omega)
  let N : ℕ := 2 ^ b_coin
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos b_coin)
  let qCoin : (Fin (M - 1 - j.val) → Fin 4) → ℝ := fun b =>
    (Nat.floor (((1 + (ev b).weight / 3) / 2) * (N : ℝ)) : ℝ) / (N : ℝ)
  have hqCoin_bd : ∀ b, 0 ≤ qCoin b ∧ qCoin b ≤ 1 := fun b => by
    have hw := hinv.2.2.2.1 b
    have harg_nn : 0 ≤ ((1 + (ev b).weight / 3) / 2) * (N : ℝ) := by
      have : 0 ≤ (1 + (ev b).weight / 3) / 2 := by linarith [hw.1]
      exact mul_nonneg this hNpos.le
    have harg_le : ((1 + (ev b).weight / 3) / 2) * (N : ℝ) ≤ (N : ℝ) := by
      have : (1 + (ev b).weight / 3) / 2 ≤ 1 := by linarith [hw.2]
      calc _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right this hNpos.le
        _ = (N : ℝ) := one_mul _
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNpos]
    exact (Nat.floor_le harg_nn).trans harg_le
  ProbDistribution.mk'
    (fun bc => (ev bc.1).prob * (if bc.2 then qCoin bc.1 else 1 - qCoin bc.1))
    (fun bc => mul_nonneg (hinv.1 bc.1) (by split_ifs <;> linarith [(hqCoin_bd bc.1).1, (hqCoin_bd bc.1).2]))
    (by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ b, ∑ c : Bool, (ev b).prob * (if c then qCoin b else 1 - qCoin b) = (ev b).prob := fun b => by
        rw [Fintype.sum_bool]; simp; ring
      simp_rw [hinner]; exact hinv.2.1)

/-- Signed coin outcome `± (ev b).sign ∈ {±1}` of `finitePathJointDist`. -/
def finitePathSign4 {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (b_coin : ℕ) (j : Fin M) (bc : (Fin (M - 1 - j.val) → Fin 4) × Bool) : ℝ :=
  let ev := finitePathEval4 ap hr_lo hr_hi b_coin j (M - 1 - j.val) (by omega)
  if bc.2 then (ev bc.1).sign else -(ev bc.1).sign

/-- Output Pauli string `(ev b).pauli` of `finitePathJointDist`. -/
def finitePathPauli4 {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (b_coin : ℕ) (j : Fin M) (bc : (Fin (M - 1 - j.val) → Fin 4) × Bool) : PauliString n :=
  (finitePathEval4 ap hr_lo hr_hi b_coin j (M - 1 - j.val) (by omega) bc.1).pauli

lemma finitePathSign4_abs_le_one {n M : ℕ} {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ}
    {r : Fin M → ℝ} {δ_a : ℝ} (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (b_coin : ℕ) (j : Fin M) (bc : (Fin (M - 1 - j.val) → Fin 4) × Bool) :
    |finitePathSign4 ap hr_lo hr_hi b_coin j bc| ≤ 1 := by
  have hs := (finitePathEval4_core_invariants ap hr_lo hr_hi hr_prod b_coin j (M - 1 - j.val) (by omega)).2.2.1 bc.1
  unfold finitePathSign4
  rcases hs with h' | h' <;> cases bc.2 <;> simp [h']

/-- **Finite-Precision Path Bias Bound (Operator Norm, ZERO `4^M` blowup):**
    `‖E_{bc ~ finitePathJointDist}[3 · sgn(bc) · pauliMat(P(bc))] - W_j Q_j W_j†‖`
    `≤ M · (6 δ_a + 120 / 2^{b_coin}) + 6 / 2^{b_coin}`! -/
theorem finitePathJointDist_bias_norm_le {n M : ℕ}
    {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ} {r : Fin M → ℝ} {δ_a : ℝ}
    (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (b_coin : ℕ) (j : Fin M) :
    let W_j := pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
    ‖(∑ bc : (Fin (M - 1 - j.val) → Fin 4) × Bool,
        (((finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j bc : ℝ) *
          (3 * finitePathSign4 ap hr_lo hr_hi b_coin j bc) : ℝ) : ℂ) •
          pauliMat (finitePathPauli4 ap hr_lo hr_hi b_coin j bc)) -
      W_j * pauliMat (Q j) * W_jᴴ‖ ≤
        (M : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) + 6 / ((2 ^ b_coin : ℕ) : ℝ) := by
  intro W_j
  have hδ_nn : 0 ≤ δ_a := ap.hδ_nn
  set k := M - 1 - j.val
  set ev := finitePathEval4 ap hr_lo hr_hi b_coin j k (by omega)
  have hinv := finitePathEval4_core_invariants ap hr_lo hr_hi hr_prod b_coin j k (by omega)
  set N : ℕ := 2 ^ b_coin
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos b_coin)
  let qCoin : (Fin k → Fin 4) → ℝ := fun b =>
    (Nat.floor (((1 + (ev b).weight / 3) / 2) * (N : ℝ)) : ℝ) / (N : ℝ)
  let X_mid : Matrix (QubitVec n) (QubitVec n) ℂ :=
    ∑ b : Fin k → Fin 4, (((ev b).prob * (ev b).weight * (ev b).sign : ℝ) : ℂ) • pauliMat (ev b).pauli
  let X_fin : Matrix (QubitVec n) (QubitVec n) ℂ :=
    ∑ bc : (Fin k → Fin 4) × Bool,
      (((finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j bc : ℝ) *
        (3 * finitePathSign4 ap hr_lo hr_hi b_coin j bc) : ℝ) : ℂ) •
        pauliMat (finitePathPauli4 ap hr_lo hr_hi b_coin j bc)
  have hdiff_fin : X_fin - X_mid =
      ∑ b : Fin k → Fin 4,
        (((ev b).prob * (ev b).sign * (3 * (2 * qCoin b - 1) - (ev b).weight) : ℝ) : ℂ) • pauliMat (ev b).pauli := by
    dsimp only [X_fin, X_mid]
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_bool]
    change (((ev b).prob * qCoin b * (3 * (ev b).sign) : ℝ) : ℂ) • pauliMat (ev b).pauli +
        (((ev b).prob * (1 - qCoin b) * (3 * -(ev b).sign) : ℝ) : ℂ) • pauliMat (ev b).pauli -
        (((ev b).prob * (ev b).weight * (ev b).sign : ℝ) : ℂ) • pauliMat (ev b).pauli = _
    rw [← add_smul, ← sub_smul]
    congr 1; push_cast; ring
  have hcoin_err : ∀ b : Fin k → Fin 4, |3 * (2 * qCoin b - 1) - (ev b).weight| ≤ 6 / (N : ℝ) := fun b => by
    have hw := hinv.2.2.2.1 b
    have hnn : 0 ≤ ((1 + (ev b).weight / 3) / 2) * (N : ℝ) := by
      have : 0 ≤ (1 + (ev b).weight / 3) / 2 := by linarith [hw.1]
      exact mul_nonneg this hNpos.le
    have hlo := Nat.sub_one_lt_floor (((1 + (ev b).weight / 3) / 2) * (N : ℝ))
    have hhi := Nat.floor_le hnn
    have hq_lo : (1 + (ev b).weight / 3) / 2 - 1 / (N : ℝ) < qCoin b := by
      dsimp only [qCoin]; rw [lt_div_iff₀ hNpos]
      linarith [show ((1 + (ev b).weight / 3) / 2 - 1 / (N : ℝ)) * (N : ℝ) =
        ((1 + (ev b).weight / 3) / 2) * (N : ℝ) - 1 by field_simp [hNpos.ne']]
    have hq_hi : qCoin b ≤ (1 + (ev b).weight / 3) / 2 := by
      dsimp only [qCoin]; rw [div_le_iff₀ hNpos]; exact hhi
    have h6N : 6 * (1 / (N : ℝ)) = 6 / (N : ℝ) := by ring
    have hNnn : (0 : ℝ) ≤ 6 / (N : ℝ) := by positivity
    rw [abs_le]; constructor <;> linarith
  have hnorm_fin : ‖X_fin - X_mid‖ ≤ 6 / (N : ℝ) := by
    rw [hdiff_fin]
    calc _ ≤ ∑ b : Fin k → Fin 4,
          ‖(((ev b).prob * (ev b).sign * (3 * (2 * qCoin b - 1) - (ev b).weight) : ℝ) : ℂ) • pauliMat (ev b).pauli‖ :=
          norm_sum_le _ _
      _ ≤ ∑ b : Fin k → Fin 4, (ev b).prob * (6 / (N : ℝ)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have hs1 : |(ev b).sign| = 1 := by rcases hinv.2.2.1 b with h' | h' <;> rw [h'] <;> norm_num
          have hP1 : ‖pauliMat (ev b).pauli‖ ≤ 1 := l2_opNorm_unitary_le_one_core (pauliMat_unitary _)
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (hinv.1 b), hs1, mul_one]
          calc (ev b).prob * |3 * (2 * qCoin b - 1) - (ev b).weight| * ‖pauliMat (ev b).pauli‖
              ≤ (ev b).prob * |3 * (2 * qCoin b - 1) - (ev b).weight| * 1 :=
                mul_le_mul_of_nonneg_left hP1 (mul_nonneg (hinv.1 b) (abs_nonneg _))
            _ = (ev b).prob * |3 * (2 * qCoin b - 1) - (ev b).weight| := mul_one _
            _ ≤ (ev b).prob * (6 / (N : ℝ)) := mul_le_mul_of_nonneg_left (hcoin_err b) (hinv.1 b)
      _ = (∑ b : Fin k → Fin 4, (ev b).prob) * (6 / (N : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = 6 / (N : ℝ) := by rw [hinv.2.1, one_mul]
  have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show k ≤ M by omega)
  have hmid_bd : ‖X_mid - W_j * pauliMat (Q j) * W_jᴴ‖ ≤ (M : ℝ) * (6 * δ_a + 120 / (N : ℝ)) := by
    refine hinv.2.2.2.2.2.trans ?_
    exact mul_le_mul_of_nonneg_right hk_le (by positivity)
  have htri : X_fin - W_j * pauliMat (Q j) * W_jᴴ = (X_fin - X_mid) + (X_mid - W_j * pauliMat (Q j) * W_jᴴ) := by abel
  calc ‖X_fin - W_j * pauliMat (Q j) * W_jᴴ‖
      ≤ ‖X_fin - X_mid‖ + ‖X_mid - W_j * pauliMat (Q j) * W_jᴴ‖ := by rw [htri]; exact norm_add_le _ _
    _ ≤ 6 / (N : ℝ) + (M : ℝ) * (6 * δ_a + 120 / (N : ℝ)) := add_le_add hnorm_fin hmid_bd
    _ = (M : ℝ) * (6 * δ_a + 120 / (N : ℝ)) + 6 / (N : ℝ) := add_comm _ _

/-- Every Pauli sampled by `finitePathPauli4` lies in the `ℤ₂`-span of `{Q 0, ..., Q (M-1)}`,
    preserving the exact commutation-rank upper bound `rank / 2 ≤ d₀`! -/
lemma finitePathPauli4_in_symp_span {n M : ℕ}
    {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ} {r : Fin M → ℝ} {δ_a : ℝ}
    (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (b_coin : ℕ) (j : Fin M) (bc : (Fin (M - 1 - j.val) → Fin 4) × Bool) :
    ∃ (S : Finset (Fin M)),
      pauliToSympVec (finitePathPauli4 ap hr_lo hr_hi b_coin j bc) =
        ∑ i ∈ S, pauliToSympVec (Q i) := by
  have hinv := (finitePathEval4_core_invariants ap hr_lo hr_hi hr_prod b_coin j (M - 1 - j.val) (by omega)).2.2.2.2.1 bc.1
  exact ⟨insert j (finitePathEval4 ap hr_lo hr_hi b_coin j (M - 1 - j.val) (by omega) bc.1).sineSet, hinv.2.2.2.1⟩

/-- **Finite-Precision Uniform Step Draw (`dyadicUnifStepDist`):**
    Realizes a `b_step`-bit uniform coin draw `u ~ Uniform(Fin (2 ^ b_step))` mapped by `u ↦ u % R`
    (exact `SRamProg` `drawCoin` + `divMod`!) with exact TV distance `≤ R / 2^{b_step}` from `finUniformDist R`. -/
def dyadicUnifStepDist (R : ℕ) (hR : 0 < R) (b_step : ℕ) : ProbDistribution (Fin R) :=
  probMap (fun u : Fin (2 ^ b_step) => (⟨u.val % R, Nat.mod_lt u.val hR⟩ : Fin R))
    (finUniformDist (2 ^ b_step) (Nat.two_pow_pos b_step))

lemma dyadicUnifStepDist_pointwise_err (R : ℕ) (hR : 0 < R) (b_step : ℕ) (s : Fin R) :
    |(dyadicUnifStepDist R hR b_step s : ℝ) - (R : ℝ)⁻¹| ≤ 1 / ((2 ^ b_step : ℕ) : ℝ) := by
  set N : ℕ := 2 ^ b_step
  have hNpos : 0 < N := Nat.two_pow_pos b_step
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hRR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  set q : ℕ := N / R
  set rem : ℕ := N % R
  have hdiv : N = R * q + rem := (Nat.div_add_mod N R).symm
  have hrem_lt : rem < R := Nat.mod_lt N hR
  let cnt : ℕ := q + if s.val < rem then 1 else 0
  have hcard : (Finset.univ.filter (fun u : Fin N => (⟨u.val % R, Nat.mod_lt u.val hR⟩ : Fin R) = s)).card = cnt := by
    have hbij : Finset.card (Finset.univ.filter (fun u : Fin N => u.val % R = s.val)) = cnt := by
      rw [← Fintype.card_fin cnt, ← Finset.card_univ]
      refine Finset.card_bij (fun (u : Fin N) hu => (⟨u.val / R, by
          have h1 : u.val = R * (u.val / R) + u.val % R := (Nat.div_add_mod u.val R).symm
          have hmod : u.val % R = s.val := (Finset.mem_filter.mp hu).2
          dsimp only [cnt]; split_ifs with hs
          · nlinarith [u.isLt, hdiv]
          · have : u.val / R < q := by
              by_contra hge; push Not at hge
              have : R * q + s.val ≤ u.val := by nlinarith
              omega
            omega⟩ : Fin cnt))
        (fun _ _ => Finset.mem_univ _)
        (fun u₁ hu₁ u₂ hu₂ heq => by
          have hm1 : u₁.val % R = s.val := (Finset.mem_filter.mp hu₁).2
          have hm2 : u₂.val % R = s.val := (Finset.mem_filter.mp hu₂).2
          have hd : u₁.val / R = u₂.val / R := congrArg Fin.val heq
          apply Fin.ext
          have h1 := (Nat.div_add_mod u₁.val R).symm
          have h2 := (Nat.div_add_mod u₂.val R).symm
          rw [h1, h2, hd, hm1, hm2])
        (fun t _ => by
          have hlt : R * t.val + s.val < N := by
            have ht := t.isLt; dsimp only [cnt] at ht
            split_ifs at ht with hs
            · have htle : t.val ≤ q := by omega
              rcases lt_or_eq_of_le htle with hlt' | heq
              · have h1 : R * t.val + s.val < R * (t.val + 1) := by nlinarith [s.isLt]
                have h2 : R * (t.val + 1) ≤ R * q := Nat.mul_le_mul_left R (by omega)
                omega
              · rw [heq]; nlinarith [hdiv, hs]
            · have hle : t.val + 1 ≤ q := by omega
              have h2 : R * (t.val + 1) ≤ R * q := Nat.mul_le_mul_left R hle
              nlinarith [s.isLt, hdiv]
          refine ⟨⟨R * t.val + s.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
          · apply Fin.ext; dsimp only
            rw [Nat.mul_add_div hR, Nat.div_eq_of_lt s.isLt, add_zero])
    have hfilt_eq : Finset.univ.filter (fun u : Fin N => (⟨u.val % R, Nat.mod_lt u.val hR⟩ : Fin R) = s) =
        Finset.univ.filter (fun u : Fin N => u.val % R = s.val) := by
      ext u; simp [Fin.ext_iff]
    rw [hfilt_eq, hbij]
  have hval : (dyadicUnifStepDist R hR b_step s : ℝ) = (cnt : ℝ) / (N : ℝ) := by
    unfold dyadicUnifStepDist
    rw [probMap_apply]
    have hterm : ∀ u : Fin (2 ^ b_step), (finUniformDist (2 ^ b_step) (Nat.two_pow_pos b_step) u : ℝ) = (N : ℝ)⁻¹ :=
      fun u => finUniformDist_apply (Nat.two_pow_pos b_step) u
    simp_rw [hterm]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
  rw [hval]
  have hqR : (R : ℝ) * (q : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) < (R : ℝ) * ((q : ℝ) + 1) := by
    have h1 : R * q ≤ N := by omega
    have h2 : N < R * (q + 1) := by nlinarith [hdiv, hrem_lt]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hcnt_lo : (q : ℝ) ≤ (cnt : ℝ) := by dsimp only [cnt]; split_ifs <;> push_cast <;> linarith
  have hcnt_hi : (cnt : ℝ) ≤ (q : ℝ) + 1 := by dsimp only [cnt]; split_ifs <;> push_cast <;> linarith
  rw [abs_le]
  have hN_inv_R : (R : ℝ)⁻¹ = ((N : ℝ) / (R : ℝ)) / (N : ℝ) := by field_simp [hNR.ne', hRR.ne']
  rw [hN_inv_R, ← sub_div, le_div_iff₀ hNR, div_le_iff₀ hNR]
  have hNR_lo : (q : ℝ) ≤ (N : ℝ) / (R : ℝ) := (le_div_iff₀ hRR).mpr (by linarith [hqR.1])
  have hNR_hi : (N : ℝ) / (R : ℝ) < (q : ℝ) + 1 := (div_lt_iff₀ hRR).mpr (by linarith [hqR.2])
  constructor <;> linarith [show -(1 / (N : ℝ)) * (N : ℝ) = -1 by field_simp [hNR.ne'],
    show (1 / (N : ℝ)) * (N : ℝ) = 1 by field_simp [hNR.ne']]

theorem tvDist_dyadicUnifStepDist_le (R : ℕ) (hR : 0 < R) (b_step : ℕ) :
    tvDist (dyadicUnifStepDist R hR b_step) (finUniformDist R hR) ≤ (R : ℝ) / ((2 ^ b_step : ℕ) : ℝ) := by
  unfold tvDist
  have hsum : ∑ s : Fin R, |(dyadicUnifStepDist R hR b_step s : ℝ) - (finUniformDist R hR s : ℝ)| ≤
      (R : ℝ) / ((2 ^ b_step : ℕ) : ℝ) := by
    calc _ ≤ ∑ _s : Fin R, (1 / ((2 ^ b_step : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [finUniformDist_apply hR s]
          exact dyadicUnifStepDist_pointwise_err R hR b_step s
      _ = (R : ℝ) / ((2 ^ b_step : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  have hnn : 0 ≤ (R : ℝ) / ((2 ^ b_step : ℕ) : ℝ) := by positivity
  linarith

lemma probExpect_dyadicUnifStepDist_sub_unif_le (R : ℕ) (hR : 0 < R) (b_step : ℕ)
    (f : Fin R → ℝ) {B_f : ℝ} (hf : ∀ s : Fin R, |f s| ≤ B_f) :
    |probExpect (dyadicUnifStepDist R hR b_step) f - probExpect (finUniformDist R hR) f| ≤
      ((R : ℝ) / ((2 ^ b_step : ℕ) : ℝ)) * B_f := by
  unfold probExpect
  rw [← Finset.sum_sub_distrib]
  calc |∑ s : Fin R, ((dyadicUnifStepDist R hR b_step s : ℝ) * f s - (finUniformDist R hR s : ℝ) * f s)|
      ≤ ∑ s : Fin R, |(dyadicUnifStepDist R hR b_step s : ℝ) * f s - (finUniformDist R hR s : ℝ) * f s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin R, (1 / ((2 ^ b_step : ℕ) : ℝ)) * B_f := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← sub_mul, abs_mul, finUniformDist_apply hR s]
        exact mul_le_mul (dyadicUnifStepDist_pointwise_err R hR b_step s) (hf s) (abs_nonneg _) (by positivity)
    _ = ((R : ℝ) / ((2 ^ b_step : ℕ) : ℝ)) * B_f := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end FinitePrecision4Branch

/-! ## Section 2: Simultaneous Path Estimator & Finite-Precision Product-Formula Theorems -/

section FinitePrecisionProductFormula

/-- `K_p` independent finite-precision path draws per coordinate `j : Fin M` with simultaneous
    Hoeffding concentration (`≤ ε_mc`) + precision bias (`≤ M (6 δ_a + 120 / 2^{b_coin}) + 6 / 2^{b_coin}`)! -/
theorem finitePath_hoeffding_simultaneous {n M K_p : ℕ} (_hM : 1 ≤ M) (hKp : 1 ≤ K_p)
    {Q : Fin M → PauliString n} {θ : Fin M → ℝ} {h : ℝ} {r : Fin M → ℝ} {δ_a : ℝ}
    (ap : FinitePathApprox Q θ h r δ_a)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (b_coin : ℕ) (σ : MState (QubitVec (n + 1))) {ε_mc : ℝ} (hε : 0 ≤ ε_mc) :
    let PathDraw : Fin M → Type := fun j => Fin K_p → ((Fin (M - 1 - j.val) → Fin 4) × Bool)
    let multiDist : ProbDistribution (∀ j : Fin M, PathDraw j) :=
      probProdPi fun j => probProdPi fun _ : Fin K_p =>
        finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j
    let bias : ℝ := (M : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) + 6 / ((2 ^ b_coin : ℕ) : ℝ)
    probEvent multiDist (fun draws =>
      ∀ j : Fin M,
        let W_j := pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
        |((K_p : ℝ)⁻¹) * ∑ q : Fin K_p,
            3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
              σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q))))) -
          σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm W_j (pauliHerm (Q j)))))| ≤ ε_mc + bias) ≥
      1 - 2 * (M : ℝ) * Real.exp (-2 * (K_p : ℝ) * ε_mc ^ 2 / 36) := by
  classical
  intro PathDraw multiDist bias
  have hbias_j : ∀ j : Fin M,
      let W_j := pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
      |probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fun bc =>
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j bc *
            σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j bc))))) -
        σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm W_j (pauliHerm (Q j)))))| ≤ bias := by
    intro j W_j
    let A_op : HermitianMat (QubitVec n) ℂ :=
      ∑ bc : (Fin (M - 1 - j.val) → Fin 4) × Bool,
        ((finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j bc : ℝ) *
          (3 * finitePathSign4 ap hr_lo hr_hi b_coin j bc)) •
          pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j bc)
    have hA_exp : probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fun bc =>
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j bc *
            σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j bc))))) =
        σ.exp_val (liftFlagHerm (negYFlagOp A_op)) := by
      have hlin : liftFlagHerm (negYFlagOp A_op) =
          ∑ bc : (Fin (M - 1 - j.val) → Fin 4) × Bool,
            ((finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j bc : ℝ) *
              (3 * finitePathSign4 ap hr_lo hr_hi b_coin j bc)) •
              liftFlagHerm (negYFlagOp (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j bc))) := by
        apply HermitianMat.ext_iff.mpr
        rw [HermitianMat.mat_finset_sum]
        have hA_mat : A_op.mat = ∑ bc : (Fin (M - 1 - j.val) → Fin 4) × Bool,
            (((finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j bc : ℝ) *
              (3 * finitePathSign4 ap hr_lo hr_hi b_coin j bc) : ℝ) : ℂ) •
              pauliMat (finitePathPauli4 ap hr_lo hr_hi b_coin j bc) := by
          dsimp only [A_op]; rw [HermitianMat.mat_finset_sum]
          refine Finset.sum_congr rfl fun bc _ => by rw [HermitianMat.mat_smul, pauliHerm_mat]; rfl
        ext x y
        change (negYFlagOp A_op).mat ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y) = _
        rw [negYFlagOp_mat, hA_mat]
        simp only [Matrix.sum_apply, HermitianMat.mat_smul, Matrix.smul_apply, Matrix.kroneckerMap_apply,
          Complex.real_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun bc _ => ?_
        change (-pauli1Mat .Y) ((qubitProdEquiv n).symm x).1 ((qubitProdEquiv n).symm y).1 * _ =
          _ * (negYFlagOp (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j bc))).mat
            ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y)
        rw [negYFlagOp_mat]
        simp only [Matrix.kroneckerMap_apply, pauliHerm_mat]
        ring
      rw [hlin]
      have hexp_sum : ∀ {α : Type} (s : Finset α) (f : α → HermitianMat (QubitVec (n + 1)) ℂ),
          σ.exp_val (∑ a ∈ s, f a) = ∑ a ∈ s, σ.exp_val (f a) := by
        intro α s f
        simp only [MState.exp_val, inner_sum]
      rw [hexp_sum]
      unfold probExpect
      refine Finset.sum_congr rfl fun bc _ => by
        simp only [MState.exp_val, real_inner_smul_right]; ring
    rw [hA_exp]
    have hdiff_op : σ.exp_val (liftFlagHerm (negYFlagOp A_op)) -
          σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm W_j (pauliHerm (Q j))))) =
        σ.exp_val (liftFlagHerm (negYFlagOp (A_op - unitaryConjHerm W_j (pauliHerm (Q j))))) := by
      have hsub : liftFlagHerm (negYFlagOp A_op) - liftFlagHerm (negYFlagOp (unitaryConjHerm W_j (pauliHerm (Q j)))) =
          liftFlagHerm (negYFlagOp (A_op - unitaryConjHerm W_j (pauliHerm (Q j)))) := by
        apply HermitianMat.ext_iff.mpr
        ext x y
        rw [HermitianMat.mat_sub, Matrix.sub_apply]
        change (negYFlagOp A_op).mat ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y) -
            (negYFlagOp (unitaryConjHerm W_j (pauliHerm (Q j)))).mat ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y) =
          (negYFlagOp (A_op - unitaryConjHerm W_j (pauliHerm (Q j)))).mat ((qubitProdEquiv n).symm x) ((qubitProdEquiv n).symm y)
        rw [negYFlagOp_mat, negYFlagOp_mat, negYFlagOp_mat, HermitianMat.mat_sub]
        simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
        ring
      rw [← hsub, MState.exp_val, MState.exp_val, MState.exp_val, inner_sub_right]
    rw [hdiff_op]
    refine (exp_val_abs_le_opNorm σ _).trans ?_
    refine ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans ?_
    have hmat_eq : (A_op - unitaryConjHerm W_j (pauliHerm (Q j))).mat =
        (∑ bc : (Fin (M - 1 - j.val) → Fin 4) × Bool,
          (((finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j bc : ℝ) *
            (3 * finitePathSign4 ap hr_lo hr_hi b_coin j bc) : ℝ) : ℂ) •
            pauliMat (finitePathPauli4 ap hr_lo hr_hi b_coin j bc)) -
        W_j * pauliMat (Q j) * W_jᴴ := by
      rw [HermitianMat.mat_sub]
      congr 1
      dsimp only [A_op]; rw [HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun bc _ => by rw [HermitianMat.mat_smul, pauliHerm_mat]; rfl
    rw [hmat_eq]
    exact finitePathJointDist_bias_norm_le ap hr_lo hr_hi hr_prod b_coin j
  let fCoord : (j : Fin M) → ((Fin (M - 1 - j.val) → Fin 4) × Bool) → ℝ := fun j bc =>
    3 * finitePathSign4 ap hr_lo hr_hi b_coin j bc *
      σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j bc))))
  have hfCoord_bd : ∀ j bc, -3 ≤ fCoord j bc ∧ fCoord j bc ≤ 3 := fun j bc => by
    dsimp only [fCoord]
    have hs1 := finitePathSign4_abs_le_one ap hr_lo hr_hi hr_prod b_coin j bc
    have hex1 : |σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j bc))))| ≤ 1 :=
      (exp_val_abs_le_opNorm σ _).trans
        (((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans
          (by rw [pauliHerm_mat]; exact l2_opNorm_unitary_le_one_core (pauliMat_unitary _)))
    have habs : |3 * finitePathSign4 ap hr_lo hr_hi b_coin j bc *
        σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j bc))))| ≤ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |finitePathSign4 ap hr_lo hr_hi b_coin j bc| *
            |σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j bc))))|
          ≤ 3 * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by norm_num)) hex1 (abs_nonneg _) (by norm_num)
        _ = 3 := by ring
    exact abs_le.mp habs
  let badJ : Fin M → (∀ i : Fin M, PathDraw i) → Prop := fun j draws =>
    ε_mc < |((K_p : ℝ)⁻¹) * (∑ q : Fin K_p, fCoord j (draws j q)) -
      probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fCoord j)|
  have hper_j : ∀ j : Fin M, probEvent multiDist (badJ j) ≤ 2 * Real.exp (-2 * (K_p : ℝ) * ε_mc ^ 2 / 36) := by
    intro j
    have hmap : probMap (fun f : (∀ i, PathDraw i) => f j) multiDist =
        probProdPi (fun _ : Fin K_p => finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) :=
      probMap_probProdPi_eval_core _ j
    have hpull : probEvent multiDist (badJ j) =
        probEvent (probProdPi fun _ : Fin K_p => finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j)
          (fun dr => ε_mc < |((K_p : ℝ)⁻¹) * (∑ q : Fin K_p, fCoord j (dr q)) -
            probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fCoord j)|) := by
      have h1 : probEvent multiDist (badJ j) =
          probEvent (probMap (fun f : (∀ i, PathDraw i) => f j) multiDist)
            (fun dr => ε_mc < |((K_p : ℝ)⁻¹) * (∑ q : Fin K_p, fCoord j (dr q)) -
              probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fCoord j)|) := by
        convert (probEvent_map (fun f : (∀ i, PathDraw i) => f j) multiDist
          (fun dr => ε_mc < |((K_p : ℝ)⁻¹) * (∑ q : Fin K_p, fCoord j (dr q)) -
            probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fCoord j)|)).symm
      rw [h1, hmap]
    rw [hpull]
    have hmono : probEvent (probProdPi fun _ : Fin K_p => finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j)
          (fun dr => ε_mc < |((K_p : ℝ)⁻¹) * (∑ q : Fin K_p, fCoord j (dr q)) -
            probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fCoord j)|) ≤
        probEvent (probProdPi fun _ : Fin K_p => finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j)
          (fun dr => ε_mc ≤ |((K_p : ℝ)⁻¹) * (∑ q : Fin K_p, fCoord j (dr q)) -
            ((K_p : ℝ)⁻¹) * ((K_p : ℝ) * probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fCoord j))|) := by
      refine probEvent_mono _ fun dr hdr => ?_
      have havg : ((K_p : ℝ)⁻¹) * ((K_p : ℝ) * probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fCoord j)) =
          probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fCoord j) := by
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
      rw [havg]; exact hdr.le
    refine hmono.trans ?_
    have hhoeff := hoeffding_avg hKp
      (fun _ : Fin K_p => finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j)
      (fun _ => fCoord j) (by norm_num : (-3 : ℝ) < 3) (fun _ bc => hfCoord_bd j bc) hε
    dsimp only at hhoeff
    have hexp_eq : -2 * (K_p : ℝ) * ε_mc ^ 2 / (3 - -3) ^ 2 = -2 * (K_p : ℝ) * ε_mc ^ 2 / 36 := by ring
    have hsum_eq : ∑ _i : Fin K_p, probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fCoord j) =
        (K_p : ℝ) * probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fCoord j) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp_eq, hsum_eq] at hhoeff
    exact hhoeff
  have hunion : probEvent multiDist (fun draws => ∃ j : Fin M, badJ j draws) ≤
      2 * (M : ℝ) * Real.exp (-2 * (K_p : ℝ) * ε_mc ^ 2 / 36) := by
    have hbi := probEvent_biUnion_le multiDist (Finset.univ : Finset (Fin M)) badJ
    have hrew : probEvent multiDist (fun draws => ∃ j : Fin M, badJ j draws) =
        probEvent multiDist (fun draws => ∃ j ∈ (Finset.univ : Finset (Fin M)), badJ j draws) :=
      le_antisymm
        (probEvent_mono _ fun d ⟨j, hj⟩ => ⟨j, Finset.mem_univ j, hj⟩)
        (probEvent_mono _ fun d ⟨j, _, hj⟩ => ⟨j, hj⟩)
    calc probEvent multiDist (fun draws => ∃ j : Fin M, badJ j draws)
        ≤ ∑ j : Fin M, probEvent multiDist (badJ j) := hrew ▸ hbi
      _ ≤ ∑ _j : Fin M, (2 * Real.exp (-2 * (K_p : ℝ) * ε_mc ^ 2 / 36)) :=
          Finset.sum_le_sum fun j _ => hper_j j
      _ = 2 * (M : ℝ) * Real.exp (-2 * (K_p : ℝ) * ε_mc ^ 2 / 36) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcompl := probEvent_compl multiDist (fun draws => ∃ j : Fin M, badJ j draws)
  have hgood_imp : probEvent multiDist (fun draws => ¬ ∃ j : Fin M, badJ j draws) ≤
      probEvent multiDist (fun draws =>
        ∀ j : Fin M,
          let W_j := pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
          |((K_p : ℝ)⁻¹) * ∑ q : Fin K_p, fCoord j (draws j q) -
            σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm W_j (pauliHerm (Q j)))))| ≤ ε_mc + bias) := by
    refine probEvent_mono _ fun draws hgood j => ?_
    have hmc : |((K_p : ℝ)⁻¹) * ∑ q : Fin K_p, fCoord j (draws j q) -
        probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fCoord j)| ≤ ε_mc :=
      not_lt.mp fun hlt => hgood ⟨j, hlt⟩
    have htri := abs_sub_le
      (((K_p : ℝ)⁻¹) * ∑ q : Fin K_p, fCoord j (draws j q))
      (probExpect (finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j) (fCoord j))
      (σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)) (pauliHerm (Q j))))))
    linarith [hbias_j j]
  linarith

/-- **Finite-Precision Single-Product (`R = 1, T = 1, H₀ = 0`) Trial-Copy Specialization (`PATH`):**
    Uses ONLY finite-precision 4-branch path draws (`finitePathJointDist` with `b_coin` dyadic bits
    and `δ_a`-accurate `(ĉ, ŝ, r̂)`) plus unflagged `pauliPiOver4Word` shifts (`≤ 8 n + 2` gates/copy)
    and Theorem 1 (`thm_trial_copy_unflagged_2n_pauli`), recovering ALL `M` exact `HasDerivAt`
    derivatives of `U(θ) = pauliRotProd Q θ 1 0 M * U_ref` simultaneously to error `≤ ε` with
    probability `≥ 1 - δ` in `B ≤ 2`, `≤ 2 n` live qubits, and `O(L⁴ log(2 + d₀) log(M K_p / δ))`
    trial copies! -/
theorem finite_precision_single_product_trial_copies :
    ∃ (constC : ℝ) (_polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ {n M T_H : ℕ} (_hM : 2 ≤ M)
        (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
        (_hlam : 0 < ∑ l : Fin T_H, |c l|)
        (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (r : Fin M → ℝ)
        (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
        (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ 1 r ℓ ≤ r i)
        (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
        {ε δ δ_a : ℝ} (_hε : 0 < ε) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2)
        (ap : FinitePathApprox Q θ 1 r δ_a) (b_coin : ℕ)
        (_hprec : (M : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) + 6 / ((2 ^ b_coin : ℕ) : ℝ) ≤
          ε / (4 * (∑ l : Fin T_H, |c l|))),
        let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
        let lamH : ℝ := ∑ l : Fin T_H, |c l|
        let L : ℝ := lamH / ε
        let d₀ : ℕ := (pauliCommMatrix Q).rank / 2
        let U₀ := pauliRotProd Q θ 1 0 M * U_ref
        let hU₀ : U₀ ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
          Submonoid.mul_mem _ (pauliRotProd_unitary Q θ 1 0 M) hU_ref
        let W_of : Fin M → Matrix (QubitVec n) (QubitVec n) ℂ := fun j =>
          pauliRotProd Q θ 1 (j.val + 1) (M - 1 - j.val)
        let deriv : MState (QubitVec n) → Fin M → ℝ := fun ρ_ref j =>
          gradDir H (unitaryConjState U₀ hU₀ ρ_ref) (unitaryConjHerm (W_of j) (pauliHerm (Q j)))
        -- (1) Exact `HasDerivAt` for every reference state `ρ_ref` and `j : Fin M`
        (∀ (ρ_ref : MState (QubitVec n)) (j : Fin M),
          let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t =>
            pauliRotProd Q (Function.update θ j t) 1 0 M * U_ref
          let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun t =>
            Submonoid.mul_mem _ (pauliRotProd_unitary Q (Function.update θ j t) 1 0 M) hU_ref
          HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) ρ_ref).exp_val H)
            (deriv ρ_ref j) (θ j)) ∧
        -- (2) Finite-precision random path draw + unflagged `≤ 2n`-qubit Theorem 1 protocol
        let K_p : ℕ := max 1 (Nat.ceil (576 * L ^ 2 * Real.log (4 * (M : ℝ) / δ)))
        let PathDraw : Fin M → Type := fun j => Fin K_p → ((Fin (M - 1 - j.val) → Fin 4) × Bool)
        let multiDist : ProbDistribution (∀ j : Fin M, PathDraw j) :=
          probProdPi fun j => probProdPi fun _ : Fin K_p =>
            finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j
        ∃ (B : ℕ) (protOf : (∀ j : Fin M, PathDraw j) → CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B),
          B ≤ 2 ∧
          (∀ draws (τ : (protOf draws).Transcript),
            (CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n) ∧
            ((CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
              2 * constC * (max 1 (12 * L)) ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog (4 * (M * K_p : ℝ) / δ))) ∧
          ∀ (ρ_ref : MState (QubitVec n)),
            let ρ := unitaryConjState U₀ hU₀ ρ_ref
            1 - δ ≤ probEvent (probBindSigma multiDist (fun draws =>
              (protOf draws).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)))
              (fun p => ∀ j : Fin M, |CostedBatchProtocol.transcriptOut p.2 j - deriv ρ_ref j| ≤ ε) := by
  obtain ⟨constC, polyDeg, timeConst, hC0, hT0, htrial⟩ := thm_trial_copy_unflagged_2n_pauli
  refine ⟨constC, polyDeg, timeConst, hC0, hT0, ?_⟩
  intro n M T_H hM h0 c P_H hlam Q θ r hr_lo hr_hi hr_prod U_ref hU_ref ε δ δ_a hε hδ0 hδ1 ap b_coin hprec
    H lamH L d₀ U₀ hU₀ W_of deriv
  have hlam' : 0 < lamH := hlam
  -- Part 1: Exact `HasDerivAt` from `product_formula_deriv` at `R = 1, T = 1, H₀ = 0`
  have hPart1 : ∀ (ρ_ref : MState (QubitVec n)) (j : Fin M),
      let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t =>
        pauliRotProd Q (Function.update θ j t) 1 0 M * U_ref
      let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun t =>
        Submonoid.mul_mem _ (pauliRotProd_unitary Q (Function.update θ j t) 1 0 M) hU_ref
      HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) ρ_ref).exp_val H)
        (deriv ρ_ref j) (θ j) := by
    intro ρ_ref j U hU
    have hpd := product_formula_deriv H (0 : HermitianMat (QubitVec n) ℂ) Q θ (1 : ℝ) (by omega : 0 < 1) U_ref hU_ref ρ_ref j
    dsimp only at hpd
    have hE0 : unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 / ((1 : ℕ) : ℝ)) = 1 := by
      unfold unitaryEvol; simp [HermitianMat.mat_zero]
    have hfn_eq : (fun t : ℝ => (unitaryConjState
        ((unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 / ((1 : ℕ) : ℝ)) *
          pauliRotProd Q (Function.update θ j t) (1 / ((1 : ℕ) : ℝ)) 0 M) ^ 1 * U_ref)
        (Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
          (unitaryEvol_unitary _ _) (pauliRotProd_unitary _ _ _ _ _)) 1) hU_ref) ρ_ref).exp_val H) =
        (fun t : ℝ => (unitaryConjState (U t) (hU t) ρ_ref).exp_val H) := by
      funext t
      have hUeq : (unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 / ((1 : ℕ) : ℝ)) *
          pauliRotProd Q (Function.update θ j t) (1 / ((1 : ℕ) : ℝ)) 0 M) ^ 1 * U_ref = U t := by
        rw [hE0, Matrix.one_mul, pow_one]; simp [U]
      have hgen : ∀ (A B : Matrix (QubitVec n) (QubitVec n) ℂ) (hA : A ∈ Matrix.unitaryGroup _ ℂ)
          (hB : B ∈ Matrix.unitaryGroup _ ℂ), A = B →
          unitaryConjState A hA ρ_ref = unitaryConjState B hB ρ_ref := by rintro A _ hA hB rfl; rfl
      rw [hgen _ _ _ _ hUeq]
    rw [hfn_eq] at hpd
    refine hpd.congr_deriv ?_
    have hupd : Function.update θ j (θ j) = θ := Function.update_eq_self j θ
    have hρeq : unitaryConjState
        ((unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 / ((1 : ℕ) : ℝ)) *
          pauliRotProd Q (Function.update θ j (θ j)) (1 / ((1 : ℕ) : ℝ)) 0 M) ^ 1 * U_ref)
        (Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
          (unitaryEvol_unitary _ _) (pauliRotProd_unitary _ _ _ _ _)) 1) hU_ref) ρ_ref =
        unitaryConjState U₀ hU₀ ρ_ref := by
      have hUeq : (unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 / ((1 : ℕ) : ℝ)) *
          pauliRotProd Q (Function.update θ j (θ j)) (1 / ((1 : ℕ) : ℝ)) 0 M) ^ 1 * U_ref = U₀ := by
        rw [hE0, Matrix.one_mul, pow_one, hupd]; simp [U₀]
      have hgen : ∀ (A B : Matrix (QubitVec n) (QubitVec n) ℂ) (hA : A ∈ Matrix.unitaryGroup _ ℂ)
          (hB : B ∈ Matrix.unitaryGroup _ ℂ), A = B →
          unitaryConjState A hA ρ_ref = unitaryConjState B hB ρ_ref := by rintro A _ hA hB rfl; rfl
      exact hgen _ _ _ _ hUeq
    unfold probExpect
    rw [Fin.sum_univ_one]
    have hunif1 : (ProbDistribution.uniform (α := Fin 1) 0 : ℝ) = 1 := by simp [ProbDistribution.uniform]
    have hV0 : (unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 / ((1 : ℕ) : ℝ)) *
        pauliRotProd Q (Function.update θ j (θ j)) (1 / ((1 : ℕ) : ℝ)) 0 M) ^ (1 - 1 - 0) *
        unitaryEvol (0 : HermitianMat (QubitVec n) ℂ) (1 / ((1 : ℕ) : ℝ)) = 1 := by
      rw [hE0]; simp
    have hconj1 : ∀ D : HermitianMat (QubitVec n) ℂ, unitaryConjHerm (1 : Matrix (QubitVec n) (QubitVec n) ℂ) D = D := by
      intro D; apply HermitianMat.ext; simp [unitaryConjHerm]
    dsimp only
    rw [Fin.val_zero, hunif1, one_mul, one_mul, hρeq, hV0, hconj1]
    simp [deriv, W_of]
  refine ⟨hPart1, ?_⟩
  intro K_p PathDraw multiDist
  have hKp1 : 1 ≤ K_p := le_max_left 1 _
  have hM1 : 1 ≤ M := by omega
  have hMK : 2 ≤ M * K_p := by nlinarith
  let eIdx : (Fin M × Fin K_p) ≃ Fin (M * K_p) := finProdFinEquiv
  have hLpos : 0 < L := div_pos hlam' hε
  have hδ2_pos : 0 < δ / 2 := by positivity
  have hδ2_lt : δ / 2 < 1 / 2 := by linarith
  have hex_prot : ∀ (draws : ∀ j : Fin M, PathDraw j),
      ∃ (prot : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2),
        (∀ τ : prot.Transcript,
          CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n ∧
          (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
            2 * constC * (max 1 (12 * L)) ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog (4 * (M * K_p : ℝ) / δ)) ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ / 2 ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ j : Fin M,
              |CostedBatchProtocol.transcriptOut τ j -
                ((K_p : ℝ)⁻¹) * ∑ q : Fin K_p,
                  3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
                    gradDir H ρ (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q)))| ≤ ε / 2) := by
    intro draws
    let P_samp : Fin (M * K_p) → PauliString n := fun idx =>
      let jq := eIdx.symm idx
      finitePathPauli4 ap hr_lo hr_hi b_coin jq.1 (draws jq.1 jq.2)
    let β_draw : Fin M → Fin (M * K_p) → ℝ := fun j idx =>
      let jq := eIdx.symm idx
      if jq.1 = j then ((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin jq.1 (draws jq.1 jq.2)) else 0
    have hβ_row : ∀ j : Fin M, ∑ idx : Fin (M * K_p), |β_draw j idx| ≤ 6 := by
      intro j
      rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
      have hterm : ∀ j' : Fin M, ∀ q : Fin K_p,
          |β_draw j (eIdx (j', q))| =
            if j' = j then |((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin j' (draws j' q))| else 0 := by
        intro j' q; dsimp only [β_draw]; rw [Equiv.symm_apply_apply]; split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        have hKp_inv_pos : (0 : ℝ) < (K_p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < K_p))
        calc ∑ q : Fin K_p, |((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q))|
            ≤ ∑ _q : Fin K_p, ((K_p : ℝ)⁻¹) * 3 := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [abs_mul, abs_mul, abs_of_pos hKp_inv_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
              have hs := finitePathSign4_abs_le_one ap hr_lo hr_hi hr_prod b_coin j (draws j q)
              nlinarith
          _ = 3 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
          _ ≤ 6 := by norm_num
      · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [hj']
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hrank_le : (pauliCommMatrix P_samp).rank / 2 ≤ d₀ := by
      have hspan : ∀ idx : Fin (M * K_p), ∃ S : Finset (Fin M),
          pauliToSympVec (P_samp idx) = ∑ i ∈ S, pauliToSympVec (Q i) := fun idx =>
        finitePathPauli4_in_symp_span ap hr_lo hr_hi hr_prod b_coin (eIdx.symm idx).1 (draws _ _)
      choose S_of hS_of using hspan
      let A_mat : Matrix (Fin (M * K_p)) (Fin M) (ZMod 2) :=
        Matrix.of fun idx i => if i ∈ S_of idx then 1 else 0
      have hcomb : ∀ idx : Fin (M * K_p),
          pauliToSympVec (P_samp idx) = ∑ i : Fin M, A_mat idx i • pauliToSympVec (Q i) := fun idx => by
        rw [hS_of idx]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (S_of idx))]
        · refine Finset.sum_congr rfl fun i hi => by simp [A_mat, hi]
        · intro i _ hi; simp [A_mat, hi]
      have hrl := (pauli_product_comm_rank_le Q P_samp A_mat hcomb).2.1
      exact Nat.div_le_div_right hrl
    obtain ⟨B, rawProt, hB2, hcp, hq2n, _, hacc⟩ :=
      htrial hMK h0 c P_H hlam P_samp β_draw (β := 6) (by norm_num) hβ_row
        (ε := ε / 2) (δ := δ / 2) (by positivity) hδ2_pos hδ2_lt
    refine ⟨costedLiftBatch hB2 rawProt, fun τ => ?_, fun ρ => ?_⟩
    · obtain ⟨τ₀, hc0, hq0⟩ := costedLiftBatch_resources hB2 rawProt τ
      refine ⟨hq0 ▸ hq2n τ₀, ?_⟩
      rw [hc0]
      have h1 := hcp τ₀
      have hL12 : (6 : ℝ) * (lamH / (ε / 2)) = 12 * L := by dsimp only [L]; field_simp [hε.ne']; ring
      have hdiv4 : 2 * ((M * K_p : ℕ) : ℝ) / (δ / 2) = 4 * (M * K_p : ℝ) / δ := by
        push_cast; field_simp [hδ0.ne']; ring
      have hlog_d : paperLog (2 + (((pauliCommMatrix P_samp).rank / 2 : ℕ) : ℝ)) ≤ paperLog (2 + (d₀ : ℝ)) :=
        WUP.Foundations.paperLog_mono (by positivity) (by gcongr)
      rw [hL12, hdiv4] at h1
      have hnn : 0 ≤ 2 * constC * (max 1 (12 * L)) ^ 4 * paperLog (4 * (M * K_p : ℝ) / δ) := by
        have := (paperLog_ge_one (4 * (M * K_p : ℝ) / δ)).trans' zero_le_one
        have : (0 : ℝ) ≤ max 1 (12 * L) := le_trans zero_le_one (le_max_left _ _)
        positivity
      calc (CostedBatchProtocol.transcriptCopies τ₀ : ℝ)
          ≤ 2 * constC * (max 1 (12 * L)) ^ 4 *
              paperLog (2 + (((pauliCommMatrix P_samp).rank / 2 : ℕ) : ℝ)) *
              paperLog (4 * (M * K_p : ℝ) / δ) := h1
        _ ≤ 2 * constC * (max 1 (12 * L)) ^ 4 * paperLog (2 + (d₀ : ℝ)) *
              paperLog (4 * (M * K_p : ℝ) / δ) := by
            have := mul_le_mul_of_nonneg_left hlog_d hnn
            linarith
    · classical
      rw [costedLiftBatch_probEvent hB2 rawProt ρ (fun out => ∀ j : Fin M,
        |out j - ((K_p : ℝ)⁻¹) * ∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            gradDir H ρ (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q)))| ≤ ε / 2)]
      refine (hacc ρ).trans (probEvent_mono _ fun τ hτ j => ?_)
      have hsum_j : ∑ idx : Fin (M * K_p), β_draw j idx * gradDir H ρ (pauliHerm (P_samp idx)) =
          ((K_p : ℝ)⁻¹) * ∑ q : Fin K_p,
            3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
              gradDir H ρ (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q))) := by
        rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
        have hterm : ∀ j' : Fin M, ∀ q : Fin K_p,
            β_draw j (eIdx (j', q)) * gradDir H ρ (pauliHerm (P_samp (eIdx (j', q)))) =
              if j' = j then ((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin j' (draws j' q)) *
                gradDir H ρ (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j' (draws j' q))) else 0 := by
          intro j' q; dsimp only [β_draw, P_samp]; rw [Equiv.symm_apply_apply]; split_ifs <;> ring
        simp_rw [hterm]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [hj']
        · intro h; exact (h (Finset.mem_univ j)).elim
      dsimp only [H] at hsum_j
      simpa [H, hsum_j] using hτ j
  choose protOf hprot_res hprot_acc using hex_prot
  refine ⟨2, protOf, le_rfl, hprot_res, fun ρ_ref => ?_⟩
  intro ρ
  let σ : MState (QubitVec (n + 1)) := liftFlagState (revShiftFlagState c P_H hlam ρ)
  have hhoeff := finitePath_hoeffding_simultaneous hM1 hKp1 ap hr_lo hr_hi hr_prod b_coin σ (ε_mc := ε / (4 * lamH))
    (by positivity)
  have hmc_fail : 2 * (M : ℝ) * Real.exp (-2 * (K_p : ℝ) * (ε / (4 * lamH)) ^ 2 / 36) ≤ δ / 2 := by
    have h4Md : 1 < 4 * (M : ℝ) / δ := by
      rw [one_lt_div hδ0]
      have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      linarith
    have hlog_pos : 0 < Real.log (4 * (M : ℝ) / δ) := Real.log_pos h4Md
    have hKp_ge : 576 * L ^ 2 * Real.log (4 * (M : ℝ) / δ) ≤ (K_p : ℝ) := by
      have h1 : (Nat.ceil (576 * L ^ 2 * Real.log (4 * (M : ℝ) / δ)) : ℝ) ≤ (K_p : ℝ) :=
        Nat.cast_le.mpr (le_max_right 1 _)
      exact (Nat.le_ceil _).trans h1
    have hexp_le : -2 * (K_p : ℝ) * (ε / (4 * lamH)) ^ 2 / 36 ≤ -Real.log (4 * (M : ℝ) / δ) := by
      have hcoef : 2 * (576 * L ^ 2 * Real.log (4 * (M : ℝ) / δ)) * (ε / (4 * lamH)) ^ 2 / 36 =
          2 * Real.log (4 * (M : ℝ) / δ) := by
        have hlam0 : lamH ≠ 0 := hlam'.ne'
        dsimp only [L]; field_simp [hlam0, hε.ne']; ring
      have hmul : 2 * (576 * L ^ 2 * Real.log (4 * (M : ℝ) / δ)) * (ε / (4 * lamH)) ^ 2 / 36 ≤
          2 * (K_p : ℝ) * (ε / (4 * lamH)) ^ 2 / 36 := by
        gcongr
      linarith
    calc 2 * (M : ℝ) * Real.exp (-2 * (K_p : ℝ) * (ε / (4 * lamH)) ^ 2 / 36)
        ≤ 2 * (M : ℝ) * Real.exp (-Real.log (4 * (M : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = 2 * (M : ℝ) * (4 * (M : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 2 := by
          have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hMne, hδ0.ne']; ring
  let GoodPath : (∀ j : Fin M, PathDraw j) → Prop := fun draws =>
    ∀ j : Fin M,
      |((K_p : ℝ)⁻¹) * (∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            gradDir H ρ (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q)))) -
        deriv ρ_ref j| ≤ ε / 2
  have hGoodPath_prob : 1 - δ / 2 ≤ probEvent multiDist GoodPath := by
    have hshift := (direct_reverse_shift_identity h0 c P_H hlam ρ).2.1
    have hlink : ∀ D : HermitianMat (QubitVec n) ℂ,
        lamH * σ.exp_val (liftFlagHerm (negYFlagOp D)) = gradDir H ρ D := fun D => by
      dsimp only [σ, lamH]
      rw [liftFlagState_exp_val, hshift D]
      exact mul_div_cancel₀ _ hlam.ne'
    refine (show 1 - δ / 2 ≤ 1 - 2 * (M : ℝ) * Real.exp (-2 * (K_p : ℝ) * (ε / (4 * lamH)) ^ 2 / 36) by linarith).trans
      (hhoeff.trans (probEvent_mono _ fun draws hdraws j => ?_))
    have hmul_eq : ((K_p : ℝ)⁻¹) * (∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            gradDir H ρ (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q)))) -
        deriv ρ_ref j =
        lamH * (((K_p : ℝ)⁻¹) * (∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q)))))) -
          σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))) := by
      dsimp only [deriv]
      rw [← hlink (unitaryConjHerm (W_of j) (pauliHerm (Q j)))]
      simp_rw [← hlink (pauliHerm _)]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hmul_eq, abs_mul, abs_of_pos hlam']
    have hprec' : (M : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) + 6 / ((2 ^ b_coin : ℕ) : ℝ) ≤
        ε / (4 * lamH) := hprec
    have hhalf : ε / (4 * lamH) + ε / (4 * lamH) = ε / (2 * lamH) := by ring
    have hsum_bd : ε / (4 * lamH) +
        ((M : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) + 6 / ((2 ^ b_coin : ℕ) : ℝ)) ≤
        ε / (2 * lamH) := by linarith
    have hj := (hdraws j).trans hsum_bd
    have hmul := mul_le_mul_of_nonneg_left hj hlam'.le
    have hrhs : lamH * (ε / (2 * lamH)) = ε / 2 := by
      have hlam_ne : lamH ≠ 0 := hlam'.ne'; field_simp [hlam_ne]
    linarith
  classical
  have hbind : probEvent multiDist GoodPath * (1 - δ / 2) ≤
      probEvent (probBindSigma multiDist (fun draws =>
        (protOf draws).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)))
        (fun p => ∀ j : Fin M, |CostedBatchProtocol.transcriptOut p.2 j - deriv ρ_ref j| ≤ ε) := by
    unfold probEvent
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_mul]
    refine Finset.sum_le_sum fun draws _ => ?_
    by_cases hg : GoodPath draws
    · rw [ite_eq_left hg]
      have hinner : (multiDist draws : ℝ) * (1 - δ / 2) ≤
          ∑ τ : (protOf draws).Transcript,
            if ∀ j : Fin M, |CostedBatchProtocol.transcriptOut τ j - deriv ρ_ref j| ≤ ε then
              (multiDist draws : ℝ) * ((protOf draws).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ) τ : ℝ)
            else 0 := by
        have hrew : ∑ τ : (protOf draws).Transcript,
              (if ∀ j : Fin M, |CostedBatchProtocol.transcriptOut τ j - deriv ρ_ref j| ≤ ε then
                (multiDist draws : ℝ) * ((protOf draws).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ) τ : ℝ)
              else 0) =
            (multiDist draws : ℝ) * probEvent ((protOf draws).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => ∀ j : Fin M, |CostedBatchProtocol.transcriptOut τ j - deriv ρ_ref j| ≤ ε) := by
          unfold probEvent; rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg multiDist draws)
        refine (hprot_acc draws ρ).trans (probEvent_mono _ fun τ hτ j => ?_)
        have htri := abs_sub_le (CostedBatchProtocol.transcriptOut τ j)
          (((K_p : ℝ)⁻¹) * ∑ q : Fin K_p,
            3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
              gradDir H ρ (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q))))
          (deriv ρ_ref j)
        linarith [hτ j, hg j]
      exact hinner
    · rw [ite_eq_right hg, zero_mul]
      refine Finset.sum_nonneg fun τ _ => ?_
      split_ifs
      · exact prob_nonneg _ _
      · exact le_rfl
  have h1nn : 0 ≤ 1 - δ / 2 := by linarith
  have hle1 : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith [sq_nonneg δ]
  exact hle1.trans ((mul_le_mul_of_nonneg_right hGoodPath_prob h1nn).trans hbind)

/-- **Multi-Step (`R ≥ 1`) Finite-Precision Product-Formula Two-Stage Theorem (`PATH`,
    `app_extensions.tex:262–331`):**
    Combines BOTH finite-precision dyadic samplers:
    - `dyadicUnifStepDist R hR b_step` (`u ↦ u % R`, step-draw TV error `≤ R / 2^{b_step}`), AND
    - `finitePathJointDist` (4-branch positive/negative-part `b_coin`-bit dyadic path sampler,
      ZERO equality-to-zero test, operator-norm bias `≤ M (6 δ_a + 120 / 2^{b_coin}) + 6 / 2^{b_coin}`),
    with the state-independent two-stage residual-amplified gradient protocol (`TwoStageGradProtocol`
    from `cor_adapt_uccsd_core_pauli_of_tomo pauliTomoOracle`), proving simultaneously for EVERY
    reference state `ψ_ref`:
    1. Exact `HasDerivAt` for every `j : Fin M` of the `R`-step product-formula energy;
    2. Deterministic `B ≤ 2` and `≤ 2 (n + 1) + a_H` live qubits across ALL transcripts;
    3. With operational probability `≥ 1 - δ` over the joint `(finite-precision path draws, Stage 1
       QPE calibration, Stage 2 dyadic-step residual-amplified tomography)`:
       - Exact query count `≤ O(L · x³ · log(2 + d₀) · log(M · K_p / δ))`,
       - Simultaneous accuracy `≤ ε` across ALL `M` exact derivatives `∂_{θ_j} E`, explicitly
         accounting for step-draw TV bias (`≤ ε / 4`) + path precision bias (`≤ ε / 8`) +
         path Monte Carlo error (`≤ ε / 8`) + two-stage tomography error (`≤ ε / 2`)! -/
theorem finite_precision_product_formula_two_stage
    {n M R a_H : ℕ} (hM : 2 ≤ M) (hR : 0 < R)
    (H H₀ : HermitianMat (QubitVec n) ℂ) {lamH T : ℝ} (hlam : 0 < lamH) (hT : 0 < T)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ (T / (R : ℝ)) r ℓ ≤ r i)
    (U_ref : Matrix (QubitVec n) (QubitVec n) ℂ) (hU_ref : U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {ε δ δ_a : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (ap : FinitePathApprox Q θ (T / (R : ℝ)) r δ_a) (b_coin b_step : ℕ)
    (hprec_path : (M : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) + 6 / ((2 ^ b_coin : ℕ) : ℝ) ≤
      ε / (8 * (lamH * T)))
    (hprec_step : ((R : ℝ) / ((2 ^ b_step : ℕ) : ℝ)) * (lamH * T) ≤ ε / 4) :
    let h := T / (R : ℝ)
    let S₀ := unitaryEvol H₀ h * pauliRotProd Q θ h 0 M
    let hU₀ : S₀ ^ R * U_ref ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
        (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q θ h 0 M)) R) hU_ref
    let V_s : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun s =>
      S₀ ^ (R - 1 - s.val) * unitaryEvol H₀ h
    let hV_s : ∀ s : Fin R, V_s s ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun _s =>
      Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
        (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q θ h 0 M)) _) (unitaryEvol_unitary H₀ h)
    let W_of : Fin M → Matrix (QubitVec n) (QubitVec n) ℂ := fun j =>
      pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
    let deriv : Ket (QubitVec n) → Fin M → ℝ := fun ψ_ref j =>
      let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU₀ ψ_ref
      T * probExpect (finUniformDist R hR) (fun s =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))
    let L := lamH * T / ε
    let d₀ : ℕ := (pauliCommMatrix Q).rank / 2
    let K_p : ℕ := max 1 (Nat.ceil (2304 * L ^ 2 * Real.log (4 * (M : ℝ) / δ)))
    let PathDraw : Fin M → Type := fun j => Fin K_p → ((Fin (M - 1 - j.val) → Fin 4) × Bool)
    let multiDist : ProbDistribution (∀ j : Fin M, PathDraw j) :=
      probProdPi fun j => probProdPi fun _ : Fin K_p =>
        finitePathJointDist ap hr_lo hr_hi hr_prod b_coin j
    -- (1) Exact `HasDerivAt` for every reference state `ψ_ref` and `j : Fin M`
    (∀ (ψ_ref : Ket (QubitVec n)) (j : Fin M),
      let S : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t =>
        unitaryEvol H₀ h * pauliRotProd Q (Function.update θ j t) h 0 M
      let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t => S t ^ R * U_ref
      let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun t =>
        Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
          (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q (Function.update θ j t) h 0 M)) R) hU_ref
      HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) (MState.pure ψ_ref)).exp_val H)
        (deriv ψ_ref j) (θ j)) ∧
    -- (2) Finite-precision path & dyadic-step two-stage residual-amplified protocol
    ∃ (protOf : (∀ j : Fin M, PathDraw j) → TwoStageGradProtocol n (Fin M → ℝ)),
      (∀ draws (τ : (protOf draws).Transcript),
        (protOf draws).batchSize τ ≤ 2 ∧
        (protOf draws).liveQubits τ ≤ 2 * (n + 1) + a_H) ∧
      ∀ (ψ_ref : Ket (QubitVec n)),
        let ψ := unitaryMulKet (S₀ ^ R * U_ref) hU₀ ψ_ref
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        1 - δ ≤ probEvent (probBindSigma multiDist (fun draws =>
          (protOf draws).runLaw U_H hBE_H.1 (dyadicUnifStepDist R hR b_step) V_s hV_s ψ))
          (fun p =>
            ((protOf p.1).totalQueries p.2 : ℝ) ≤
              (25500000 * (1 + pauliTomoOracle.constC)) * (6 : ℝ) ^ 5 * L * x ^ 3 *
                paperLog (2 + (d₀ : ℝ)) * paperLog (2 * (M * K_p : ℝ) / δ) ∧
            ∀ j : Fin M, |(protOf p.1).output p.2 j - deriv ψ_ref j| ≤ ε) := by
  intro h S₀ hU₀ V_s hV_s W_of deriv L d₀ K_p PathDraw multiDist
  -- Part 1: Exact `HasDerivAt` directly from `product_formula_deriv`
  have hPart1 : ∀ (ψ_ref : Ket (QubitVec n)) (j : Fin M),
      let S : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t =>
        unitaryEvol H₀ h * pauliRotProd Q (Function.update θ j t) h 0 M
      let U : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t => S t ^ R * U_ref
      let hU : ∀ t, U t ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun t =>
        Submonoid.mul_mem _ (Submonoid.pow_mem _ (Submonoid.mul_mem _
          (unitaryEvol_unitary H₀ h) (pauliRotProd_unitary Q (Function.update θ j t) h 0 M)) R) hU_ref
      HasDerivAt (fun t : ℝ => (unitaryConjState (U t) (hU t) (MState.pure ψ_ref)).exp_val H)
        (deriv ψ_ref j) (θ j) := by
    intro ψ_ref j S U hU
    have hpd := product_formula_deriv H H₀ Q θ T hR U_ref hU_ref (MState.pure ψ_ref) j
    dsimp only at hpd
    refine hpd.congr_deriv ?_
    have hupd : Function.update θ j (θ j) = θ := Function.update_eq_self j θ
    have hpure : unitaryConjState (S₀ ^ R * U_ref) hU₀ (MState.pure ψ_ref) =
        MState.pure (unitaryMulKet (S₀ ^ R * U_ref) hU₀ ψ_ref) :=
      unitaryConjState_pure (S₀ ^ R * U_ref) hU₀ ψ_ref
    have hUeq : (unitaryEvol H₀ (T / (R : ℝ)) * pauliRotProd Q (Function.update θ j (θ j)) (T / (R : ℝ)) 0 M) ^ R * U_ref =
        S₀ ^ R * U_ref := by rw [hupd]
    have hgen : ∀ (A B : Matrix (QubitVec n) (QubitVec n) ℂ) (hA : A ∈ Matrix.unitaryGroup _ ℂ)
        (hB : B ∈ Matrix.unitaryGroup _ ℂ), A = B →
        unitaryConjState A hA (MState.pure ψ_ref) = unitaryConjState B hB (MState.pure ψ_ref) := by
      rintro A _ hA hB rfl; rfl
    have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
    have hunif_eq : ∀ s : Fin R, (ProbDistribution.uniform (α := Fin R) s : ℝ) = (finUniformDist R hR s : ℝ) := fun s => by
      rw [finUniformDist_apply hR s]; simp [ProbDistribution.uniform]
    dsimp only [deriv]
    unfold probExpect
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hunif_eq s, hgen _ _ _ hU₀ hUeq, hpure, hupd]
  refine ⟨hPart1, ?_⟩
  have hKp1 : 1 ≤ K_p := le_max_left 1 _
  have hM1 : 1 ≤ M := by omega
  have hMK : 2 ≤ M * K_p := by nlinarith
  let eIdx : (Fin M × Fin K_p) ≃ Fin (M * K_p) := finProdFinEquiv
  have hLpos : 0 < L := by dsimp only [L]; positivity
  have hδ2_pos : 0 < δ / 2 := by positivity
  have hδ2_lt : δ / 2 < 1 / 2 := by linarith
  let p_step : ProbDistribution (Fin R) := dyadicUnifStepDist R hR b_step
  -- Build a state-independent `TwoStageGradProtocol` for each finite-precision path realization `draws`
  have hex_prot : ∀ (draws : ∀ j : Fin M, PathDraw j),
      ∃ (P_prot : TwoStageGradProtocol n (Fin M → ℝ)),
        (∀ τ : P_prot.Transcript,
          P_prot.batchSize τ ≤ 2 ∧ P_prot.liveQubits τ ≤ 2 * (n + 1) + a_H) ∧
        ∀ (ψ : Ket (QubitVec n)),
          let E := (MState.pure ψ).exp_val H
          let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
          let x := max 1 (Δ * T / ε)
          1 - δ / 2 ≤ probEvent (P_prot.runLaw U_H hBE_H.1 p_step V_s hV_s ψ) (fun τ =>
            (P_prot.totalQueries τ : ℝ) ≤
              (25500000 * (1 + pauliTomoOracle.constC)) * (6 : ℝ) ^ 5 * L * x ^ 3 *
                paperLog (2 + (d₀ : ℝ)) * paperLog (2 * (M * K_p : ℝ) / δ) ∧
            ∀ j : Fin M,
              |P_prot.output τ j -
                ((K_p : ℝ)⁻¹) * ∑ q : Fin K_p,
                  3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
                    (T * probExpect p_step (fun s =>
                      gradDir H (MState.pure ψ)
                        (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q))))))| ≤
                ε / 2) := by
    intro draws
    let P_samp : Fin (M * K_p) → PauliString n := fun idx =>
      let jq := eIdx.symm idx
      finitePathPauli4 ap hr_lo hr_hi b_coin jq.1 (draws jq.1 jq.2)
    let β_draw : Fin M → Fin (M * K_p) → ℝ := fun j idx =>
      let jq := eIdx.symm idx
      if jq.1 = j then ((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin jq.1 (draws jq.1 jq.2)) else 0
    have hβ_row : ∀ j : Fin M, ∑ idx : Fin (M * K_p), |β_draw j idx| ≤ 6 := by
      intro j
      rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
      have hterm : ∀ j' : Fin M, ∀ q : Fin K_p,
          |β_draw j (eIdx (j', q))| =
            if j' = j then |((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin j' (draws j' q))| else 0 := by
        intro j' q; dsimp only [β_draw]; rw [Equiv.symm_apply_apply]; split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        have hKp_inv_pos : (0 : ℝ) < (K_p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < K_p))
        calc ∑ q : Fin K_p, |((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q))|
            ≤ ∑ _q : Fin K_p, ((K_p : ℝ)⁻¹) * 3 := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [abs_mul, abs_mul, abs_of_pos hKp_inv_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
              have hs := finitePathSign4_abs_le_one ap hr_lo hr_hi hr_prod b_coin j (draws j q)
              nlinarith
          _ = 3 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
          _ ≤ 6 := by norm_num
      · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [hj']
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hrank_le : (pauliCommMatrix P_samp).rank / 2 ≤ d₀ := by
      have hspan : ∀ idx : Fin (M * K_p), ∃ S : Finset (Fin M),
          pauliToSympVec (P_samp idx) = ∑ i ∈ S, pauliToSympVec (Q i) := fun idx =>
        finitePathPauli4_in_symp_span ap hr_lo hr_hi hr_prod b_coin (eIdx.symm idx).1 (draws _ _)
      choose S_of hS_of using hspan
      let A_mat : Matrix (Fin (M * K_p)) (Fin M) (ZMod 2) :=
        Matrix.of fun idx i => if i ∈ S_of idx then 1 else 0
      have hcomb : ∀ idx : Fin (M * K_p),
          pauliToSympVec (P_samp idx) = ∑ i : Fin M, A_mat idx i • pauliToSympVec (Q i) := fun idx => by
        rw [hS_of idx]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (S_of idx))]
        · refine Finset.sum_congr rfl fun i hi => by simp [A_mat, hi]
        · intro i _ hi; simp [A_mat, hi]
      have hrl := (pauli_product_comm_rank_le Q P_samp A_mat hcomb).2.1
      exact Nat.div_le_div_right hrl
    obtain ⟨P_prot, hdet, hacc⟩ :=
      cor_adapt_uccsd_core_pauli_of_tomo pauliTomoOracle hMK H hlam U_H hBE_H P_samp p_step V_s hV_s
        hT β_draw (β := 6) (by norm_num) hβ_row hε hδ2_pos hδ2_lt
    refine ⟨P_prot, hdet, fun ψ => ?_⟩
    intro E Δ x
    refine (hacc ψ).trans (probEvent_mono _ fun τ hτ => ?_)
    have hdiv2 : ((M * K_p : ℕ) : ℝ) / (δ / 2) = 2 * (M * K_p : ℝ) / δ := by
      push_cast; field_simp [hδ0.ne']
    have hlog_d : paperLog (2 + (((pauliCommMatrix P_samp).rank / 2 : ℕ) : ℝ)) ≤ paperLog (2 + (d₀ : ℝ)) :=
      WUP.Foundations.paperLog_mono (by positivity) (by gcongr)
    have hq_nn : 0 ≤ (25500000 * (1 + pauliTomoOracle.constC)) * (6 : ℝ) ^ 5 * L * x ^ 3 *
        paperLog (2 * (M * K_p : ℝ) / δ) := by
      have hC := pauliTomoOracle.constC_pos
      have hx1 : (1 : ℝ) ≤ x := le_max_left _ _
      have hlg := (paperLog_ge_one (2 * (M * K_p : ℝ) / δ)).trans' zero_le_one
      positivity
    refine ⟨?_, fun j => ?_⟩
    · have hq0 := hτ.1
      rw [hdiv2] at hq0
      calc (P_prot.totalQueries τ : ℝ)
          ≤ (25500000 * (1 + pauliTomoOracle.constC)) * (6 : ℝ) ^ 5 * L * x ^ 3 *
              paperLog (2 + (((pauliCommMatrix P_samp).rank / 2 : ℕ) : ℝ)) *
              paperLog (2 * (M * K_p : ℝ) / δ) := hq0
        _ ≤ (25500000 * (1 + pauliTomoOracle.constC)) * (6 : ℝ) ^ 5 * L * x ^ 3 *
              paperLog (2 + (d₀ : ℝ)) * paperLog (2 * (M * K_p : ℝ) / δ) := by
            have := mul_le_mul_of_nonneg_left hlog_d hq_nn
            linarith
    · have hsum_j : ∑ idx : Fin (M * K_p), β_draw j idx * (T * probExpect p_step (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (pauliHerm (P_samp idx))))) =
          ((K_p : ℝ)⁻¹) * ∑ q : Fin K_p,
            3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
              (T * probExpect p_step (fun s =>
                gradDir H (MState.pure ψ)
                  (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q)))))) := by
        rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
        have hterm : ∀ j' : Fin M, ∀ q : Fin K_p,
            β_draw j (eIdx (j', q)) * (T * probExpect p_step (fun s =>
                gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (pauliHerm (P_samp (eIdx (j', q))))))) =
              if j' = j then ((K_p : ℝ)⁻¹) * (3 * finitePathSign4 ap hr_lo hr_hi b_coin j' (draws j' q)) *
                (T * probExpect p_step (fun s =>
                  gradDir H (MState.pure ψ)
                    (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j' (draws j' q))))))
              else 0 := by
          intro j' q; dsimp only [β_draw, P_samp]; rw [Equiv.symm_apply_apply]; split_ifs <;> ring
        simp_rw [hterm]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [hj']
        · intro h; exact (h (Finset.mem_univ j)).elim
      simpa [hsum_j] using hτ.2 j
  choose protOf hprot_det hprot_acc using hex_prot
  refine ⟨protOf, hprot_det, fun ψ_ref => ?_⟩
  intro ψ E Δ x
  -- Apply `finitePath_hoeffding_simultaneous` to the exact `r = 0` dyadic-step flag state `σ`
  let σ : MState (QubitVec (n + 1)) := ampSuffixState U_H hBE_H.1 p_step V_s hV_s 0 ψ
  have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
  have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
  have hSigma0 : ∀ D : HermitianMat (QubitVec n) ℂ,
      lamH * (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ 0))).exp_val (negYFlagOp D) =
        gradDir H (MState.pure ψ) D := fun D => by
    rw [partialTraceAncilla_exp_val]
    by_cases hΔ0 : Δ = 0
    · have h0 := (hAA.2.2 0 D).2.2 hΔ0
      rw [h0.1, h0.2, mul_zero]
    · have hΔ_pos : 0 < Δ := lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hΔ0)
      have h1 := (hAA.2.2 0 D).2.1 hΔ_pos
      have hsin := hAA.2.1.2.2.2.2.2
      rw [h1]
      have hmul1 : Real.pi * ((2 * 0 + 1 : ℕ) : ℝ) * (Real.arcsin (Δ / lamH) / Real.pi) =
          Real.pi * (Real.arcsin (Δ / lamH) / Real.pi) := by push_cast; ring
      rw [hmul1, hsin]
      dsimp only [Δ, E] at hΔ_pos ⊢
      field_simp [hlam.ne', hΔ_pos.ne']
  have hcommon := grad_common_suffix_identity H (MState.pure ψ)
    (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hBE_H.1 ψ 0)))
    lamH T hSigma0 p_step V_s hV_s
  have hlink : ∀ D : HermitianMat (QubitVec n) ℂ,
      T * lamH * σ.exp_val (liftFlagHerm (negYFlagOp D)) =
        T * probExpect p_step (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) D)) := fun D => by
    dsimp only [σ, ampSuffixState]
    rw [liftFlagState_exp_val, hcommon D]
  have hhoeff := finitePath_hoeffding_simultaneous hM1 hKp1 ap hr_lo hr_hi hr_prod b_coin σ
    (ε_mc := ε / (8 * (lamH * T))) (by positivity)
  have hmc_fail : 2 * (M : ℝ) * Real.exp (-2 * (K_p : ℝ) * (ε / (8 * (lamH * T))) ^ 2 / 36) ≤ δ / 2 := by
    have h4Md : 1 < 4 * (M : ℝ) / δ := by
      rw [one_lt_div hδ0]
      have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      linarith
    have hlog_pos : 0 < Real.log (4 * (M : ℝ) / δ) := Real.log_pos h4Md
    have hKp_ge : 2304 * L ^ 2 * Real.log (4 * (M : ℝ) / δ) ≤ (K_p : ℝ) := by
      have h1 : (Nat.ceil (2304 * L ^ 2 * Real.log (4 * (M : ℝ) / δ)) : ℝ) ≤ (K_p : ℝ) :=
        Nat.cast_le.mpr (le_max_right 1 _)
      exact (Nat.le_ceil _).trans h1
    have hexp_le : -2 * (K_p : ℝ) * (ε / (8 * (lamH * T))) ^ 2 / 36 ≤ -Real.log (4 * (M : ℝ) / δ) := by
      have hcoef : 2 * (2304 * L ^ 2 * Real.log (4 * (M : ℝ) / δ)) * (ε / (8 * (lamH * T))) ^ 2 / 36 =
          2 * Real.log (4 * (M : ℝ) / δ) := by
        dsimp only [L]; field_simp [hlam.ne', hT.ne', hε.ne']; ring
      have hmul : 2 * (2304 * L ^ 2 * Real.log (4 * (M : ℝ) / δ)) * (ε / (8 * (lamH * T))) ^ 2 / 36 ≤
          2 * (K_p : ℝ) * (ε / (8 * (lamH * T))) ^ 2 / 36 := by
        gcongr
      linarith
    calc 2 * (M : ℝ) * Real.exp (-2 * (K_p : ℝ) * (ε / (8 * (lamH * T))) ^ 2 / 36)
        ≤ 2 * (M : ℝ) * Real.exp (-Real.log (4 * (M : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = 2 * (M : ℝ) * (4 * (M : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 2 := by
          have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hMne, hδ0.ne']; ring
  -- Step-draw TV error bound for each `j : Fin M`: `≤ ε / 4`
  have hstep_bias : ∀ j : Fin M,
      |T * probExpect p_step (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j))))) -
        deriv ψ_ref j| ≤ ε / 4 := fun j => by
    dsimp only [deriv]
    rw [← mul_sub, abs_mul, abs_of_pos hT]
    have hf_bd : ∀ s : Fin R,
        |gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j))))| ≤ lamH := fun s => by
      have hD_norm : ‖(unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j)))).mat‖ ≤ 1 := by
        have hW_u : W_of j ∈ Matrix.unitaryGroup (QubitVec n) ℂ := pauliRotProd_unitary _ _ _ _ _
        have hU_prod : V_s s * (W_of j * pauliMat (Q j) * (W_of j)ᴴ) * (V_s s)ᴴ ∈
            Matrix.unitaryGroup (QubitVec n) ℂ := by
          have hWd : (W_of j)ᴴ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
            simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hW_u
          have hVd : (V_s s)ᴴ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
            simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp (hV_s s)
          exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hV_s s)
            (Submonoid.mul_mem _ (Submonoid.mul_mem _ hW_u (pauliMat_unitary (Q j))) hWd)) hVd
        exact l2_opNorm_unitary_le_one_core hU_prod
      exact (gradDir_abs_le_Delta_of_norm_le_one H ψ _ hD_norm).trans hΔ_le
    have hpe := probExpect_dyadicUnifStepDist_sub_unif_le R hR b_step
      (fun s => gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))
      hf_bd
    calc T * |probExpect p_step _ - probExpect (finUniformDist R hR) _|
        ≤ T * (((R : ℝ) / ((2 ^ b_step : ℕ) : ℝ)) * lamH) := mul_le_mul_of_nonneg_left hpe hT.le
      _ = ((R : ℝ) / ((2 ^ b_step : ℕ) : ℝ)) * (lamH * T) := by ring
      _ ≤ ε / 4 := hprec_step
  -- Combine path MC (`≤ ε / 8`) + path bias (`≤ ε / 8`) + step TV (`≤ ε / 4`) -> `GoodPath` error `≤ ε / 2`!
  let GoodPath : (∀ j : Fin M, PathDraw j) → Prop := fun draws =>
    ∀ j : Fin M,
      |((K_p : ℝ)⁻¹) * (∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            (T * probExpect p_step (fun s =>
              gradDir H (MState.pure ψ)
                (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q))))))) -
        deriv ψ_ref j| ≤ ε / 2
  have hGoodPath_prob : 1 - δ / 2 ≤ probEvent multiDist GoodPath := by
    refine (show 1 - δ / 2 ≤ 1 - 2 * (M : ℝ) * Real.exp (-2 * (K_p : ℝ) * (ε / (8 * (lamH * T))) ^ 2 / 36) by linarith).trans
      (hhoeff.trans (probEvent_mono _ fun draws hdraws j => ?_))
    have hmul_eq : ((K_p : ℝ)⁻¹) * (∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            (T * probExpect p_step (fun s =>
              gradDir H (MState.pure ψ)
                (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q))))))) -
        T * probExpect p_step (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j))))) =
        (T * lamH) * (((K_p : ℝ)⁻¹) * (∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q)))))) -
          σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))) := by
      rw [← hlink (unitaryConjHerm (W_of j) (pauliHerm (Q j)))]
      simp_rw [← hlink (pauliHerm _)]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => by ring
    have hpath_le : |((K_p : ℝ)⁻¹) * (∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            (T * probExpect p_step (fun s =>
              gradDir H (MState.pure ψ)
                (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q))))))) -
        T * probExpect p_step (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j)))))| ≤ ε / 4 := by
      rw [hmul_eq, abs_mul, abs_of_pos (mul_pos hT hlam)]
      have hhalf : ε / (8 * (lamH * T)) + ε / (8 * (lamH * T)) = ε / (4 * (lamH * T)) := by ring
      have hsum_bd : ε / (8 * (lamH * T)) +
          ((M : ℝ) * (6 * δ_a + 120 / ((2 ^ b_coin : ℕ) : ℝ)) + 6 / ((2 ^ b_coin : ℕ) : ℝ)) ≤
          ε / (4 * (lamH * T)) := by linarith [hprec_path]
      have hj := (hdraws j).trans hsum_bd
      have hmul := mul_le_mul_of_nonneg_left hj (mul_pos hT hlam).le
      have hrhs : T * lamH * (ε / (4 * (lamH * T))) = ε / 4 := by
        field_simp [hlam.ne', hT.ne']
      linarith
    have htri := abs_sub_le
      (((K_p : ℝ)⁻¹) * ∑ q : Fin K_p,
        3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
          (T * probExpect p_step (fun s =>
            gradDir H (MState.pure ψ)
              (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q)))))))
      (T * probExpect p_step (fun s =>
        gradDir H (MState.pure ψ) (unitaryConjHerm (V_s s) (unitaryConjHerm (W_of j) (pauliHerm (Q j))))))
      (deriv ψ_ref j)
    linarith [hstep_bias j]
  -- Conditional probability lower bound via `probBindSigma`
  classical
  have hbind : probEvent multiDist GoodPath * (1 - δ / 2) ≤
      probEvent (probBindSigma multiDist (fun draws =>
        (protOf draws).runLaw U_H hBE_H.1 p_step V_s hV_s ψ))
        (fun p =>
          ((protOf p.1).totalQueries p.2 : ℝ) ≤
            (25500000 * (1 + pauliTomoOracle.constC)) * (6 : ℝ) ^ 5 * L * x ^ 3 *
              paperLog (2 + (d₀ : ℝ)) * paperLog (2 * (M * K_p : ℝ) / δ) ∧
          ∀ j : Fin M, |(protOf p.1).output p.2 j - deriv ψ_ref j| ≤ ε) := by
    unfold probEvent
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_mul]
    refine Finset.sum_le_sum fun draws _ => ?_
    by_cases hg : GoodPath draws
    · rw [ite_eq_left hg]
      have hrew : ∑ τ : (protOf draws).Transcript,
            (if ((protOf draws).totalQueries τ : ℝ) ≤
                (25500000 * (1 + pauliTomoOracle.constC)) * (6 : ℝ) ^ 5 * L * x ^ 3 *
                  paperLog (2 + (d₀ : ℝ)) * paperLog (2 * (M * K_p : ℝ) / δ) ∧
                ∀ j : Fin M, |(protOf draws).output τ j - deriv ψ_ref j| ≤ ε then
              (multiDist draws : ℝ) * ((protOf draws).runLaw U_H hBE_H.1 p_step V_s hV_s ψ τ : ℝ)
            else 0) =
          (multiDist draws : ℝ) * probEvent ((protOf draws).runLaw U_H hBE_H.1 p_step V_s hV_s ψ)
            (fun τ =>
              ((protOf draws).totalQueries τ : ℝ) ≤
                (25500000 * (1 + pauliTomoOracle.constC)) * (6 : ℝ) ^ 5 * L * x ^ 3 *
                  paperLog (2 + (d₀ : ℝ)) * paperLog (2 * (M * K_p : ℝ) / δ) ∧
              ∀ j : Fin M, |(protOf draws).output τ j - deriv ψ_ref j| ≤ ε) := by
        unfold probEvent; rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
      change (multiDist draws : ℝ) * (1 - δ / 2) ≤
          ∑ τ : (protOf draws).Transcript,
            if ((protOf draws).totalQueries τ : ℝ) ≤
                (25500000 * (1 + pauliTomoOracle.constC)) * (6 : ℝ) ^ 5 * L * x ^ 3 *
                  paperLog (2 + (d₀ : ℝ)) * paperLog (2 * (M * K_p : ℝ) / δ) ∧
                ∀ j : Fin M, |(protOf draws).output τ j - deriv ψ_ref j| ≤ ε then
              (multiDist draws : ℝ) * ((protOf draws).runLaw U_H hBE_H.1 p_step V_s hV_s ψ τ : ℝ)
            else 0
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg multiDist draws)
      refine (hprot_acc draws ψ).trans (probEvent_mono _ fun τ hτ => ⟨hτ.1, fun j => ?_⟩)
      have htri := abs_sub_le ((protOf draws).output τ j)
        (((K_p : ℝ)⁻¹) * ∑ q : Fin K_p,
          3 * finitePathSign4 ap hr_lo hr_hi b_coin j (draws j q) *
            (T * probExpect p_step (fun s =>
              gradDir H (MState.pure ψ)
                (unitaryConjHerm (V_s s) (pauliHerm (finitePathPauli4 ap hr_lo hr_hi b_coin j (draws j q)))))))
        (deriv ψ_ref j)
      linarith [hτ.2 j, hg j]
    · rw [ite_eq_right hg, zero_mul]
      refine Finset.sum_nonneg fun τ _ => ?_
      split_ifs
      · exact prob_nonneg _ _
      · exact le_rfl
  have h1nn : 0 ≤ 1 - δ / 2 := by linarith
  have hle1 : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith [sq_nonneg δ]
  exact hle1.trans ((mul_le_mul_of_nonneg_right hGoodPath_prob h1nn).trans hbind)

end FinitePrecisionProductFormula

/-! ## Section 3: Concrete `R = 3` Noncommuting Non-Dyadic Regression (`PATH`) -/

section PathRegression

/-- **Concrete `PATH` Regression (`R = 3`, noncommuting `X, Z`, non-dyadic angle `h θ₁ = 1/9`):**
    Exercises `n = 1, M = 2, R = 3, T = 1, h = 1/3, Q = ![X, Z], θ = ![0, 1/3]` with concrete rational
    approximations `ĉ = ![1, 161/162], ŝ = ![0, 1/9], r̂ = ![2783/1024, 1]` (`δ_a = 1/1024`), verifying:
    1. `h * θ 1 = 1 / 9` is strictly **non-dyadic** (`∀ k m : ℕ, (1 / 9 : ℝ) ≠ k / 2^m`);
    2. `Q 0 = X` and `Q 1 = Z` anticommute (`pauliSymplectic (Q 1) (Q 0) = 1`);
    3. Exact 4-branch dyadic path sampler (`b_coin = 12`) has operator-norm precision loss `< 1 / 12`
       across BOTH `j = 0` (`X`) and `j = 1` (`Z`), with `0 ≤ weight < 3` on EVERY branch;
    4. Exact `b_step = 8` dyadic uniform step draw over `R = 3` (`u ↦ u % 3`) has TV distance
       `≤ 3 / 256 < 1 / 64` from exact `finUniformDist 3`! -/
theorem regression_PATH_R3_XZ_nondyadic :
    let Q : Fin 2 → PauliString 1 := ![Fin.cons .X Fin.elim0, Fin.cons .Z Fin.elim0]
    let θ : Fin 2 → ℝ := ![0, 1 / 3]
    let h : ℝ := 1 / 3
    let r : Fin 2 → ℝ := ![Real.exp 1, 1]
    (∀ k m : ℕ, h * θ 1 ≠ (k : ℝ) / ((2 ^ m : ℕ) : ℝ)) ∧
    (pauliSymplectic (Q 1) (Q 0) = 1) ∧
    (∃ (hr_lo : ∀ i : Fin 2, 1 ≤ r i) (hr_hi : ∀ i : Fin 2, r i ≤ Real.exp 1)
       (hr_prod : ∀ i : Fin 2, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
       (ap : FinitePathApprox Q θ h r (1 / 1024)),
      ap.c_hat = ![1, 161 / 162] ∧ ap.s_hat = ![0, 1 / 9] ∧ ap.r_hat = ![2783 / 1024, 1] ∧
      (∀ j : Fin 2,
        let W_j := pauliRotProd Q θ h (j.val + 1) (2 - 1 - j.val)
        ‖(∑ bc : (Fin (2 - 1 - j.val) → Fin 4) × Bool,
            (((finitePathJointDist ap hr_lo hr_hi hr_prod 12 j bc : ℝ) *
              (3 * finitePathSign4 ap hr_lo hr_hi 12 j bc) : ℝ) : ℂ) •
              pauliMat (finitePathPauli4 ap hr_lo hr_hi 12 j bc)) -
          W_j * pauliMat (Q j) * W_jᴴ‖ < 1 / 12)) ∧
    (tvDist (dyadicUnifStepDist 3 (by omega) 8) (finUniformDist 3 (by omega)) < 1 / 64) := by
  intro Q θ h r
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Non-dyadic proof: `9 * k = 2^m` impossible since `3 ∣ 9` and `¬ (3 ∣ 2^m)`
    intro k m heq
    have h9 : h * θ 1 = 1 / 9 := by simp [h, θ]; norm_num
    rw [h9] at heq
    have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos m)
    have hmul : ((2 ^ m : ℕ) : ℝ) = (9 : ℝ) * (k : ℝ) := by
      have := (div_eq_div_iff (by norm_num : (9 : ℝ) ≠ 0) h2m_pos.ne').mp heq
      linarith
    have hnat : 2 ^ m = 9 * k := by exact_mod_cast hmul
    have h3dvd : 3 ∣ 2 ^ m := ⟨3 * k, by omega⟩
    have h3dvd2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h3dvd
    omega
  · -- (2) `pauliSymplectic Z X = 1`
    unfold pauliSymplectic
    rw [Fin.sum_univ_one]
    simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.cons_zero]
    decide
  · -- (3) Concrete rational `FinitePathApprox` at `δ_a = 1/1024`, `b_coin = 12`
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hr_lo : ∀ i : Fin 2, 1 ≤ r i := fun i => by fin_cases i <;> simp [r]
    have hr_hi : ∀ i : Fin 2, r i ≤ Real.exp 1 := fun i => by fin_cases i <;> simp [r]
    have hr_prod : ∀ i : Fin 2, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i := by
      intro i; fin_cases i
      · change ∏ ℓ ∈ pauliPathSucc Q 0, pauliPathP θ h r ℓ ≤ r 0
        have hsub : pauliPathSucc Q 0 ⊆ ({1} : Finset (Fin 2)) := by
          intro ℓ hℓ; have hlt := (Finset.mem_filter.mp hℓ).2.1
          fin_cases ℓ
          · simp at hlt
          · simp
        have h1' : 1 ≤ ∏ ℓ ∈ ({1} : Finset (Fin 2)) \ pauliPathSucc Q 0, pauliPathP θ h r ℓ :=
          one_le_prod_real _ fun ℓ _ => pauliPathP_ge_one θ h r ℓ (hr_lo ℓ)
        have h0' : 0 ≤ ∏ ℓ ∈ pauliPathSucc Q 0, pauliPathP θ h r ℓ :=
          Finset.prod_nonneg fun ℓ _ => le_trans zero_le_one (pauliPathP_ge_one θ h r ℓ (hr_lo ℓ))
        have hsd := Finset.prod_sdiff hsub (f := pauliPathP θ h r)
        have hP1 : pauliPathP θ h r 1 ≤ 2 := by
          unfold pauliPathP; simp only [r, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
          linarith [Real.abs_cos_le_one (h * θ 1), Real.abs_sin_le_one (h * θ 1)]
        have hsing : ∏ ℓ ∈ ({1} : Finset (Fin 2)), pauliPathP θ h r ℓ = pauliPathP θ h r 1 := by simp
        have hle : ∏ ℓ ∈ pauliPathSucc Q 0, pauliPathP θ h r ℓ ≤ pauliPathP θ h r 1 := by nlinarith
        simp only [r, Matrix.cons_val_zero]; linarith
      · change ∏ ℓ ∈ pauliPathSucc Q 1, pauliPathP θ h r ℓ ≤ r 1
        have hempty : pauliPathSucc Q 1 = ∅ := by
          ext ℓ; simp only [pauliPathSucc, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          intro hlt; omega
        rw [hempty, Finset.prod_empty]; simp [r]
    have hcos_err : |(161 / 162 : ℝ) - Real.cos (1 / 9)| ≤ 1 / 1024 := by
      have hcb := Real.cos_bound (show |(1 / 9 : ℝ)| ≤ 1 by norm_num)
      have h162 : (1 : ℝ) - (1 / 9 : ℝ) ^ 2 / 2 = 161 / 162 := by norm_num
      rw [h162, abs_sub_comm] at hcb
      have hnum : |(1 / 9 : ℝ)| ^ 4 * (5 / 96) ≤ 1 / 1024 := by norm_num
      linarith
    have hsin_err : |(1 / 9 : ℝ) - Real.sin (1 / 9)| ≤ 1 / 1024 := by
      have hsb := Real.sin_bound (show |(1 / 9 : ℝ)| ≤ 1 by norm_num)
      have htri := abs_sub_le (Real.sin (1 / 9) - (1 / 9 : ℝ)) (-(1 / 9 : ℝ) ^ 3 / 6) (0 : ℝ)
      have hrew : Real.sin (1 / 9) - (1 / 9 : ℝ) - (-(1 / 9 : ℝ) ^ 3 / 6) =
          Real.sin (1 / 9) - ((1 / 9 : ℝ) - (1 / 9 : ℝ) ^ 3 / 6) := by ring
      rw [sub_zero, hrew] at htri
      rw [abs_sub_comm]
      have hnum : |(1 / 9 : ℝ)| ^ 4 * (5 / 96) + |-(1 / 9 : ℝ) ^ 3 / 6| ≤ 1 / 1024 := by norm_num
      linarith
    have hr_err : |(2783 / 1024 : ℝ) - Real.exp 1| ≤ 1 / 1024 := by rw [abs_le]; constructor <;> linarith
    have h19 : h * θ 1 = 1 / 9 := by simp [h, θ]; norm_num
    let ap : FinitePathApprox Q θ h r (1 / 1024) :=
      { c_hat := ![1, 161 / 162]
        s_hat := ![0, 1 / 9]
        r_hat := ![2783 / 1024, 1]
        hδ_nn := by norm_num
        hδ_small := by norm_num
        hc := fun ℓ => by
          fin_cases ℓ
          · simp [h, θ]
          · change |(161 / 162 : ℝ) - Real.cos (h * θ 1)| ≤ 1 / 1024
            rw [h19]; exact hcos_err
        hs := fun ℓ => by
          fin_cases ℓ
          · simp [h, θ]
          · change |(1 / 9 : ℝ) - Real.sin (h * θ 1)| ≤ 1 / 1024
            rw [h19]; exact hsin_err
        hr := fun ℓ => by
          fin_cases ℓ
          · simpa [r] using hr_err
          · simp [r] }
    refine ⟨hr_lo, hr_hi, hr_prod, ap, rfl, rfl, rfl, fun j => ?_⟩
    have hb := finitePathJointDist_bias_norm_le ap hr_lo hr_hi hr_prod 12 j
    refine lt_of_le_of_lt hb ?_
    norm_num
  · -- (4) `tvDist ≤ 3 / 256 < 1 / 64`
    have htv := tvDist_dyadicUnifStepDist_le 3 (by omega) 8
    exact lt_of_le_of_lt htv (by norm_num)

end PathRegression

end

end WUP.ADAPTGradients
