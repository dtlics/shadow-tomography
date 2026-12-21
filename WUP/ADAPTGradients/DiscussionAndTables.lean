import WUP.UnconditionalMain

/-!
# Discussion Two-Tangent Example, Overview Derivations & Comparison-Table Deductions
(`WUP.ADAPTGradients.DiscussionAndTables`)

Closes Item 25 of the v26 verification ledger (`sec_discussion.tex:35–56`,
`sec_overview.tex:70–76, 239–247`, `app_extensions.tex:334–398, 466–495`):

1. **Section 1 — Discussion Two-Tangent Example (`sec_discussion.tex:35–56`):**
   For arbitrary `n : ℕ`, arbitrary pure state `φ : Ket (QubitVec n)`, arbitrary Pauli list
   `P : Fin M → PauliString n` beginning with `P ⟨0, _⟩ = I`, `H = λ_H Z₀`, appended generators
   `Y₀ ⊗ P_j`, and `|ψ_±⟩ = (cos(θ/2)|0⟩ ± sin(θ/2)|1⟩) ⊗ |φ⟩` with `sin θ = 2 / L` (`L = λ_H / ε ≥ 2`):
   - `discussion_tangent_H_identical_outcomes`: identical `Z₀`-measurement / `H`-outcome
     distributions on `ψ_+` and `ψ_-`, identical `H`-expectation, and exact `Δ_H(ψ_±) = λ_H sin θ = 2ε`.
   - `discussion_tangent_first_deriv_exact` & `discussion_tangent_first_deriv_separation`:
     exact `HasDerivAt` / `gradDir` identity `∂_j E(ψ_±) = ∓ (λ_H sin θ) ⟨φ|P_j|φ⟩`, and
     for `P 0 = I`, `|∂_0 E(ψ_+) - ∂_0 E(ψ_-)| = 4 ε > 2 ε` separating the two tangents at error `ε`.
   - `discussion_tangent_overlap_and_copy_lb`: exact `N`-copy squared overlap `(1 - 4 / L²)^N`
     and unrestricted-batch copy lower bound `N ≥ L² / 36`.
   - `discussion_tangent_oracle_hybrid_lb`: explicit preparation oracles
     `U_± = (R_Y(±θ) ⊗ I_n)(I₂ ⊗ U_φ)` satisfying `‖U_+ - U_-‖ ≤ 2√2 / L`, hybrid telescoping
     across any `StatePrepQueryProgram (n + 1) Out`, and `prog.queryCount ≥ L / (6 √2) = Ω(L)`.
   - `discussion_tangent_L1_pair_ub`: direct instantiation of zero-premise
     `WUP.cor_adapt_uccsd_fully_unconditional` on `(H, Y₀ ⊗ P_j)` at `Δ_H = 2ε` (`x = 2`),
     achieving `O(L log(2 + d₀) log(M / δ))` queries in pairs (`B ≤ 2`).
   - `discussion_two_tangent_complete`: unified 5-part headline theorem.

2. **Section 2 — Expository Overview Derivations (`sec_overview.tex:70–76, 239–247`):**
   - `overview_unmodified_pulse_signal`: for pairwise anticommuting Paulis `P_1, …, P_M`,
     `R_i = P_i / 2`, `F = 0`, proves `(weakMeasH 0 R u)² = (M u² / 4) I`, exact closed form
     `probeYMean 0 R u ω i = Tr(ω P_i) sin(u √M) / √M`, and `|probeYMean 0 R u ω i| ≤ 1 / √M`.
   - `overview_isolated_sign_correlation`: for uniform `χ ∈ {±1}^B`, `x(χ) = (∑ χ_a) / (u B)`,
     proves `E[x²] = 1 / (B u²)`, single-sign Duhamel sensitivity `|m(χ) - m(flip a χ)| ≤ 8 u / B`,
     `|E[χ_a m(χ)]| ≤ 4 u / B`, and `|E[x(χ) m(χ)]| ≤ 4 / B` uniformly for all `u > 0`.

3. **Section 3 — Paper-Derived Comparison-Table Deductions & Clean Separation from External
   Cited Baselines (`app_extensions.tex:334–398, 466–495`):**
   - `flag_negY_commMatrix_eq`, `flag_negY_conditioning_second_moment`:
     exact anticommutation preservation and matchgate second-moment preservation under `-Y` conditioning.
   - `majorana_odd_overlap_comm_deg_bound`: for Majorana support size `≤ 4` and Trotter step `h ≥ 0`,
     proves `d_R = max_k ∑_{ℓ : Odd |S_ℓ ∩ S_k|} |sin(h θ_ℓ)| ≤ 4 h max_q ∑_{ℓ : q ∈ S_ℓ} |θ_ℓ|`.
   - `restricted_shift_unbiased`, `threshold_skip_mu_estimation`, `hoeffding_threshold_skipped_shots`,
     `table4_restricted_shifts_fermionic_shots`: exact restricted-shift anticommuting identity,
     `μ_hat_j ≤ ε/β` skipping vs `μ_hat_j ≤ 2 μ_j`, elimination of `+ M` via active-set bound
     `1 ≤ 4 β² μ_j² / ε²`, and concrete `O(n³ L² log(n/δ))` shot bound on `FullExcPool n`.
   - `uccsd_hermitian_lcu_block_encoding`: explicit Hermitian unitary `U_H = PREP† SELECT PREP`
     block-encoding `λ_H⁻¹ H`.
   - `uccsd_indexed_suffix_coherent_purification`: `r = 0` scale-`λ_H` coherent indexed-suffix
     purification + `Õ(√M L)` coherent query bound directly from `operationalCoherentGradInstance`
     (ZERO external spec!).
   - Explicitly labeled `CitedBaselineTomoContract` (for external literature `[WHLB23]`, `[KGKB24, JJSW25]`,
     `[HKP21]`, NEVER `axiom`) with proved paper-derived Table 4 (`table4_shifted_mixture_deduction`,
     wired through `direct_reverse_shift_identity` on `liftFlagState (revShiftFlagState ...)`) and
     Table 5 (`table5_amplified_suffix_deduction`, wired through `TwoStageGradProtocol` on
     `ampSuffixState` with exact `4 * (2 * r + 1)` Grover preparation queries, plus
     `table5_coherent_crossover_points`), cleanly separated from the paper's own zero-premise rows.
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.WeakMeasurement WUP.FermionicPool
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Shared Elementary Linear-Algebra Helpers -/

private def qubitSplitEquiv (n : ℕ) : (Qubit × QubitVec n) ≃ QubitVec (n + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (by simp)
  right_inv x := Fin.cons_self_tail x

private lemma l2_opNorm_le_of_sq {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : EuclideanSpace ℂ β,
      ∑ x : α, ‖(A *ᵥ v.ofLp) x‖ ^ 2 ≤ c ^ 2 * ∑ y : β, ‖v.ofLp y‖ ^ 2) :
    ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  let f := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have hsq : ‖f v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact h v
  have hnn1 : 0 ≤ ‖f v‖ := norm_nonneg _
  have hnn2 : 0 ≤ c * ‖v‖ := mul_nonneg hc (norm_nonneg _)
  nlinarith [sq_nonneg (‖f v‖ - c * ‖v‖)]

private lemma l2_opNorm_unitary_le_one {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : ‖U‖ ≤ 1 := by
  refine l2_opNorm_le_of_sq U zero_le_one fun v => ?_
  rw [one_pow, one_mul]
  exact (vecNormSq_unitary_mulVec hU v.ofLp).le

private lemma l2_opNorm_mulVec_sq_le {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℂ) (f : β → ℂ) :
    ∑ x : α, ‖(A *ᵥ f) x‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ y : β, ‖f y‖ ^ 2 := by
  let v : EuclideanSpace ℂ β := WithLp.toLp 2 f
  have hclm := ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) v
  rw [← Matrix.l2_opNorm_def] at hclm
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hclm 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  exact hsq

private lemma ket_sum_star_mul_self {α : Type} [Fintype α] [DecidableEq α] (φ : Ket α) :
    ∑ v : α, star (φ.vec v) * φ.vec v = 1 := by
  have hv := vecNormSq_ket φ
  have hterm : ∀ v : α, star (φ.vec v) * φ.vec v = ((‖φ.vec v‖ ^ 2 : ℝ) : ℂ) := by
    intro v; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm, ← Complex.ofReal_sum]
  change ((vecNormSq φ.vec : ℝ) : ℂ) = 1
  rw [hv, Complex.ofReal_one]

/-! ## Section 1: Discussion Two-Tangent Example (`sec_discussion.tex:35–56`) -/

section DiscussionTwoTangent

/-- Identity Pauli string `I^{⊗ n}` on `n` qubits. -/
def pauliIdStr (n : ℕ) : PauliString n := fun _ => Pauli1.I

lemma pauliMat_pauliIdStr (n : ℕ) : pauliMat (pauliIdStr n) = 1 := by
  ext x y
  simp only [pauliMat_apply, pauliIdStr, pauli1Mat, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hc => (h hc).elim]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun hc => (hi hc).elim)

lemma pauliHerm_pauliIdStr_exp_val {n : ℕ} (ρ : MState (QubitVec n)) :
    ρ.exp_val (pauliHerm (pauliIdStr n)) = 1 := by
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
    pauliHerm_mat, pauliMat_pauliIdStr, Matrix.mul_one]
  have htr : ρ.m.trace = 1 := by simp
  rw [htr]; simp

/-- Single-qubit state `cos(θ/2)|0⟩ + s · sin(θ/2)|1⟩` for `s ∈ {±1}` (`true ↦ +1`, `false ↦ -1`). -/
def tangentQubitKet (θ : ℝ) (s : Bool) : Ket Qubit :=
  let sgn : ℝ := if s then 1 else -1
  ⟨fun b => if b = (0 : Qubit) then (Real.cos (θ / 2) : ℂ) else ((sgn * Real.sin (θ / 2) : ℝ) : ℂ), by
    have hfin : (Finset.univ : Finset Qubit) = {(0 : Qubit), (1 : Qubit)} := by decide
    rw [hfin, Finset.sum_pair (by decide : (0 : Qubit) ≠ (1 : Qubit))]
    simp only [↓reduceIte, (by decide : (1 : Qubit) ≠ 0), Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow]
    have hsgn : (if s then (1 : ℝ) else -1) ^ 2 = 1 := by cases s <;> norm_num
    rw [hsgn, one_mul, Real.cos_sq_add_sin_sq]⟩

/-- Two-tangent `(n+1)`-qubit pure state `|ψ_±⟩ = (cos(θ/2)|0⟩ ± sin(θ/2)|1⟩) ⊗ |φ⟩`
    encoded on `QubitVec (n + 1)` with qubit `0` as the tangent qubit and `1..n` as `φ`. -/
def discussionTangentKet {n : ℕ} (φ : Ket (QubitVec n)) (θ : ℝ) (s : Bool) :
    Ket (QubitVec (n + 1)) :=
  ⟨fun x => (tangentQubitKet θ s).vec (x 0) * φ.vec (Fin.tail x), by
    rw [← Equiv.sum_comp (qubitSplitEquiv n)]
    simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons, Fintype.sum_prod_type]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    change vecNormSq (tangentQubitKet θ s).vec * vecNormSq φ.vec = 1
    rw [vecNormSq_ket, vecNormSq_ket, mul_one]⟩

/-- Discussion objective `H = λ_H Z₀` on `QubitVec (n + 1)`. -/
def discussionH (n : ℕ) (lamH : ℝ) : HermitianMat (QubitVec (n + 1)) ℂ :=
  lamH • pauliHerm (singleQubitPauli (0 : Fin (n + 1)) .Z)

/-- Discussion appended generator `Y₀ ⊗ P_j` on `QubitVec (n + 1)`. -/
def discussionGen {n : ℕ} (P : PauliString n) : PauliString (n + 1) :=
  Fin.cons Pauli1.Y P

private lemma singleQubitPauli_zero_Z_apply {n : ℕ} (x y : QubitVec (n + 1)) :
    pauliMat (singleQubitPauli (0 : Fin (n + 1)) .Z) x y =
      if x = y then (if x 0 = 0 then (1 : ℂ) else -1) else 0 := by
  rw [pauliMat_apply, Fin.prod_univ_succ]
  simp only [singleQubitPauli, ↓reduceIte, Fin.succ_ne_zero, pauli1Mat]
  by_cases htail : Fin.tail x = Fin.tail y
  · have hprod : ∏ i : Fin n, (1 : Matrix Qubit Qubit ℂ) (x i.succ) (y i.succ) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have hi : x i.succ = y i.succ := congrFun htail i
      rw [Matrix.one_apply, hi]; simp
    rw [hprod, mul_one]
    by_cases h0 : x 0 = y 0
    · have hxy : x = y := by
        rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, htail]
      simp only [hxy, ↓reduceIte]
      generalize hq : y 0 = q
      fin_cases q <;> simp [Qubit.Z]
    · have hxy : x ≠ y := fun h => h0 (congrFun h 0)
      simp only [hxy, ↓reduceIte]
      generalize hqx : x 0 = qx
      generalize hqy : y 0 = qy
      rw [hqx, hqy] at h0
      fin_cases qx <;> fin_cases qy <;> simp_all [Qubit.Z]
  · have hxy : x ≠ y := fun h => htail (by subst h; rfl)
    simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin n, x i.succ ≠ y i.succ := by
      by_contra hall; push Not at hall; exact htail (funext hall)
    rcases hex with ⟨i, hi⟩
    have hzero : ∏ j : Fin n, (1 : Matrix Qubit Qubit ℂ) (x j.succ) (y j.succ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hzero, mul_zero]

private lemma pauliMat_cons_apply {n : ℕ} (p0 : Pauli1) (P : PauliString n)
    (x y : QubitVec (n + 1)) :
    pauliMat (Fin.cons p0 P) x y =
      pauli1Mat p0 (x 0) (y 0) * pauliMat P (Fin.tail x) (Fin.tail y) := by
  rw [pauliMat_apply, pauliMat_apply, Fin.prod_univ_succ]
  simp [Fin.tail]

private lemma povm_measure_apply_eq_exp_val {α d : Type} [Fintype α] [Fintype d] [DecidableEq d]
    (Λ : POVM α d) (ρ : MState d) (b : α) :
    ((Λ.measure ρ) b : ℝ) = ρ.exp_val (Λ.mats b) := by
  change ⟪Λ.mats b, ρ.M⟫ = ⟪ρ.M, Λ.mats b⟫
  exact real_inner_comm _ _

/-- Projective `Z₀`-eigenstate projector `Π_b` on `QubitVec (n + 1)`. -/
def discussionZ0Proj (n : ℕ) (b : Qubit) : HermitianMat (QubitVec (n + 1)) ℂ :=
  ⟨Matrix.diagonal fun x => if x 0 = b then (1 : ℂ) else 0, by
    change (Matrix.diagonal fun x : QubitVec (n + 1) => if x 0 = b then (1 : ℂ) else 0).IsHermitian
    rw [Matrix.isHermitian_diagonal_iff]
    intro x; split_ifs <;> simp⟩

/-- Projective `Z₀`-measurement POVM on `QubitVec (n + 1)` (`0 ↦ +λ_H`, `1 ↦ -λ_H`). -/
def discussionZ0POVM (n : ℕ) : POVM Qubit (QubitVec (n + 1)) where
  mats := discussionZ0Proj n
  nonneg b := by
    rw [HermitianMat.zero_le_iff]
    change (Matrix.diagonal fun x : QubitVec (n + 1) => if x 0 = b then (1 : ℂ) else 0).PosSemidef
    rw [Matrix.posSemidef_diagonal_iff]
    intro x; split_ifs <;> simp
  normalized := by
    apply Subtype.ext
    change (∑ b : Qubit, discussionZ0Proj n b).mat = (1 : HermitianMat (QubitVec (n + 1)) ℂ).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext x y
    have hfin : (Finset.univ : Finset Qubit) = {(0 : Qubit), (1 : Qubit)} := by decide
    rw [Matrix.sum_apply, hfin, Finset.sum_pair (by decide : (0 : Qubit) ≠ (1 : Qubit))]
    change Matrix.diagonal (fun z : QubitVec (n + 1) => if z 0 = 0 then (1 : ℂ) else 0) x y +
      Matrix.diagonal (fun z : QubitVec (n + 1) => if z 0 = 1 then (1 : ℂ) else 0) x y =
      (1 : Matrix (QubitVec (n + 1)) (QubitVec (n + 1)) ℂ) x y
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      generalize hq : x 0 = q
      fin_cases q <;> simp
    · simp [hxy]

private lemma discussionZ0POVM_measure_tangent {n : ℕ}
    (φ : Ket (QubitVec n)) (θ : ℝ) (s : Bool) (b : Qubit) :
    (((discussionZ0POVM n).measure (MState.pure (discussionTangentKet φ θ s)) b : ℝ)) =
      if b = 0 then Real.cos (θ / 2) ^ 2 else Real.sin (θ / 2) ^ 2 := by
  rw [povm_measure_apply_eq_exp_val, pure_exp_val_eq_vecInner_re]
  unfold vecInner
  have hmul : ∀ x : QubitVec (n + 1),
      (((discussionZ0POVM n).mats b).mat *ᵥ (discussionTangentKet φ θ s).vec) x =
        if x 0 = b then (discussionTangentKet φ θ s).vec x else 0 := by
    intro x
    change (Matrix.diagonal (fun z : QubitVec (n + 1) => if z 0 = b then (1 : ℂ) else 0) *ᵥ
      (discussionTangentKet φ θ s).vec) x = _
    rw [Matrix.mulVec_diagonal]; split_ifs <;> simp
  simp_rw [hmul]
  rw [← Equiv.sum_comp (qubitSplitEquiv n)]
  simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fintype.sum_prod_type]
  have hsum : (∑ q : Qubit, ∑ v : QubitVec n,
      star ((discussionTangentKet φ θ s).vec (Fin.cons q v)) *
        (if q = b then (discussionTangentKet φ θ s).vec (Fin.cons q v) else 0)) =
      ((if b = 0 then Real.cos (θ / 2) ^ 2 else Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, discussionTangentKet, Fin.cons_zero, Fin.tail_cons, star_mul]
      have hfac : ∀ v : QubitVec n,
          star (φ.vec v) * star ((tangentQubitKet θ s).vec b) *
            ((tangentQubitKet θ s).vec b * φ.vec v) =
          (star ((tangentQubitKet θ s).vec b) * (tangentQubitKet θ s).vec b) *
            (star (φ.vec v) * φ.vec v) := fun _ => by ring
      simp_rw [hfac, ← Finset.mul_sum, ket_sum_star_mul_self φ, mul_one]
      unfold tangentQubitKet
      by_cases hb : b = 0
      · simp only [hb, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      · simp only [hb, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        have hsgn : (if s then (1 : ℝ) else -1) ^ 2 = 1 := by cases s <;> norm_num
        have hsq : ((if s then (1 : ℝ) else -1) * Real.sin (θ / 2)) *
            ((if s then (1 : ℝ) else -1) * Real.sin (θ / 2)) = Real.sin (θ / 2) ^ 2 := by
          nlinarith [hsgn]
        exact_mod_cast hsq
    · intro q _ hqb; simp [hqb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  rw [hsum, Complex.ofReal_re]

private lemma discussionH_exp_val_tangent {n : ℕ}
    (φ : Ket (QubitVec n)) (lamH θ : ℝ) (s : Bool) :
    (MState.pure (discussionTangentKet φ θ s)).exp_val (discussionH n lamH) =
      lamH * Real.cos θ := by
  have hH_decomp : discussionH n lamH =
      lamH • ((discussionZ0POVM n).mats 0 - (discussionZ0POVM n).mats 1) := by
    apply Subtype.ext
    ext x y
    change (lamH : ℂ) * pauliMat (singleQubitPauli (0 : Fin (n + 1)) .Z) x y =
      (lamH : ℂ) * ((Matrix.diagonal (fun z : QubitVec (n + 1) => if z 0 = 0 then (1 : ℂ) else 0) -
        Matrix.diagonal (fun z : QubitVec (n + 1) => if z 0 = 1 then (1 : ℂ) else 0)) x y)
    rw [singleQubitPauli_zero_Z_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; generalize hq : x 0 = q; fin_cases q <;> simp
    · simp [hxy]
  rw [hH_decomp, MState.exp_val_smul, MState.exp_val_sub]
  have h0 : (MState.pure (discussionTangentKet φ θ s)).exp_val ((discussionZ0POVM n).mats 0) =
      Real.cos (θ / 2) ^ 2 := by
    rw [← povm_measure_apply_eq_exp_val]
    simpa using discussionZ0POVM_measure_tangent φ θ s 0
  have h1 : (MState.pure (discussionTangentKet φ θ s)).exp_val ((discussionZ0POVM n).mats 1) =
      Real.sin (θ / 2) ^ 2 := by
    rw [← povm_measure_apply_eq_exp_val]
    simpa using discussionZ0POVM_measure_tangent φ θ s 1
  rw [h0, h1]
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h; linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  rw [hcos]

private lemma discussionH_std_tangent {n : ℕ}
    (φ : Ket (QubitVec n)) {lamH θ : ℝ} (hlam : 0 < lamH) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (s : Bool) :
    vecNorm (((discussionH n lamH).mat -
      ((MState.pure (discussionTangentKet φ θ s)).exp_val (discussionH n lamH) : ℂ) • 1) *ᵥ
      (discussionTangentKet φ θ s).vec) = lamH * Real.sin θ := by
  rw [discussionH_exp_val_tangent]
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos])
  have hmul : ∀ x : QubitVec (n + 1),
      (((discussionH n lamH).mat - ((lamH * Real.cos θ : ℝ) : ℂ) • 1) *ᵥ
        (discussionTangentKet φ θ s).vec) x =
        (((if x 0 = 0 then lamH * (1 - Real.cos θ) else -lamH * (1 + Real.cos θ) : ℝ) : ℂ)) *
          (discussionTangentKet φ θ s).vec x := by
    intro x
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hHx : ((discussionH n lamH).mat *ᵥ (discussionTangentKet φ θ s).vec) x =
        ((if x 0 = 0 then lamH else -lamH : ℝ) : ℂ) * (discussionTangentKet φ θ s).vec x := by
      change (((lamH : ℂ) • pauliMat (singleQubitPauli (0 : Fin (n + 1)) .Z)) *ᵥ
        (discussionTangentKet φ θ s).vec) x = _
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single x]
      · rw [singleQubitPauli_zero_Z_apply]
        simp only [↓reduceIte]
        split_ifs <;> push_cast <;> ring
      · intro y _ hyx
        rw [singleQubitPauli_zero_Z_apply]
        simp [Ne.symm hyx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    rw [hHx]
    split_ifs <;> push_cast <;> ring
  unfold vecNorm vecNormSq
  simp_rw [hmul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Equiv.sum_comp (qubitSplitEquiv n)]
  simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fintype.sum_prod_type]
  have hsplit : (∑ q : Qubit, ∑ v : QubitVec n,
      (if q = 0 then lamH * (1 - Real.cos θ) else -lamH * (1 + Real.cos θ)) ^ 2 *
        ‖(discussionTangentKet φ θ s).vec (Fin.cons q v)‖ ^ 2) =
      (lamH * Real.sin θ) ^ 2 := by
    have hfin : (Finset.univ : Finset Qubit) = {(0 : Qubit), (1 : Qubit)} := by decide
    rw [hfin, Finset.sum_pair (by decide : (0 : Qubit) ≠ (1 : Qubit))]
    simp only [↓reduceIte, (by decide : (1 : Qubit) ≠ 0), discussionTangentKet, Fin.cons_zero,
      Fin.tail_cons, norm_mul, mul_pow, ← Finset.mul_sum]
    have hφ : ∑ v : QubitVec n, ‖φ.vec v‖ ^ 2 = 1 := vecNormSq_ket φ
    rw [hφ, mul_one]
    have hq0 : ‖(tangentQubitKet θ s).vec 0‖ ^ 2 = Real.cos (θ / 2) ^ 2 := by
      simp only [tangentQubitKet, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hq1 : ‖(tangentQubitKet θ s).vec 1‖ ^ 2 = Real.sin (θ / 2) ^ 2 := by
      simp only [tangentQubitKet, (by decide : (1 : Qubit) ≠ 0), ↓reduceIte, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, mul_pow]
      cases s <;> norm_num
    rw [hq0, hq1]
    have hcos1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h; linarith [Real.cos_sq_add_sin_sq (θ / 2)]
    have hcos2 : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h; linarith [Real.cos_sq_add_sin_sq (θ / 2)]
    have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h; exact h
    rw [hcos1, hcos2, hsin2]
    have hsc := Real.cos_sq_add_sin_sq (θ / 2)
    linear_combination 4 * lamH ^ 2 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 * hsc
  rw [hsplit, Real.sqrt_sq (mul_nonneg hlam.le hsin_nn)]

/-- **Part 1 of Discussion Two-Tangent Example (`sec_discussion.tex:42–46`):**
    Measuring `H = λ_H Z₀` (via `discussionZ0POVM n`) gives IDENTICAL probability distributions
    on `|ψ_+⟩` and `|ψ_-⟩` (`Pr[0] = cos²(θ/2)`, `Pr[1] = sin²(θ/2)`), identical expectation
    `λ_H cos θ`, and exact standard deviation `Δ_H(ψ_±) = λ_H sin θ` for `0 < θ ≤ π/2` and `λ_H > 0`. -/
theorem discussion_tangent_H_identical_outcomes {n : ℕ}
    (φ : Ket (QubitVec n)) {lamH θ : ℝ} (hlam : 0 < lamH) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    ((discussionZ0POVM n).measure (MState.pure (discussionTangentKet φ θ true)) =
        (discussionZ0POVM n).measure (MState.pure (discussionTangentKet φ θ false))) ∧
    (((discussionZ0POVM n).measure (MState.pure (discussionTangentKet φ θ true)) 0 : ℝ) =
        Real.cos (θ / 2) ^ 2) ∧
    (((discussionZ0POVM n).measure (MState.pure (discussionTangentKet φ θ true)) 1 : ℝ) =
        Real.sin (θ / 2) ^ 2) ∧
    ((MState.pure (discussionTangentKet φ θ true)).exp_val (discussionH n lamH) =
        lamH * Real.cos θ) ∧
    ((MState.pure (discussionTangentKet φ θ false)).exp_val (discussionH n lamH) =
        lamH * Real.cos θ) ∧
    (vecNorm (((discussionH n lamH).mat -
        ((MState.pure (discussionTangentKet φ θ true)).exp_val (discussionH n lamH) : ℂ) • 1) *ᵥ
        (discussionTangentKet φ θ true).vec) = lamH * Real.sin θ) ∧
    (vecNorm (((discussionH n lamH).mat -
        ((MState.pure (discussionTangentKet φ θ false)).exp_val (discussionH n lamH) : ℂ) • 1) *ᵥ
        (discussionTangentKet φ θ false).vec) = lamH * Real.sin θ) := by
  have hlaw : (discussionZ0POVM n).measure (MState.pure (discussionTangentKet φ θ true)) =
      (discussionZ0POVM n).measure (MState.pure (discussionTangentKet φ θ false)) := by
    ext b
    exact (discussionZ0POVM_measure_tangent φ θ true b).trans
      (discussionZ0POVM_measure_tangent φ θ false b).symm
  exact ⟨hlaw,
    by simpa using discussionZ0POVM_measure_tangent φ θ true 0,
    by simpa using discussionZ0POVM_measure_tangent φ θ true 1,
    discussionH_exp_val_tangent φ lamH θ true,
    discussionH_exp_val_tangent φ lamH θ false,
    discussionH_std_tangent φ hlam hθ0 hθpi true,
    discussionH_std_tangent φ hlam hθ0 hθpi false⟩

private lemma hermCommutator_discussionGen_H {n : ℕ} (P : PauliString n) (lamH : ℝ) :
    hermCommutator (pauliHerm (discussionGen P)) (discussionH n lamH) =
      (-lamH) • pauliHerm (Fin.cons Pauli1.X P) := by
  apply Subtype.ext
  change (hermCommutator (pauliHerm (discussionGen P)) (discussionH n lamH)).mat =
    ((-lamH) • pauliHerm (Fin.cons Pauli1.X P)).mat
  rw [hermCommutator_mat, HermitianMat.mat_smul]
  ext x y
  change ((Complex.I / 2 : ℂ) • (pauliMat (Fin.cons Pauli1.Y P) * ((lamH : ℂ) •
      pauliMat (singleQubitPauli (0 : Fin (n + 1)) .Z)) -
    ((lamH : ℂ) • pauliMat (singleQubitPauli (0 : Fin (n + 1)) .Z)) *
      pauliMat (Fin.cons Pauli1.Y P))) x y =
    ((-lamH : ℝ) : ℂ) * pauliMat (Fin.cons Pauli1.X P) x y
  have hZeq : singleQubitPauli (0 : Fin (n + 1)) .Z = Fin.cons Pauli1.Z (pauliIdStr n) := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [singleQubitPauli, pauliIdStr]
  rw [hZeq, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.sub_apply, pauliMat_mul_apply, pauliMat_mul_apply,
    Fin.prod_univ_succ, Fin.prod_univ_succ, pauliMat_cons_apply]
  have hP1 : ∀ i : Fin n,
      (pauli1Mat ((Fin.cons Pauli1.Y P : PauliString (n + 1)) i.succ) *
        pauli1Mat ((Fin.cons Pauli1.Z (pauliIdStr n) : PauliString (n + 1)) i.succ))
        (x i.succ) (y i.succ) = pauli1Mat (P i) (x i.succ) (y i.succ) := by
    intro i
    simp only [Fin.cons_succ, pauliIdStr]
    have hI : pauli1Mat Pauli1.I = 1 := rfl
    rw [hI, Matrix.mul_one]
  have hP2 : ∀ i : Fin n,
      (pauli1Mat ((Fin.cons Pauli1.Z (pauliIdStr n) : PauliString (n + 1)) i.succ) *
        pauli1Mat ((Fin.cons Pauli1.Y P : PauliString (n + 1)) i.succ))
        (x i.succ) (y i.succ) = pauli1Mat (P i) (x i.succ) (y i.succ) := by
    intro i
    simp only [Fin.cons_succ, pauliIdStr]
    have hI : pauli1Mat Pauli1.I = 1 := rfl
    rw [hI, Matrix.one_mul]
  simp_rw [hP1, hP2]
  have hP : ∏ i : Fin n, pauli1Mat (P i) (x i.succ) (y i.succ) =
      pauliMat P (Fin.tail x) (Fin.tail y) := rfl
  rw [hP, Fin.cons_zero, Fin.cons_zero]
  have hYZ : (pauli1Mat Pauli1.Y * pauli1Mat Pauli1.Z) (x 0) (y 0) -
      (pauli1Mat Pauli1.Z * pauli1Mat Pauli1.Y) (x 0) (y 0) =
      2 * Complex.I * pauli1Mat Pauli1.X (x 0) (y 0) := by
    generalize hqx : x 0 = qx
    generalize hqy : y 0 = qy
    fin_cases qx <;> fin_cases qy <;> simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z] <;> ring
  simp only [smul_eq_mul]
  calc (Complex.I / 2) * ((lamH : ℂ) *
        ((pauli1Mat Pauli1.Y * pauli1Mat Pauli1.Z) (x 0) (y 0) * pauliMat P (Fin.tail x) (Fin.tail y) -
         (pauli1Mat Pauli1.Z * pauli1Mat Pauli1.Y) (x 0) (y 0) * pauliMat P (Fin.tail x) (Fin.tail y)))
      = (Complex.I / 2) * ((lamH : ℂ) *
          (((pauli1Mat Pauli1.Y * pauli1Mat Pauli1.Z) (x 0) (y 0) -
            (pauli1Mat Pauli1.Z * pauli1Mat Pauli1.Y) (x 0) (y 0)) *
            pauliMat P (Fin.tail x) (Fin.tail y))) := by ring
    _ = (Complex.I / 2) * ((lamH : ℂ) * ((2 * Complex.I * pauli1Mat Pauli1.X (x 0) (y 0)) *
          pauliMat P (Fin.tail x) (Fin.tail y))) := by rw [hYZ]
    _ = ((-lamH : ℝ) : ℂ) * (pauli1Mat Pauli1.X (x 0) (y 0) * pauliMat P (Fin.tail x) (Fin.tail y)) := by
        push_cast
        linear_combination (lamH : ℂ) * pauli1Mat Pauli1.X (x 0) (y 0) *
          pauliMat P (Fin.tail x) (Fin.tail y) * Complex.I_sq

private lemma discussion_tangent_X_exp_val {n : ℕ}
    (φ : Ket (QubitVec n)) (P : PauliString n) (θ : ℝ) (s : Bool) :
    (MState.pure (discussionTangentKet φ θ s)).exp_val (pauliHerm (Fin.cons Pauli1.X P)) =
      (if s then (1 : ℝ) else -1) * Real.sin θ * (MState.pure φ).exp_val (pauliHerm P) := by
  rw [pure_exp_val_eq_vecInner_re]
  unfold vecInner
  have hmul : ∀ x : QubitVec (n + 1),
      ((pauliHerm (Fin.cons Pauli1.X P)).mat *ᵥ (discussionTangentKet φ θ s).vec) x =
        ((Qubit.X : Matrix Qubit Qubit ℂ) *ᵥ (tangentQubitKet θ s).vec) (x 0) *
          (pauliMat P *ᵥ φ.vec) (Fin.tail x) := by
    intro x
    rw [pauliHerm_mat, Matrix.mulVec, dotProduct, ← Equiv.sum_comp (qubitSplitEquiv n)]
    simp only [qubitSplitEquiv, Equiv.coe_fn_mk, pauliMat_cons_apply, Fin.cons_zero, Fin.tail_cons,
      Fintype.sum_prod_type, discussionTangentKet]
    have hfac : ∀ q : Qubit, ∀ v : QubitVec n,
        pauli1Mat Pauli1.X (x 0) q * pauliMat P (Fin.tail x) v *
          ((tangentQubitKet θ s).vec q * φ.vec v) =
        (pauli1Mat Pauli1.X (x 0) q * (tangentQubitKet θ s).vec q) *
          (pauliMat P (Fin.tail x) v * φ.vec v) := fun _ _ => by ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  simp_rw [hmul]
  rw [← Equiv.sum_comp (qubitSplitEquiv n)]
  simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons, Fintype.sum_prod_type,
    discussionTangentKet, star_mul]
  have hsum_split : (∑ q : Qubit, ∑ v : QubitVec n,
      star (φ.vec v) * star ((tangentQubitKet θ s).vec q) *
        (((Qubit.X : Matrix Qubit Qubit ℂ) *ᵥ (tangentQubitKet θ s).vec) q *
          (pauliMat P *ᵥ φ.vec) v)) =
      (∑ q : Qubit, star ((tangentQubitKet θ s).vec q) *
        ((Qubit.X : Matrix Qubit Qubit ℂ) *ᵥ (tangentQubitKet θ s).vec) q) *
      (∑ v : QubitVec n, star (φ.vec v) * (pauliMat P *ᵥ φ.vec) v) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum_split]
  have hqX : (∑ q : Qubit, star ((tangentQubitKet θ s).vec q) *
      ((Qubit.X : Matrix Qubit Qubit ℂ) *ᵥ (tangentQubitKet θ s).vec) q) =
      (((if s then (1 : ℝ) else -1) * Real.sin θ : ℝ) : ℂ) := by
    have hfin : (Finset.univ : Finset Qubit) = {(0 : Qubit), (1 : Qubit)} := by decide
    rw [hfin, Finset.sum_pair (by decide : (0 : Qubit) ≠ (1 : Qubit))]
    have hm0 : ((Qubit.X : Matrix Qubit Qubit ℂ) *ᵥ (tangentQubitKet θ s).vec) 0 =
        (tangentQubitKet θ s).vec 1 := by
      rw [Matrix.mulVec, dotProduct, hfin, Finset.sum_pair (by decide : (0 : Qubit) ≠ (1 : Qubit))]
      simp [Qubit.X]
    have hm1 : ((Qubit.X : Matrix Qubit Qubit ℂ) *ᵥ (tangentQubitKet θ s).vec) 1 =
        (tangentQubitKet θ s).vec 0 := by
      rw [Matrix.mulVec, dotProduct, hfin, Finset.sum_pair (by decide : (0 : Qubit) ≠ (1 : Qubit))]
      simp [Qubit.X]
    rw [hm0, hm1]
    simp only [tangentQubitKet, ↓reduceIte, (by decide : (1 : Qubit) ≠ 0), Complex.star_def,
      Complex.conj_ofReal]
    have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h; exact h
    rw [hsin2]; push_cast; ring
  rw [hqX, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hφP : (∑ v : QubitVec n, star (φ.vec v) * (pauliMat P *ᵥ φ.vec) v).re =
      (MState.pure φ).exp_val (pauliHerm P) := by
    rw [pure_exp_val_eq_vecInner_re]; rfl
  rw [hφP]

/-- **Part 2 of Discussion Two-Tangent Example (`sec_discussion.tex:43–48`):**
    Exact directional derivative identity on `|ψ_±⟩` for every Pauli `P` on `n` qubits:
    `∂_t Tr(H e^{-i t (Y₀ ⊗ P)/2} |ψ_±⟩⟨ψ_±| e^{i t (Y₀ ⊗ P)/2})|_{t=0} = ∓ (λ_H sin θ) ⟨φ|P|φ⟩`. -/
theorem discussion_tangent_first_deriv_exact {n : ℕ}
    (φ : Ket (QubitVec n)) (P : PauliString n) (lamH θ : ℝ) (s : Bool) :
    HasDerivAt
      (fun t : ℝ =>
        (unitaryConjState (unitaryEvol ((1 / 2 : ℝ) • pauliHerm (discussionGen P)) t)
          (unitaryEvol_unitary _ t) (MState.pure (discussionTangentKet φ θ s))).exp_val
          (discussionH n lamH))
      ((if s then -1 else 1) * (lamH * Real.sin θ) * (MState.pure φ).exp_val (pauliHerm P)) 0 ∧
    gradDir (discussionH n lamH) (MState.pure (discussionTangentKet φ θ s))
      (pauliHerm (discussionGen P)) =
      (if s then -1 else 1) * (lamH * Real.sin θ) * (MState.pure φ).exp_val (pauliHerm P) := by
  have hgrad : gradDir (discussionH n lamH) (MState.pure (discussionTangentKet φ θ s))
      (pauliHerm (discussionGen P)) =
      (if s then -1 else 1) * (lamH * Real.sin θ) * (MState.pure φ).exp_val (pauliHerm P) := by
    rw [gradDir, hermCommutator_discussionGen_H, MState.exp_val_smul, discussion_tangent_X_exp_val]
    cases s <;> simp <;> ring
  exact ⟨(grad_swap_identity (discussionH n lamH) (MState.pure (discussionTangentKet φ θ s))
    (pauliHerm (discussionGen P))).1.congr_deriv hgrad, hgrad⟩

private lemma discussion_tangent_first_deriv_sep_of_angle {n : ℕ}
    (φ : Ket (QubitVec n)) (P0 : PauliString n) (hP0 : P0 = pauliIdStr n)
    {lamH ε θ : ℝ} (hε : 0 < ε) (hprod : lamH * Real.sin θ = 2 * ε) :
    (gradDir (discussionH n lamH) (MState.pure (discussionTangentKet φ θ true))
      (pauliHerm (discussionGen P0)) = -(2 * ε)) ∧
    (gradDir (discussionH n lamH) (MState.pure (discussionTangentKet φ θ false))
      (pauliHerm (discussionGen P0)) = 2 * ε) ∧
    (|gradDir (discussionH n lamH) (MState.pure (discussionTangentKet φ θ true))
        (pauliHerm (discussionGen P0)) -
      gradDir (discussionH n lamH) (MState.pure (discussionTangentKet φ θ false))
        (pauliHerm (discussionGen P0))| = 4 * ε) := by
  have hp := (discussion_tangent_first_deriv_exact φ P0 lamH θ true).2
  have hm := (discussion_tangent_first_deriv_exact φ P0 lamH θ false).2
  have hφ1 : (MState.pure φ).exp_val (pauliHerm P0) = 1 := by
    rw [hP0, pauliHerm_pauliIdStr_exp_val]
  rw [hφ1, hprod] at hp hm
  simp only [↓reduceIte, Bool.false_eq_true, mul_one, neg_mul, one_mul] at hp hm
  refine ⟨hp, hm, ?_⟩
  rw [hp, hm]
  have h4 : -(2 * ε) - 2 * ε = -(4 * ε) := by ring
  rw [h4, abs_neg, abs_of_pos (by positivity)]

/-- **First-Derivative Separation at `sin θ = 2 / L` (`sec_discussion.tex:46–48`):**
    When `P 0 = I` and `θ = arcsin(2 / L)` (`L = lamH / ε ≥ 2`), the first derivative alone
    gives `∂_0 E(ψ_+) = -2 ε` and `∂_0 E(ψ_-) = +2 ε`, separating the tangents by `4 ε > 2 ε`. -/
theorem discussion_tangent_first_deriv_separation {n M : ℕ} (hM : 1 ≤ M)
    (φ : Ket (QubitVec n)) (P : Fin M → PauliString n)
    (hP0 : P ⟨0, hM⟩ = pauliIdStr n)
    {lamH ε : ℝ} (hlam : 0 < lamH) (hε : 0 < ε) (hL : 2 ≤ lamH / ε) :
    (0 < Real.arcsin (2 / (lamH / ε)) ∧
     Real.arcsin (2 / (lamH / ε)) ≤ Real.pi / 2 ∧
     Real.sin (Real.arcsin (2 / (lamH / ε))) = 2 / (lamH / ε)) ∧
    (gradDir (discussionH n lamH)
      (MState.pure (discussionTangentKet φ (Real.arcsin (2 / (lamH / ε))) true))
      (pauliHerm (discussionGen (P ⟨0, hM⟩))) = -(2 * ε)) ∧
    (gradDir (discussionH n lamH)
      (MState.pure (discussionTangentKet φ (Real.arcsin (2 / (lamH / ε))) false))
      (pauliHerm (discussionGen (P ⟨0, hM⟩))) = 2 * ε) ∧
    (|gradDir (discussionH n lamH)
        (MState.pure (discussionTangentKet φ (Real.arcsin (2 / (lamH / ε))) true))
        (pauliHerm (discussionGen (P ⟨0, hM⟩))) -
      gradDir (discussionH n lamH)
        (MState.pure (discussionTangentKet φ (Real.arcsin (2 / (lamH / ε))) false))
        (pauliHerm (discussionGen (P ⟨0, hM⟩)))| = 4 * ε) := by
  have hLpos : 0 < lamH / ε := div_pos hlam hε
  have h2L_pos : 0 < 2 / (lamH / ε) := div_pos (by norm_num) hLpos
  have h2L_le1 : 2 / (lamH / ε) ≤ 1 := (div_le_one hLpos).mpr hL
  have hθ0 : 0 < Real.arcsin (2 / (lamH / ε)) := Real.arcsin_pos.mpr h2L_pos
  have hθpi : Real.arcsin (2 / (lamH / ε)) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin : Real.sin (Real.arcsin (2 / (lamH / ε))) = 2 / (lamH / ε) :=
    Real.sin_arcsin (by linarith) h2L_le1
  have hprod : lamH * Real.sin (Real.arcsin (2 / (lamH / ε))) = 2 * ε := by
    rw [hsin]; field_simp [hε.ne', hlam.ne']
  exact ⟨⟨hθ0, hθpi, hsin⟩,
    discussion_tangent_first_deriv_sep_of_angle φ (P ⟨0, hM⟩) hP0 hε hprod⟩

/-- Bernoulli inequality `1 - N x ≤ (1 - x)^N` for `x ≤ 1`. -/
private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * x ≤ (1 - x) ^ N := by
  induction N with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1x : 0 ≤ 1 - x := by linarith
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc 1 - ((k : ℝ) + 1) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
          nlinarith [mul_nonneg hk (sq_nonneg x)]
      _ ≤ (1 - x) ^ k * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (k + 1) := by rw [pow_succ]

private lemma discussionTangentKet_inner {n : ℕ} (φ : Ket (QubitVec n)) (θ : ℝ) :
    vecInner (discussionTangentKet φ θ true).vec (discussionTangentKet φ θ false).vec =
      ((Real.cos θ : ℝ) : ℂ) := by
  unfold vecInner
  rw [← Equiv.sum_comp (qubitSplitEquiv n)]
  simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons, Fintype.sum_prod_type,
    discussionTangentKet, star_mul]
  have hsum_split : (∑ q : Qubit, ∑ v : QubitVec n,
      star (φ.vec v) * star ((tangentQubitKet θ true).vec q) *
        ((tangentQubitKet θ false).vec q * φ.vec v)) =
      (∑ q : Qubit, star ((tangentQubitKet θ true).vec q) * (tangentQubitKet θ false).vec q) *
      (∑ v : QubitVec n, star (φ.vec v) * φ.vec v) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum_split, ket_sum_star_mul_self φ, mul_one]
  have hfin : (Finset.univ : Finset Qubit) = {(0 : Qubit), (1 : Qubit)} := by decide
  rw [hfin, Finset.sum_pair (by decide : (0 : Qubit) ≠ (1 : Qubit))]
  simp only [tangentQubitKet, ↓reduceIte, (by decide : (1 : Qubit) ≠ 0), Bool.false_eq_true,
    Complex.star_def, Complex.conj_ofReal]
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h; linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  rw [hcos]; push_cast; ring

/-- **Part 3 of Discussion Two-Tangent Example (`sec_discussion.tex:48–50`):**
    Exact `N`-copy squared overlap `|⟨ψ_+^{⊗ N} | ψ_-^{⊗ N}⟩|² = (1 - 4 / L²)^N`,
    and ANY unrestricted-batch `AdaptiveBatchProtocol` using `≤ N` copies that estimates `∂_0 E`
    to error `ε` with probability `≥ 2/3` on both `ψ_+` and `ψ_-` MUST satisfy `L² / 36 ≤ N`. -/
theorem discussion_tangent_overlap_and_copy_lb {n M : ℕ} (hM : 1 ≤ M)
    (φ : Ket (QubitVec n)) (P : Fin M → PauliString n) (hP0 : P ⟨0, hM⟩ = pauliIdStr n)
    {lamH ε : ℝ} (hlam : 0 < lamH) (hε : 0 < ε) (hL : 2 ≤ lamH / ε) :
    let L := lamH / ε
    let θ := Real.arcsin (2 / L)
    let ψp := discussionTangentKet φ θ true
    let ψm := discussionTangentKet φ θ false
    let H := discussionH n lamH
    (vecInner ψp.vec ψm.vec = ((Real.cos θ : ℝ) : ℂ)) ∧
    (∀ N : ℕ, ‖vecInner (ketTensorPow ψp N).vec (ketTensorPow ψm N).vec‖ ^ 2 =
      (1 - 4 / L ^ 2) ^ N) ∧
    (∀ {Out : Type} [Fintype Out] [DecidableEq Out] {B N : ℕ}
      (Prot : AdaptiveBatchProtocol (QubitVec (n + 1)) Out B)
      (_hle : ∀ τ : AdaptiveBatchProtocol.Transcript Prot,
        AdaptiveBatchProtocol.transcriptCopies τ ≤ N)
      (est : Out → Fin M → ℝ),
      ((2 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.protocolLaw Prot (MState.pure ψp))
        (fun o => |est o ⟨0, hM⟩ - gradDir H (MState.pure ψp) (pauliHerm (discussionGen (P ⟨0, hM⟩)))| ≤ ε)) →
      ((2 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.protocolLaw Prot (MState.pure ψm))
        (fun o => |est o ⟨0, hM⟩ - gradDir H (MState.pure ψm) (pauliHerm (discussionGen (P ⟨0, hM⟩)))| ≤ ε)) →
      L ^ 2 / 36 ≤ (N : ℝ)) := by
  intro L θ ψp ψm H
  have hsep := discussion_tangent_first_deriv_separation hM φ P hP0 hlam hε hL
  rcases hsep with ⟨⟨hθ0, hθpi, hsin⟩, hgp, hgm, _⟩
  change 0 < θ at hθ0
  change θ ≤ Real.pi / 2 at hθpi
  change Real.sin θ = 2 / L at hsin
  have hLpos : 0 < L := by positivity
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
  have hover : vecInner ψp.vec ψm.vec = ((Real.cos θ : ℝ) : ℂ) :=
    discussionTangentKet_inner φ θ
  have hcos_sq : Real.cos θ ^ 2 = 1 - 4 / L ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    rw [hsin, div_pow] at hcs
    norm_num at hcs
    linarith
  have hsq_ov : ∀ N : ℕ, ‖vecInner (ketTensorPow ψp N).vec (ketTensorPow ψm N).vec‖ ^ 2 =
      (1 - 4 / L ^ 2) ^ N := by
    intro N
    have hin : vecInner (ketTensorPow ψp N).vec (ketTensorPow ψm N).vec =
        (vecInner ψp.vec ψm.vec) ^ N := by
      unfold vecInner ketTensorPow
      simp_rw [star_prod, ← Finset.prod_mul_distrib]
      simpa [Fintype.piFinset_univ] using
        (Fintype.prod_sum (fun (_ : Fin N) (y : QubitVec (n + 1)) => star (ψp.vec y) * ψm.vec y)).symm
    rw [hin, hover, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcos_nn,
      ← pow_mul, mul_comm N 2, pow_mul, hcos_sq]
  refine ⟨hover, hsq_ov, ?_⟩
  intro Out _ _ B N Prot hle est hp_ok hm_ok
  let a : ℝ := Real.sin (θ / 2)
  have ha0 : 0 ≤ a :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_eq : Real.cos θ = 1 - 2 * a ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h; linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have h2a2 : 2 * a ^ 2 ≤ 1 := by linarith
  have hover' : vecInner ψp.vec ψm.vec = ((1 - 2 * a ^ 2 : ℝ) : ℂ) := by
    rw [hover, hcos_eq]
  let E : Out → Prop := fun o => est o ⟨0, hM⟩ < 0
  have hEp : (2 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.protocolLaw Prot (MState.pure ψp)) E := by
    refine le_trans hp_ok (probEvent_mono _ fun o ho => ?_)
    rw [hgp] at ho
    linarith [(abs_le.mp ho).2]
  have hEm : probEvent (AdaptiveBatchProtocol.protocolLaw Prot (MState.pure ψm)) E ≤ 1 / 3 := by
    have hcompl : (2 / 3 : ℝ) ≤
        probEvent (AdaptiveBatchProtocol.protocolLaw Prot (MState.pure ψm)) (fun o => ¬ E o) := by
      refine le_trans hm_ok (probEvent_mono _ fun o ho => ?_)
      rw [hgm] at ho
      show ¬ (est o ⟨0, hM⟩ < 0)
      linarith [(abs_le.mp ho).1]
    have hsum := probEvent_compl (AdaptiveBatchProtocol.protocolLaw Prot (MState.pure ψm)) E
    linarith
  have hcopy := (copy_overlap_lb Prot hle ψp ψm ha0 h2a2 hover' E).1.1
  have hdiff : (1 / 3 : ℝ) ≤
      |probEvent (AdaptiveBatchProtocol.protocolLaw Prot (MState.pure ψp)) E -
       probEvent (AdaptiveBatchProtocol.protocolLaw Prot (MState.pure ψm)) E| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hsqrt_le : Real.sqrt (1 - (1 - 2 * a ^ 2) ^ (2 * N)) ≤ Real.sqrt ((N : ℝ) * (4 / L ^ 2)) := by
    apply Real.sqrt_le_sqrt
    rw [pow_mul, ← hcos_eq, hcos_sq]
    have h4L2_1 : 4 / L ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hbern := one_sub_mul_le_one_sub_pow h4L2_1 N
    linarith
  have hchain : (1 / 3 : ℝ) ≤ Real.sqrt ((N : ℝ) * (4 / L ^ 2)) :=
    hdiff.trans (hcopy.trans hsqrt_le)
  have hsq : ((1 / 3 : ℝ)) ^ 2 ≤ (Real.sqrt ((N : ℝ) * (4 / L ^ 2))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hchain 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hL2pos : 0 < L ^ 2 := by positivity
  have hmul : (1 / 9 : ℝ) * L ^ 2 ≤ ((N : ℝ) * (4 / L ^ 2)) * L ^ 2 :=
    mul_le_mul_of_nonneg_right (by norm_num at hsq; exact hsq) hL2pos.le
  have hrhs : ((N : ℝ) * (4 / L ^ 2)) * L ^ 2 = 4 * (N : ℝ) := by field_simp [hL2pos.ne']
  rw [hrhs] at hmul
  linarith

/-- Single-qubit `Y`-rotation matrix `R_Y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
def ryGateMat (θ : ℝ) : Matrix Qubit Qubit ℂ :=
  Matrix.of fun a b =>
    if a = 0 then
      if b = 0 then (Real.cos (θ / 2) : ℂ) else ((-Real.sin (θ / 2) : ℝ) : ℂ)
    else
      if b = 0 then (Real.sin (θ / 2) : ℂ) else (Real.cos (θ / 2) : ℂ)

lemma ryGateMat_mem_unitary (θ : ℝ) : ryGateMat θ ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  rw [Matrix.mul_apply]
  have hfin : (Finset.univ : Finset Qubit) = {(0 : Qubit), (1 : Qubit)} := by decide
  rw [hfin, Finset.sum_pair (by decide : (0 : Qubit) ≠ (1 : Qubit))]
  have hcs : ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl <;>
    simp only [ryGateMat, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      ↓reduceIte, (by decide : (1 : Qubit) ≠ 0), (by decide : (0 : Qubit) ≠ 1),
      Complex.star_def, Complex.conj_ofReal]
  · rw [Complex.ofReal_neg]; linear_combination hcs
  · push_cast; ring
  · push_cast; ring
  · linear_combination hcs

/-- Explicit `(n+1)`-qubit preparation unitary `U_± = (R_Y(±θ) ⊗ I_n)(I₂ ⊗ U_φ)`
    preparing `|ψ_±⟩` from `|0^{n+1}⟩` using the same `U_φ` for both tangents (`sec_discussion.tex:50–52`). -/
def discussionPrepOracle {n : ℕ} (U_φ : Matrix (QubitVec n) (QubitVec n) ℂ) (θ : ℝ) (s : Bool) :
    Matrix (QubitVec (n + 1)) (QubitVec (n + 1)) ℂ :=
  Matrix.of fun x y =>
    ryGateMat (if s then θ else -θ) (x 0) (y 0) * U_φ (Fin.tail x) (Fin.tail y)

lemma discussionPrepOracle_mem_unitary {n : ℕ}
    {U_φ : Matrix (QubitVec n) (QubitVec n) ℂ} (hU_φ : U_φ ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (θ : ℝ) (s : Bool) :
    discussionPrepOracle U_φ θ s ∈ Matrix.unitaryGroup (QubitVec (n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x z
  rw [Matrix.mul_apply, ← Equiv.sum_comp (qubitSplitEquiv n)]
  simp only [qubitSplitEquiv, Equiv.coe_fn_mk, discussionPrepOracle, Matrix.of_apply,
    Matrix.conjTranspose_apply, Fin.cons_zero, Fin.tail_cons, Fintype.sum_prod_type, star_mul]
  have hsum_split : (∑ q : Qubit, ∑ v : QubitVec n,
      ryGateMat (if s then θ else -θ) (x 0) q * U_φ (Fin.tail x) v *
        (star (U_φ (Fin.tail z) v) * star (ryGateMat (if s then θ else -θ) (z 0) q))) =
      (∑ q : Qubit, ryGateMat (if s then θ else -θ) (x 0) q *
        star (ryGateMat (if s then θ else -θ) (z 0) q)) *
      (∑ v : QubitVec n, U_φ (Fin.tail x) v * star (U_φ (Fin.tail z) v)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum_split]
  have hR : (∑ q : Qubit, ryGateMat (if s then θ else -θ) (x 0) q *
      star (ryGateMat (if s then θ else -θ) (z 0) q)) =
      (1 : Matrix Qubit Qubit ℂ) (x 0) (z 0) := by
    have hu := congrFun₂ ((Matrix.mem_unitaryGroup_iff).mp (ryGateMat_mem_unitary (if s then θ else -θ))) (x 0) (z 0)
    rw [Matrix.star_eq_conjTranspose] at hu
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hu
  have hU : (∑ v : QubitVec n, U_φ (Fin.tail x) v * star (U_φ (Fin.tail z) v)) =
      (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (Fin.tail x) (Fin.tail z) := by
    have hu := congrFun₂ ((Matrix.mem_unitaryGroup_iff).mp hU_φ) (Fin.tail x) (Fin.tail z)
    rw [Matrix.star_eq_conjTranspose] at hu
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hu
  rw [hR, hU, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hxz : x = z
  · subst hxz; simp
  · simp only [hxz, ↓reduceIte]
    by_cases h0 : x 0 = z 0
    · have ht : Fin.tail x ≠ Fin.tail z := fun ht =>
        hxz (by rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail z, h0, ht])
      simp [h0, ht]
    · simp [h0]

lemma discussionPrepOracle_apply_zero {n : ℕ}
    (φ : Ket (QubitVec n))
    {U_φ : Matrix (QubitVec n) (QubitVec n) ℂ} (hU_φ : U_φ ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hprep : unitaryMulKet U_φ hU_φ (stdBasisKet (QubitVec n) 0) = φ) (θ : ℝ) (s : Bool) :
    unitaryMulKet (discussionPrepOracle U_φ θ s) (discussionPrepOracle_mem_unitary hU_φ θ s)
      (stdBasisKet (QubitVec (n + 1)) 0) = discussionTangentKet φ θ s := by
  ext x
  change (discussionPrepOracle U_φ θ s *ᵥ (stdBasisKet (QubitVec (n + 1)) 0).vec) x =
    (tangentQubitKet θ s).vec (x 0) * φ.vec (Fin.tail x)
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : QubitVec (n + 1))]
  · have hφ_val : U_φ (Fin.tail x) 0 = φ.vec (Fin.tail x) := by
      have h := congrArg (fun k => k.vec (Fin.tail x)) hprep
      change (U_φ *ᵥ (stdBasisKet (QubitVec n) 0).vec) (Fin.tail x) = φ.vec (Fin.tail x) at h
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : QubitVec n)] at h
      · simpa [stdBasisKet] using h
      · intro y _ hy; simp [stdBasisKet, hy]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hz0 : (0 : QubitVec (n + 1)) 0 = (0 : Qubit) := rfl
    have hzt : Fin.tail (0 : QubitVec (n + 1)) = (0 : QubitVec n) := rfl
    simp only [discussionPrepOracle, Matrix.of_apply, stdBasisKet, ↓reduceIte, mul_one, hz0, hzt,
      hφ_val]
    congr 1
    unfold ryGateMat tangentQubitKet
    generalize hq : x 0 = q
    fin_cases q <;> cases s <;> simp [Real.cos_neg, Real.sin_neg, neg_div]
  · intro y _ hy; simp [stdBasisKet, hy]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

lemma discussionPrepOracle_sub_opNorm_le {n : ℕ}
    {U_φ : Matrix (QubitVec n) (QubitVec n) ℂ} (hU_φ : U_φ ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    ‖discussionPrepOracle U_φ θ true - discussionPrepOracle U_φ θ false‖ ≤
      Real.sqrt 2 * Real.sin θ := by
  have hsin_half_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_half_ge : Real.sqrt 2 / 2 ≤ Real.cos (θ / 2) := by
    have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (θ / 2) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
    rwa [Real.cos_pi_div_four] at h1
  have h2sin_le : 2 * Real.sin (θ / 2) ≤ Real.sqrt 2 * Real.sin θ := by
    have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h; exact h
    rw [hsin2]
    have hsq2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    have hmul : Real.sqrt 2 * (2 * Real.sin (θ / 2) * (Real.sqrt 2 / 2)) ≤
        Real.sqrt 2 * (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) := by
      gcongr
    linarith [show Real.sqrt 2 * (2 * Real.sin (θ / 2) * (Real.sqrt 2 / 2)) =
      2 * Real.sin (θ / 2) by linear_combination 2 * Real.sin (θ / 2) * hsq2]
  have hnorm_le_2sin : ‖discussionPrepOracle U_φ θ true - discussionPrepOracle U_φ θ false‖ ≤
      2 * Real.sin (θ / 2) := by
    refine l2_opNorm_le_of_sq _ (by positivity) fun v => ?_
    have hv_eq : ∀ x : QubitVec (n + 1),
        ((discussionPrepOracle U_φ θ true - discussionPrepOracle U_φ θ false) *ᵥ v.ofLp) x =
          ((if x 0 = 0 then -(2 * Real.sin (θ / 2)) else 2 * Real.sin (θ / 2) : ℝ) : ℂ) *
            (U_φ *ᵥ (fun u : QubitVec n => v.ofLp (Fin.cons (if x 0 = 0 then 1 else 0) u))) (Fin.tail x) := by
      intro x
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (qubitSplitEquiv n)]
      simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Matrix.sub_apply, discussionPrepOracle,
        Matrix.of_apply, ↓reduceIte, Bool.false_eq_true, Fin.cons_zero, Fin.tail_cons,
        Fintype.sum_prod_type]
      have hfin : (Finset.univ : Finset Qubit) = {(0 : Qubit), (1 : Qubit)} := by decide
      rw [hfin, Finset.sum_pair (by decide : (0 : Qubit) ≠ (1 : Qubit))]
      generalize hq : x 0 = q
      rcases (show q = 0 ∨ q = 1 by fin_cases q <;> simp) with rfl | rfl
      · simp only [↓reduceIte, ryGateMat, Matrix.of_apply, (by decide : (1 : Qubit) ≠ 0), neg_div,
          Real.cos_neg, Real.sin_neg, sub_self, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_; push_cast; ring
      · simp only [(by decide : (1 : Qubit) ≠ 0), ↓reduceIte, ryGateMat, Matrix.of_apply, neg_div,
          Real.cos_neg, Real.sin_neg, sub_self, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_; push_cast; ring
    simp_rw [hv_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Equiv.sum_comp (qubitSplitEquiv n), ← Equiv.sum_comp (qubitSplitEquiv n)]
    simp only [qubitSplitEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons, Fintype.sum_prod_type]
    have hfin : (Finset.univ : Finset Qubit) = {(0 : Qubit), (1 : Qubit)} := by decide
    rw [hfin, Finset.sum_pair (by decide : (0 : Qubit) ≠ (1 : Qubit)),
      Finset.sum_pair (by decide : (0 : Qubit) ≠ (1 : Qubit))]
    simp only [↓reduceIte, (by decide : (1 : Qubit) ≠ 0), neg_sq, ← Finset.mul_sum]
    have hu0 : ∑ u : QubitVec n, ‖(U_φ *ᵥ fun w => v.ofLp (Fin.cons 1 w)) u‖ ^ 2 =
        ∑ u : QubitVec n, ‖v.ofLp (Fin.cons 1 u)‖ ^ 2 := vecNormSq_unitary_mulVec hU_φ _
    have hu1 : ∑ u : QubitVec n, ‖(U_φ *ᵥ fun w => v.ofLp (Fin.cons 0 w)) u‖ ^ 2 =
        ∑ u : QubitVec n, ‖v.ofLp (Fin.cons 0 u)‖ ^ 2 := vecNormSq_unitary_mulVec hU_φ _
    rw [hu0, hu1]; exact le_of_eq (by ring)
  exact hnorm_le_2sin.trans h2sin_le

private lemma ctrlDataUnitary_sub_opNorm_le {m wq : ℕ}
    (ctrl : QubitVec wq → Bool) (A B : Matrix (QubitVec m) (QubitVec m) ℂ) :
    ‖ctrlDataUnitary ctrl A - ctrlDataUnitary ctrl B‖ ≤ ‖A - B‖ := by
  refine l2_opNorm_le_of_sq _ (norm_nonneg (A - B)) fun v => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hcw : ctrl w = true
  · have hrow : ∀ x : QubitVec m,
        ((ctrlDataUnitary ctrl A - ctrlDataUnitary ctrl B) *ᵥ v.ofLp) (w, x) =
          ((A - B) *ᵥ fun y => v.ofLp (w, y)) x := by
      intro x
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single w]
      · simp only [Matrix.sub_apply, ctrlDataUnitary, Matrix.of_apply, ↓reduceIte, hcw]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun y _ => by rw [Matrix.sub_apply]
      · intro w' _ hww'
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [Matrix.sub_apply, ctrlDataUnitary, hww'.symm]
      · intro hw; exact (hw (Finset.mem_univ w)).elim
    simp_rw [hrow]
    exact l2_opNorm_mulVec_sq_le (A - B) (fun y => v.ofLp (w, y))
  · have hrow : ∀ x : QubitVec m,
        ((ctrlDataUnitary ctrl A - ctrlDataUnitary ctrl B) *ᵥ v.ofLp) (w, x) = 0 := by
      intro x
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun p _ => ?_
      simp only [Matrix.sub_apply, ctrlDataUnitary, Matrix.of_apply]
      by_cases hwp : w = p.1
      · subst hwp; simp [hcw]
      · simp [hwp]
    simp_rw [hrow, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma queryStep_toUnitary_sub_opNorm_le {m wq : ℕ}
    (s : QueryStep m wq) (U₁ U₂ : Matrix (QubitVec m) (QubitVec m) ℂ) :
    ‖s.toUnitary U₁ - s.toUnitary U₂‖ ≤ (if s.isQuery then (1 : ℝ) else 0) * ‖U₁ - U₂‖ := by
  cases s with
  | localUnitary V _ => simp [QueryStep.toUnitary, QueryStep.isQuery]
  | callU =>
    simp only [QueryStep.toUnitary, QueryStep.isQuery, ↓reduceIte, one_mul, ← ctrlDataUnitary_true]
    exact ctrlDataUnitary_sub_opNorm_le _ U₁ U₂
  | callUAdj =>
    simp only [QueryStep.toUnitary, QueryStep.isQuery, ↓reduceIte, one_mul, ← ctrlDataUnitary_true]
    calc ‖ctrlDataUnitary (fun _ => true) U₁ᴴ - ctrlDataUnitary (fun _ => true) U₂ᴴ‖
        ≤ ‖U₁ᴴ - U₂ᴴ‖ := ctrlDataUnitary_sub_opNorm_le _ U₁ᴴ U₂ᴴ
      _ = ‖(U₁ - U₂)ᴴ‖ := by rw [Matrix.conjTranspose_sub]
      _ = ‖U₁ - U₂‖ := Matrix.l2_opNorm_conjTranspose _
  | callCtrlU ctrl =>
    simp only [QueryStep.toUnitary, QueryStep.isQuery, ↓reduceIte, one_mul]
    exact ctrlDataUnitary_sub_opNorm_le ctrl U₁ U₂
  | callCtrlUAdj ctrl =>
    simp only [QueryStep.toUnitary, QueryStep.isQuery, ↓reduceIte, one_mul]
    calc ‖ctrlDataUnitary ctrl U₁ᴴ - ctrlDataUnitary ctrl U₂ᴴ‖
        ≤ ‖U₁ᴴ - U₂ᴴ‖ := ctrlDataUnitary_sub_opNorm_le ctrl U₁ᴴ U₂ᴴ
      _ = ‖(U₁ - U₂)ᴴ‖ := by rw [Matrix.conjTranspose_sub]
      _ = ‖U₁ - U₂‖ := Matrix.l2_opNorm_conjTranspose _

private lemma queryStep_evalUnitary_sub_opNorm_le {m wq : ℕ}
    (steps : List (QueryStep m wq))
    {U₁ U₂ : Matrix (QubitVec m) (QubitVec m) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (QubitVec m) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (QubitVec m) ℂ) :
    ‖QueryStep.evalUnitary steps U₁ - QueryStep.evalUnitary steps U₂‖ ≤
      ((steps.filter QueryStep.isQuery).length : ℝ) * ‖U₁ - U₂‖ := by
  induction steps with
  | nil => simp [QueryStep.evalUnitary]
  | cons s rest ih =>
    simp only [QueryStep.evalUnitary]
    have hsplit : QueryStep.evalUnitary rest U₁ * s.toUnitary U₁ -
        QueryStep.evalUnitary rest U₂ * s.toUnitary U₂ =
        (QueryStep.evalUnitary rest U₁ - QueryStep.evalUnitary rest U₂) * s.toUnitary U₁ +
        QueryStep.evalUnitary rest U₂ * (s.toUnitary U₁ - s.toUnitary U₂) := by
      rw [sub_mul, mul_sub]; abel
    have hu1 : ‖s.toUnitary U₁‖ ≤ 1 := l2_opNorm_unitary_le_one (s.toUnitary_mem hU₁)
    have hu2 : ‖QueryStep.evalUnitary rest U₂‖ ≤ 1 :=
      l2_opNorm_unitary_le_one (QueryStep.evalUnitary_mem rest hU₂)
    have h1 : ‖(QueryStep.evalUnitary rest U₁ - QueryStep.evalUnitary rest U₂) * s.toUnitary U₁‖ ≤
        ‖QueryStep.evalUnitary rest U₁ - QueryStep.evalUnitary rest U₂‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul_of_nonneg_left hu1 (norm_nonneg _)).trans_eq (mul_one _))
    have h2 : ‖QueryStep.evalUnitary rest U₂ * (s.toUnitary U₁ - s.toUnitary U₂)‖ ≤
        ‖s.toUnitary U₁ - s.toUnitary U₂‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right hu2 (norm_nonneg _)).trans_eq (one_mul _))
    have hfilt : (((s :: rest).filter QueryStep.isQuery).length : ℝ) =
        ((rest.filter QueryStep.isQuery).length : ℝ) + (if s.isQuery then 1 else 0) := by
      cases hq : s.isQuery <;> simp [List.filter, hq, add_comm]
    rw [hsplit, hfilt, add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (h1.trans ih) (h2.trans (queryStep_toUnitary_sub_opNorm_le s U₁ U₂)))

/-- Exact hybrid telescoping bound for ANY `StatePrepQueryProgram` when replacing `U₁` by `U₂`
    (covering uncontrolled and controlled `U`/`U†` calls alike). -/
theorem statePrepQueryProgram_hybrid_vecNorm_le {m : ℕ} {Out : Type}
    (prog : StatePrepQueryProgram m Out)
    {U₁ U₂ : Matrix (QubitVec m) (QubitVec m) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (QubitVec m) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (QubitVec m) ℂ) :
    vecNorm ((prog.evalKet U₁ hU₁).vec - (prog.evalKet U₂ hU₂).vec) ≤
      (prog.queryCount : ℝ) * ‖U₁ - U₂‖ := by
  let k0 := ketTensor (stdBasisKet (QubitVec prog.workQubits) 0) (stdBasisKet (QubitVec m) 0)
  have hdiff_sq : ∑ p : QubitVec prog.workQubits × QubitVec m,
      ‖((prog.evalKet U₁ hU₁).vec - (prog.evalKet U₂ hU₂).vec) p‖ ^ 2 ≤
      ‖QueryStep.evalUnitary prog.stepOps U₁ - QueryStep.evalUnitary prog.stepOps U₂‖ ^ 2 := by
    have hrew : ∀ p, ((prog.evalKet U₁ hU₁).vec - (prog.evalKet U₂ hU₂).vec) p =
        ((QueryStep.evalUnitary prog.stepOps U₁ - QueryStep.evalUnitary prog.stepOps U₂) *ᵥ k0.vec) p := by
      intro p
      change (QueryStep.evalUnitary prog.stepOps U₁ *ᵥ k0.vec) p -
          (QueryStep.evalUnitary prog.stepOps U₂ *ᵥ k0.vec) p = _
      rw [Matrix.sub_mulVec, Pi.sub_apply]
    simp_rw [hrew]
    have hle := l2_opNorm_mulVec_sq_le
      (QueryStep.evalUnitary prog.stepOps U₁ - QueryStep.evalUnitary prog.stepOps U₂) k0.vec
    have hk0 : ∑ p, ‖k0.vec p‖ ^ 2 = 1 := vecNormSq_ket k0
    rwa [hk0, mul_one] at hle
  have hnorm_le : vecNorm ((prog.evalKet U₁ hU₁).vec - (prog.evalKet U₂ hU₂).vec) ≤
      ‖QueryStep.evalUnitary prog.stepOps U₁ - QueryStep.evalUnitary prog.stepOps U₂‖ := by
    unfold vecNorm vecNormSq
    calc Real.sqrt (∑ p, ‖((prog.evalKet U₁ hU₁).vec - (prog.evalKet U₂ hU₂).vec) p‖ ^ 2)
        ≤ Real.sqrt (‖QueryStep.evalUnitary prog.stepOps U₁ -
            QueryStep.evalUnitary prog.stepOps U₂‖ ^ 2) := Real.sqrt_le_sqrt hdiff_sq
      _ = ‖QueryStep.evalUnitary prog.stepOps U₁ - QueryStep.evalUnitary prog.stepOps U₂‖ :=
          Real.sqrt_sq (norm_nonneg _)
  exact hnorm_le.trans (queryStep_evalUnitary_sub_opNorm_le prog.stepOps hU₁ hU₂)

/-- **Part 4 of Discussion Two-Tangent Example (`sec_discussion.tex:50–54`):**
    With black-box access to `U_± = (R_Y(±θ) ⊗ I_n)(I₂ ⊗ U_φ)` (and its inverse, using the SAME
    preparation unitary `U_φ` of `|φ⟩`), `‖U_+ - U_-‖ ≤ 2√2 / L`, and ANY operational
    `StatePrepQueryProgram (n + 1) (Fin M → ℝ)` achieving `≤ ε` error on `∂_0 E` with Born-rule
    probability `≥ 2/3` on both `U_+` and `U_-` MUST make at least `L / (6 √2) = Ω(L)` queries. -/
theorem discussion_tangent_oracle_hybrid_lb {n M : ℕ} (hM : 1 ≤ M)
    (φ : Ket (QubitVec n))
    {U_φ : Matrix (QubitVec n) (QubitVec n) ℂ} (hU_φ : U_φ ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hprep : unitaryMulKet U_φ hU_φ (stdBasisKet (QubitVec n) 0) = φ)
    (P : Fin M → PauliString n) (hP0 : P ⟨0, hM⟩ = pauliIdStr n)
    {lamH ε : ℝ} (hlam : 0 < lamH) (hε : 0 < ε) (hL : 2 ≤ lamH / ε) :
    let L := lamH / ε
    let θ := Real.arcsin (2 / L)
    let Up := discussionPrepOracle U_φ θ true
    let Um := discussionPrepOracle U_φ θ false
    let hUp := discussionPrepOracle_mem_unitary hU_φ θ true
    let hUm := discussionPrepOracle_mem_unitary hU_φ θ false
    let H := discussionH n lamH
    (unitaryMulKet Up hUp (stdBasisKet (QubitVec (n + 1)) 0) = discussionTangentKet φ θ true) ∧
    (unitaryMulKet Um hUm (stdBasisKet (QubitVec (n + 1)) 0) = discussionTangentKet φ θ false) ∧
    (‖Up - Um‖ ≤ 2 * Real.sqrt 2 / L) ∧
    (∀ (prog : StatePrepQueryProgram (n + 1) (Fin M → ℝ)),
      ((2 / 3 : ℝ) ≤ probEvent (prog.runLaw Up hUp) (fun z =>
        |prog.decode z ⟨0, hM⟩ - gradDir H (MState.pure (discussionTangentKet φ θ true))
          (pauliHerm (discussionGen (P ⟨0, hM⟩)))| ≤ ε)) →
      ((2 / 3 : ℝ) ≤ probEvent (prog.runLaw Um hUm) (fun z =>
        |prog.decode z ⟨0, hM⟩ - gradDir H (MState.pure (discussionTangentKet φ θ false))
          (pauliHerm (discussionGen (P ⟨0, hM⟩)))| ≤ ε)) →
      L / (6 * Real.sqrt 2) ≤ (prog.queryCount : ℝ)) := by
  intro L θ Up Um hUp hUm H
  have hsep := discussion_tangent_first_deriv_separation hM φ P hP0 hlam hε hL
  rcases hsep with ⟨⟨hθ0, hθpi, hsin⟩, hgp, hgm, _⟩
  change 0 < θ at hθ0
  change θ ≤ Real.pi / 2 at hθpi
  change Real.sin θ = 2 / L at hsin
  have hnorm : ‖Up - Um‖ ≤ 2 * Real.sqrt 2 / L := by
    have h1 := discussionPrepOracle_sub_opNorm_le hU_φ hθ0.le hθpi
    rw [hsin] at h1
    exact h1.trans_eq (by ring)
  refine ⟨discussionPrepOracle_apply_zero φ hU_φ hprep θ true,
    discussionPrepOracle_apply_zero φ hU_φ hprep θ false, hnorm, ?_⟩
  intro prog hp_ok hm_ok
  let E : QubitVec prog.workQubits × QubitVec (n + 1) → Prop := fun z => prog.decode z ⟨0, hM⟩ < 0
  have hEp : (2 / 3 : ℝ) ≤ probEvent (prog.runLaw Up hUp) E := by
    refine le_trans hp_ok (probEvent_mono _ fun z hz => ?_)
    rw [hgp] at hz; linarith [(abs_le.mp hz).2]
  have hEm : probEvent (prog.runLaw Um hUm) E ≤ 1 / 3 := by
    have hcompl : (2 / 3 : ℝ) ≤ probEvent (prog.runLaw Um hUm) (fun z => ¬ E z) := by
      refine le_trans hm_ok (probEvent_mono _ fun z hz => ?_)
      rw [hgm] at hz; show ¬ (prog.decode z ⟨0, hM⟩ < 0); linarith [(abs_le.mp hz).1]
    have hsum := probEvent_compl (prog.runLaw Um hUm) E
    linarith
  have hpert := stdBasis_probEvent_sub_le_vecNorm (prog.evalKet Up hUp) (prog.evalKet Um hUm) E
  have hhyb := statePrepQueryProgram_hybrid_vecNorm_le prog hUp hUm
  have hdiff : (1 / 3 : ℝ) ≤ |probEvent (prog.runLaw Up hUp) E - probEvent (prog.runLaw Um hUm) E| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hchain : (1 / 3 : ℝ) ≤ (prog.queryCount : ℝ) * (2 * Real.sqrt 2 / L) := by
    calc (1 / 3 : ℝ) ≤ |probEvent (prog.runLaw Up hUp) E - probEvent (prog.runLaw Um hUm) E| := hdiff
      _ ≤ vecNorm ((prog.evalKet Up hUp).vec - (prog.evalKet Um hUm).vec) := hpert
      _ ≤ (prog.queryCount : ℝ) * ‖Up - Um‖ := hhyb
      _ ≤ (prog.queryCount : ℝ) * (2 * Real.sqrt 2 / L) :=
          mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  have hLpos : 0 < L := by positivity
  have hs2pos : 0 < 6 * Real.sqrt 2 := by positivity
  rw [div_le_iff₀ hs2pos]
  have hmul := mul_le_mul_of_nonneg_right hchain hLpos.le
  have hrhs : (prog.queryCount : ℝ) * (2 * Real.sqrt 2 / L) * L =
      (prog.queryCount : ℝ) * (2 * Real.sqrt 2) := by field_simp [hLpos.ne']
  rw [hrhs] at hmul
  linarith

/-- **Part 5 of Discussion Two-Tangent Example (`sec_discussion.tex:54–56`):**
    Direct instantiation of zero-premise Corollary L.1 (`WUP.cor_adapt_uccsd_fully_unconditional`)
    on the Discussion problem `(H = λ_H Z₀, Y₀ ⊗ P_j)` for any `M ≥ 2`, `P : Fin M → PauliString n`,
    and `0 < δ < 1/2`: ONE state-independent pair-query protocol (`B ≤ 2`, `≤ 2(n+2)` stage-2 live
    qubits, polynomial bit-certified work) simultaneously estimates ALL `M` derivatives on BOTH
    `|ψ_+⟩` and `|ψ_-⟩` (where `Δ_H(ψ_±) = 2 ε ⇒ x = 2`) to error `≤ ε / 2` with probability
    `≥ 1 - δ` using `O(L log(2 + d₀) log(M / δ)) = Õ(L)` queries! -/
theorem discussion_tangent_L1_pair_ub {n M : ℕ} (hM : 2 ≤ M)
    (P : Fin M → PauliString n)
    {lamH ε δ : ℝ} (hlam : 0 < lamH) (hε : 0 < ε) (hL : 2 ≤ lamH / ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let L := lamH / ε
    let θ := Real.arcsin (2 / L)
    let H := discussionH n lamH
    let Q : Fin M → PauliString (n + 1) := fun j => discussionGen (P j)
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    let ptomo := pauliTomoCompiledFullOracle solovayKitaevInstance
    let U_H : Matrix (QubitVec 0 × QubitVec (n + 1)) (QubitVec 0 × QubitVec (n + 1)) ℂ :=
      (1 : Matrix (QubitVec 0) (QubitVec 0) ℂ) ⊗ₖ pauliMat (singleQubitPauli (0 : Fin (n + 1)) .Z)
    ∃ (hBE : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
      (P_comp : CompiledTwoStageGradProtocol solovayKitaevInstance (n + 1) 0 (Fin M → ℝ)),
      (∀ τ : P_comp.Transcript, P_comp.batchSize τ ≤ 2 ∧ P_comp.stage2LiveQubits τ ≤ 2 * (n + 2)) ∧
      ∀ (φ : Ket (QubitVec n)) (s : Bool),
        let ψ := discussionTangentKet φ θ s
        1 - δ ≤ probEvent (P_comp.compiledRunLaw U_H hBE.1 finDirac0
            (fun _ => 1) (fun _ => Submonoid.one_mem _) ψ) (fun τ =>
          (P_comp.totalQueries τ : ℝ) ≤
            (8 * (25500000 * (1 + ptomo.constC))) * L *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
          (∀ j : Fin M, |P_comp.output τ j - gradDir H (MState.pure ψ) (pauliHerm (Q j))| ≤ ε / 2)) := by
  intro L θ H Q d₀ ptomo U_H
  have hBE : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0 := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have hZ := pauliMat_unitary (singleQubitPauli (0 : Fin (n + 1)) .Z)
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hZ
      dsimp only [U_H]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hZ, Matrix.one_kronecker_one]
    · have hzb : zeroBlock U_H = pauliMat (singleQubitPauli (0 : Fin (n + 1)) .Z) := by
        ext x y; simp [zeroBlock, U_H]
      have hHmat : (((lamH⁻¹ : ℝ) : ℂ) • H.mat) = pauliMat (singleQubitPauli (0 : Fin (n + 1)) .Z) := by
        ext x y
        simp only [H, discussionH, HermitianMat.mat_smul, pauliHerm_mat, Matrix.smul_apply,
          Complex.real_smul, smul_eq_mul]
        rw [← mul_assoc]
        have hinv : ((lamH⁻¹ : ℝ) : ℂ) * (lamH : ℂ) = 1 := by
          exact_mod_cast inv_mul_cancel₀ hlam.ne'
        rw [hinv, one_mul]
      rw [hzb, hHmat, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  have hcomm_eq : pauliCommMatrix Q = pauliCommMatrix P := by
    ext i j
    simp only [pauliCommMatrix, Matrix.of_apply, pauliSymplectic, Q, discussionGen, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    have hYY : pauli1Symplectic Pauli1.Y Pauli1.Y = 0 := by decide
    rw [hYY, zero_add]
  let β_mat : Fin M → Fin M → ℝ := fun b j => if b = j then 1 else 0
  have hβ_row : ∀ b : Fin M, ∑ j : Fin M, |β_mat b j| ≤ 1 := by
    intro b
    rw [Finset.sum_eq_single b]
    · simp [β_mat]
    · intro j _ hjb; simp [β_mat, Ne.symm hjb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  have hcor := WUP.cor_adapt_uccsd_fully_unconditional (n := n + 1) (M := M) (a_H := 0) (B_tied := M)
    hM H hlam U_H hBE Q finDirac0 (fun _ => 1) (fun _ => Submonoid.one_mem _)
    (T := 1) zero_lt_one β_mat le_rfl hβ_row hε hδ0 hδ1
  rcases hcor with ⟨P_comp, _, _, _, _, hτ_all, hψ_all⟩
  refine ⟨hBE, P_comp, ?_, ?_⟩
  · intro τ
    have ht := hτ_all τ
    exact ⟨ht.2.2.2.2.1, by simpa using ht.2.2.2.2.2.1⟩
  · intro φ s ψ
    have hLpos : 0 < L := by positivity
    have h2L_pos : 0 < 2 / L := div_pos (by norm_num) hLpos
    have h2L_le1 : 2 / L ≤ 1 := (div_le_one hLpos).mpr hL
    have hθ0 : 0 < θ := Real.arcsin_pos.mpr h2L_pos
    have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (2 / L)
    have hsin : Real.sin θ = 2 / L := Real.sin_arcsin (by linarith) h2L_le1
    have hΔ : vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) = 2 * ε := by
      have hs := discussionH_std_tangent φ hlam hθ0 hθpi s
      rw [hs, hsin]; dsimp only [L]; field_simp [hε.ne', hlam.ne']
    have hx : max 1 (vecNorm ((H.mat - ((MState.pure ψ).exp_val H : ℂ) • 1) *ᵥ ψ.vec) * 1 / ε) = 2 := by
      rw [hΔ, mul_one, mul_div_cancel_right₀ _ hε.ne']
      norm_num
    have hspec := hψ_all ψ
    refine le_trans hspec (probEvent_mono _ fun τ hτ => ?_)
    rcases hτ with ⟨hq, _, hacc⟩
    rw [hx, hcomm_eq, mul_one] at hq
    refine ⟨?_, ?_⟩
    · calc (P_comp.totalQueries τ : ℝ)
          ≤ (25500000 * (1 + ptomo.constC)) * 1 ^ 5 * L * 2 ^ 3 *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := hq
        _ = (8 * (25500000 * (1 + ptomo.constC))) * L *
              paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by ring
    · intro j
      have hj := hacc j
      have htarg : (∑ k : Fin M, β_mat j k * (1 * probExpect finDirac0 (fun _ =>
          gradDir H (MState.pure ψ) (unitaryConjHerm 1 (pauliHerm (Q k)))))) =
          gradDir H (MState.pure ψ) (pauliHerm (Q j)) := by
        rw [Finset.sum_eq_single j]
        · simp only [β_mat, ↓reduceIte, one_mul, probExpect, Fin.sum_univ_one, finDirac0]
          change (1 : ℝ) * gradDir H (MState.pure ψ) (unitaryConjHerm 1 (pauliHerm (Q j))) = _
          rw [one_mul]; congr 1
          apply Subtype.ext
          change (1 : Matrix (QubitVec (n + 1)) (QubitVec (n + 1)) ℂ) * (pauliHerm (Q j)).mat *
            (1 : Matrix (QubitVec (n + 1)) (QubitVec (n + 1)) ℂ)ᴴ = (pauliHerm (Q j)).mat
          simp
        · intro k _ hkj; simp [β_mat, Ne.symm hkj]
        · intro hj'; exact (hj' (Finset.mem_univ j)).elim
      dsimp only at hj
      rwa [htarg] at hj

/-- **Unified Discussion Two-Tangent Theorem (`sec_discussion.tex:35–56`):**
    Combines all 5 checks of Item 25 for arbitrary `n`, arbitrary pure `φ`, arbitrary Pauli list
    `P : Fin M → PauliString n` (`M ≥ 2`, `P 0 = I`), and `sin θ = 2 / L` (`L = λ_H / ε ≥ 2`):
    (1) identical `H` outcomes & `Δ_H = 2 ε`;
    (2) exact first derivative & `4 ε` separation;
    (3) exact `(1 - 4/L²)^N` overlap & `N ≥ L²/36` unrestricted-batch copy LB;
    (4) `‖U_+ - U_-‖ ≤ 2√2/L` & `Ω(L)` operational query hybrid LB;
    (5) `Õ(L)` pair-query UB via zero-premise Corollary L.1 (`WUP.cor_adapt_uccsd_fully_unconditional`). -/
theorem discussion_two_tangent_complete {n M : ℕ} (hM : 2 ≤ M)
    (φ : Ket (QubitVec n))
    (P : Fin M → PauliString n) (hP0 : P ⟨0, by omega⟩ = pauliIdStr n)
    {lamH ε δ : ℝ} (hlam : 0 < lamH) (hε : 0 < ε) (hL : 2 ≤ lamH / ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let hM1 : 1 ≤ M := by omega
    let L := lamH / ε
    let θ := Real.arcsin (2 / L)
    let ψp := discussionTangentKet φ θ true
    let ψm := discussionTangentKet φ θ false
    let H := discussionH n lamH
    let U_φ := statePrepUnitaryOfKet φ
    let hU_φ := statePrepUnitaryOfKet_mem φ
    let Up := discussionPrepOracle U_φ θ true
    let Um := discussionPrepOracle U_φ θ false
    let hUp := discussionPrepOracle_mem_unitary hU_φ θ true
    let hUm := discussionPrepOracle_mem_unitary hU_φ θ false
    ((discussionZ0POVM n).measure (MState.pure ψp) = (discussionZ0POVM n).measure (MState.pure ψm) ∧
     vecNorm ((H.mat - ((MState.pure ψp).exp_val H : ℂ) • 1) *ᵥ ψp.vec) = 2 * ε ∧
     vecNorm ((H.mat - ((MState.pure ψm).exp_val H : ℂ) • 1) *ᵥ ψm.vec) = 2 * ε) ∧
    (gradDir H (MState.pure ψp) (pauliHerm (discussionGen (P ⟨0, hM1⟩))) = -(2 * ε) ∧
     gradDir H (MState.pure ψm) (pauliHerm (discussionGen (P ⟨0, hM1⟩))) = 2 * ε) ∧
    ((∀ N : ℕ, ‖vecInner (ketTensorPow ψp N).vec (ketTensorPow ψm N).vec‖ ^ 2 = (1 - 4 / L ^ 2) ^ N) ∧
     (∀ {Out : Type} [Fintype Out] [DecidableEq Out] {B N : ℕ}
       (Prot : AdaptiveBatchProtocol (QubitVec (n + 1)) Out B)
       (_hle : ∀ τ : AdaptiveBatchProtocol.Transcript Prot,
         AdaptiveBatchProtocol.transcriptCopies τ ≤ N) (est : Out → Fin M → ℝ),
       (2 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.protocolLaw Prot (MState.pure ψp))
         (fun o => |est o ⟨0, hM1⟩ - gradDir H (MState.pure ψp) (pauliHerm (discussionGen (P ⟨0, hM1⟩)))| ≤ ε) →
       (2 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.protocolLaw Prot (MState.pure ψm))
         (fun o => |est o ⟨0, hM1⟩ - gradDir H (MState.pure ψm) (pauliHerm (discussionGen (P ⟨0, hM1⟩)))| ≤ ε) →
       L ^ 2 / 36 ≤ (N : ℝ))) ∧
    (‖Up - Um‖ ≤ 2 * Real.sqrt 2 / L ∧
     ∀ (prog : StatePrepQueryProgram (n + 1) (Fin M → ℝ)),
       (2 / 3 : ℝ) ≤ probEvent (prog.runLaw Up hUp) (fun z =>
         |prog.decode z ⟨0, hM1⟩ - gradDir H (MState.pure ψp) (pauliHerm (discussionGen (P ⟨0, hM1⟩)))| ≤ ε) →
       (2 / 3 : ℝ) ≤ probEvent (prog.runLaw Um hUm) (fun z =>
         |prog.decode z ⟨0, hM1⟩ - gradDir H (MState.pure ψm) (pauliHerm (discussionGen (P ⟨0, hM1⟩)))| ≤ ε) →
       L / (6 * Real.sqrt 2) ≤ (prog.queryCount : ℝ)) ∧
    (∃ (hBE : IsBlockEncoding
          ((1 : Matrix (QubitVec 0) (QubitVec 0) ℂ) ⊗ₖ pauliMat (singleQubitPauli (0 : Fin (n + 1)) .Z))
          (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
        (P_comp : CompiledTwoStageGradProtocol solovayKitaevInstance (n + 1) 0 (Fin M → ℝ)),
      (∀ τ : P_comp.Transcript, P_comp.batchSize τ ≤ 2 ∧ P_comp.stage2LiveQubits τ ≤ 2 * (n + 2)) ∧
      ∀ s : Bool,
        let ψ := discussionTangentKet φ θ s
        1 - δ ≤ probEvent (P_comp.compiledRunLaw _ hBE.1 finDirac0
            (fun _ => 1) (fun _ => Submonoid.one_mem _) ψ) (fun τ =>
          (P_comp.totalQueries τ : ℝ) ≤
            (8 * (25500000 * (1 + (pauliTomoCompiledFullOracle solovayKitaevInstance).constC))) * L *
              paperLog (2 + (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ)) * paperLog ((M : ℝ) / δ) ∧
          (∀ j : Fin M, |P_comp.output τ j - gradDir H (MState.pure ψ) (pauliHerm (discussionGen (P j)))| ≤ ε / 2))) := by
  intro hM1 L θ ψp ψm H U_φ hU_φ Up Um hUp hUm
  have hsep := discussion_tangent_first_deriv_separation hM1 φ P hP0 hlam hε hL
  rcases hsep with ⟨⟨hθ0, hθpi, hsin⟩, hgp, hgm, _⟩
  have hident := discussion_tangent_H_identical_outcomes φ hlam hθ0 hθpi
  have hprod : lamH * Real.sin θ = 2 * ε := by
    change lamH * Real.sin (Real.arcsin (2 / (lamH / ε))) = 2 * ε
    rw [hsin]; field_simp [hε.ne', hlam.ne']
  have hcopy := discussion_tangent_overlap_and_copy_lb hM1 φ P hP0 hlam hε hL
  have hhyb := discussion_tangent_oracle_hybrid_lb hM1 φ hU_φ (statePrepUnitaryOfKet_apply_zero φ)
    P hP0 hlam hε hL
  have hub := discussion_tangent_L1_pair_ub hM P hlam hε hL hδ0 hδ1
  refine ⟨⟨hident.1, by rw [hident.2.2.2.2.2.1, hprod], by rw [hident.2.2.2.2.2.2, hprod]⟩,
    ⟨hgp, hgm⟩, ⟨hcopy.2.1, hcopy.2.2⟩, ⟨hhyb.2.2.1, hhyb.2.2.2⟩, ?_⟩
  rcases hub with ⟨hBE, P_comp, hres, hacc⟩
  exact ⟨hBE, P_comp, hres, fun s => hacc φ s⟩

end DiscussionTwoTangent

/-! ## Section 2: Expository Overview Derivations (`sec_overview.tex:70–76, 239–247`) -/

section OverviewDerivations

private lemma qubitSign_sq_one (b : Qubit) : qubitSign b ^ 2 = 1 := by
  fin_cases b <;> simp [qubitSign]

private lemma qubitSign_flip (b : Qubit) : qubitSign (1 - b) = -qubitSign b := by
  fin_cases b <;> simp [qubitSign]

private lemma sum_qubitSign_eq_zero {M : ℕ} (j : Fin M) :
    ∑ z : QubitVec M, (qubitSign (z j) : ℂ) = 0 := by
  have hneg : ∑ z : QubitVec M, (qubitSign (z j) : ℂ) =
      -(∑ z : QubitVec M, (qubitSign (z j) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun z _ => Function.update z j (1 - z j))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro z₁ _ z₂ _ h
      funext k
      by_cases hk : k = j
      · subst hk
        have h1 := congrFun h k
        simp only [Function.update_self] at h1
        generalize hq1 : z₁ k = q1
        generalize hq2 : z₂ k = q2
        rw [hq1, hq2] at h1
        fin_cases q1 <;> fin_cases q2 <;> simp_all
      · have h1 := congrFun h k
        simpa [Function.update_of_ne hk] using h1
    · intro z _
      refine ⟨Function.update z j (1 - z j), Finset.mem_univ _, ?_⟩
      ext k; by_cases hk : k = j
      · subst hk; simp only [Function.update_self]
        generalize hq : z k = q; fin_cases q <;> decide
      · simp [Function.update_of_ne hk]
    · intro z _
      rw [Function.update_self, qubitSign_flip]; push_cast; ring
  linear_combination hneg / 2

private lemma overview_branchH_sq {n M : ℕ}
    (P : Fin M → PauliString n)
    (hanti : ∀ i j : Fin M, i ≠ j → pauliMat (P i) * pauliMat (P j) = -(pauliMat (P j) * pauliMat (P i)))
    (u : ℝ) (z : QubitVec M) :
    (branchH (0 : HermitianMat (QubitVec n) ℂ) (fun i => (1 / 2 : ℝ) • pauliHerm (P i)) u z).mat *
      (branchH (0 : HermitianMat (QubitVec n) ℂ) (fun i => (1 / 2 : ℝ) • pauliHerm (P i)) u z).mat =
      ((((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ)) • 1 := by
  let R : Fin M → HermitianMat (QubitVec n) ℂ := fun i => (1 / 2 : ℝ) • pauliHerm (P i)
  change (branchH (0 : HermitianMat (QubitVec n) ℂ) R u z).mat *
      (branchH (0 : HermitianMat (QubitVec n) ℂ) R u z).mat = _
  have hdef : (branchH (0 : HermitianMat (QubitVec n) ℂ) R u z).mat =
      ∑ i : Fin M, (((u * qubitSign (z i) / 2 : ℝ) : ℂ)) • pauliMat (P i) := by
    simp only [branchH, zero_add, HermitianMat.mat_finset_sum, HermitianMat.mat_smul, R, pauliHerm_mat]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext x y; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast; ring
  rw [hdef, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hoff : ∀ i : Fin M,
      ∑ j : Fin M, (((u * qubitSign (z i) / 2 : ℝ) : ℂ) * ((u * qubitSign (z j) / 2 : ℝ) : ℂ)) •
        (pauliMat (P i) * pauliMat (P j)) =
      (((u ^ 2 / 4 : ℝ) : ℂ)) • 1 +
      ∑ j ∈ Finset.univ.erase i,
        (((u * qubitSign (z i) / 2 : ℝ) : ℂ) * ((u * qubitSign (z j) / 2 : ℝ) : ℂ)) •
          (pauliMat (P i) * pauliMat (P j)) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), pauliMat_sq_one]
    congr 1
    have hqs := qubitSign_sq_one (z i)
    have hr : (u * qubitSign (z i) / 2) * (u * qubitSign (z i) / 2) = u ^ 2 / 4 := by
      nlinarith [hqs]
    have hsc : ((u * qubitSign (z i) / 2 : ℝ) : ℂ) * ((u * qubitSign (z i) / 2 : ℝ) : ℂ) =
        ((u ^ 2 / 4 : ℝ) : ℂ) := by exact_mod_cast hr
    rw [hsc]
  simp_rw [hoff, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hcancel : ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
      (((u * qubitSign (z i) / 2 : ℝ) : ℂ) * ((u * qubitSign (z j) / 2 : ℝ) : ℂ)) •
        (pauliMat (P i) * pauliMat (P j)) = 0 := by
    set f : Fin M → Fin M → Matrix (QubitVec n) (QubitVec n) ℂ := fun i j =>
      (((u * qubitSign (z i) / 2 : ℝ) : ℂ) * ((u * qubitSign (z j) / 2 : ℝ) : ℂ)) •
        (pauliMat (P i) * pauliMat (P j))
    have hskew : ∀ i j : Fin M, i ≠ j → f i j = -f j i := fun i j hij => by
      simp only [f, hanti i j hij, smul_neg, mul_comm]
    have hsum_eq : ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, f i j =
        ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 ≠ p.2), f p.1 p.2 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp
        simp [Finset.mem_filter, Ne.symm hp.1]
      · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨i, j⟩, by simp [Ne.symm hp], rfl⟩
      · intro _ _; rfl
    have hneg : ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 ≠ p.2), f p.1 p.2 =
        -(∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 ≠ p.2), f p.1 p.2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact Ne.symm hp
      · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨(j, i), by simp [Ne.symm hp], rfl⟩
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hskew i j hp
    rw [hsum_eq]
    ext x y
    have hxy := congrFun₂ hneg x y
    simp only [Matrix.neg_apply] at hxy
    simp only [Matrix.zero_apply]
    linear_combination hxy / 2
  rw [hcancel, add_zero, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1; push_cast; ring

private lemma overview_branchH_evol {n M : ℕ} (hM : 1 ≤ M)
    (P : Fin M → PauliString n)
    (hanti : ∀ i j : Fin M, i ≠ j → pauliMat (P i) * pauliMat (P j) = -(pauliMat (P j) * pauliMat (P i)))
    (u : ℝ) (z : QubitVec M) :
    let R : Fin M → HermitianMat (QubitVec n) ℂ := fun i => (1 / 2 : ℝ) • pauliHerm (P i)
    let α : ℝ := u * Real.sqrt (M : ℝ) / 2
    unitaryEvol (branchH (0 : HermitianMat (QubitVec n) ℂ) R u z) 1 =
      ((Real.cos α : ℝ) : ℂ) • 1 +
      ((-(Complex.I * ((Real.sin α / α : ℝ) : ℂ))) : ℂ) • (branchH 0 R u z).mat := by
  intro R α
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hα_sq : α ^ 2 = (M : ℝ) * u ^ 2 / 4 := by
    dsimp only [α]; rw [div_pow, mul_pow, Real.sq_sqrt hMpos.le]; ring
  have hbranch_sq := overview_branchH_sq P hanti u z
  by_cases hu0 : u = 0
  · subst hu0
    have h0 : branchH (0 : HermitianMat (QubitVec n) ℂ) R 0 z = 0 := by
      apply Subtype.ext; ext x y; simp [branchH]
    have hα0 : α = 0 := by simp [α]
    rw [h0, hα0]
    simp only [Real.cos_zero, Real.sin_zero, zero_div, Complex.ofReal_zero, mul_zero, neg_zero,
      zero_smul, add_zero, Complex.ofReal_one, one_smul]
    symm
    exact unitaryEvol_unique_of_hasDerivAt 0 (g := fun _ => (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
      rfl (fun s => by simpa using hasDerivAt_const s (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) 1
  · have hαne : α ≠ 0 := div_ne_zero (mul_ne_zero hu0 hsMpos.ne') (by norm_num)
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec n)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec n)
    let _ : NormedAlgebra ℝ (Matrix (QubitVec n) (QubitVec n) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
    let Hz := branchH (0 : HermitianMat (QubitVec n) ℂ) R u z
    let g : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ := fun t =>
      ((Real.cos (α * t) : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) +
      ((-(Complex.I * ((Real.sin (α * t) / α : ℝ) : ℂ))) : ℂ) • Hz.mat
    have hg0 : g 0 = 1 := by simp [g]
    have hgd : ∀ s : ℝ, HasDerivAt g (((-Complex.I) • Hz.mat) * g s) s := by
      intro s
      have hlin : HasDerivAt (fun t : ℝ => α * t) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      have hr1 : HasDerivAt (fun t : ℝ => Real.cos (α * t)) (-Real.sin (α * s) * α) s :=
        (Real.hasDerivAt_cos (α * s)).comp s hlin
      have h1 : HasDerivAt (fun t : ℝ => ((Real.cos (α * t) : ℝ) : ℂ))
          (((-Real.sin (α * s) * α : ℝ) : ℂ)) s :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr1
      have hr2 : HasDerivAt (fun t : ℝ => Real.sin (α * t) / α) (Real.cos (α * s)) s := by
        refine (((Real.hasDerivAt_sin (α * s)).comp s hlin).div_const α).congr_deriv ?_
        field_simp [hαne]
      have h2 : HasDerivAt (fun t : ℝ => -(Complex.I * ((Real.sin (α * t) / α : ℝ) : ℂ)))
          (-(Complex.I * ((Real.cos (α * s) : ℝ) : ℂ))) s := by
        have hc : HasDerivAt (fun t : ℝ => ((Real.sin (α * t) / α : ℝ) : ℂ))
            ((Real.cos (α * s) : ℝ) : ℂ) s :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr2
        exact (hc.const_mul Complex.I).neg
      have hsum := (h1.smul_const (1 : Matrix (QubitVec n) (QubitVec n) ℂ)).add (h2.smul_const Hz.mat)
      refine hsum.congr_deriv ?_
      dsimp only [g]
      have hHz_sq : Hz.mat * Hz.mat = ((((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ)) • 1 := hbranch_sq
      rw [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hHz_sq, ← hα_sq, smul_smul, smul_smul, smul_smul, add_comm]
      congr 1
      · congr 1; ring
      · congr 1
        have hr : -Real.sin (α * s) * α = (-1) * (Real.sin (α * s) / α) * α ^ 2 := by
          field_simp [hαne]
        have hc : ((-Real.sin (α * s) * α : ℝ) : ℂ) =
            ((-1 : ℝ) : ℂ) * ((Real.sin (α * s) / α : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ) := by
          exact_mod_cast hr
        rw [hc, Complex.ofReal_neg, Complex.ofReal_one]
        linear_combination -(((Real.sin (α * s) / α : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ)) * Complex.I_sq
    have huniq := unitaryEvol_unique_of_hasDerivAt Hz hg0 hgd 1
    simpa [g, Hz] using huniq.symm

private lemma overview_probeYMean_exact {n M : ℕ} (hM : 1 ≤ M)
    (P : Fin M → PauliString n)
    (hanti : ∀ i j : Fin M, i ≠ j → pauliMat (P i) * pauliMat (P j) = -(pauliMat (P j) * pauliMat (P i)))
    (u : ℝ) (ω : MState (QubitVec n)) (i : Fin M) :
    let R : Fin M → HermitianMat (QubitVec n) ℂ := fun j => (1 / 2 : ℝ) • pauliHerm (P j)
    probeYMean 0 R u ω i =
      ω.exp_val (pauliHerm (P i)) * Real.sin (u * Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) := by
  intro R
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  let α : ℝ := u * Real.sqrt (M : ℝ) / 2
  have hbranch_sq := fun z => overview_branchH_sq P hanti u z
  have hbranch_evol := fun z => overview_branchH_evol hM P hanti u z
  have hU_block : unitaryEvol (weakMeasH (0 : HermitianMat (QubitVec n) ℂ) R u) 1 =
      WeakMeasurement.blockDiag (fun z => unitaryEvol (branchH 0 R u z) 1) :=
    unitaryEvol_blockDiag (branchH 0 R u) 1
  unfold probeYMean weakMeasState
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]
  change (((unitaryEvol (weakMeasH 0 R u) 1 * ((MState.pure (ketPlusAll M)).m ⊗ₖ ω.m) *
      (unitaryEvol (weakMeasH 0 R u) 1)ᴴ) *
    (pauliMat (probePauli M i .Y) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))).trace).re = _
  rw [hU_block, WeakMeasurement.blockDiag_conjTranspose]
  have htr : ((WeakMeasurement.blockDiag (fun z => unitaryEvol (branchH 0 R u z) 1) *
      ((MState.pure (ketPlusAll M)).m ⊗ₖ ω.m) *
      WeakMeasurement.blockDiag (fun z => (unitaryEvol (branchH 0 R u z) 1)ᴴ)) *
      (pauliMat (probePauli M i .Y) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))).trace =
      ∑ z : QubitVec M, (((2 : ℝ) ^ M)⁻¹ : ℂ) *
        pauli1Mat Pauli1.Y (Function.update z i (1 - z i) i) (z i) *
        ((unitaryEvol (branchH 0 R u z) 1 * ω.m *
          (unitaryEvol (branchH 0 R u (Function.update z i (1 - z i))) 1)ᴴ).trace) := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hplus : ∀ z₁ z₂ : QubitVec M, (MState.pure (ketPlusAll M)).m z₁ z₂ = (((2 : ℝ) ^ M)⁻¹ : ℂ) := by
      intro z₁ z₂
      change (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) *
        starRingEnd ℂ (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) = (((2 : ℝ) ^ M)⁻¹ : ℂ)
      rw [Complex.conj_ofReal]
      have hr : (1 / Real.sqrt 2 : ℝ) ^ M * (1 / Real.sqrt 2 : ℝ) ^ M = ((2 : ℝ) ^ M)⁻¹ := by
        rw [← mul_pow, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
      have hc : (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) =
          ((((2 : ℝ) ^ M)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hr
      simpa using hc
    have hdiag : ∀ x : QubitVec n,
        ((WeakMeasurement.blockDiag (fun w => unitaryEvol (branchH 0 R u w) 1) *
          ((MState.pure (ketPlusAll M)).m ⊗ₖ ω.m) *
          WeakMeasurement.blockDiag (fun w => (unitaryEvol (branchH 0 R u w) 1)ᴴ)) *
          (pauliMat (probePauli M i .Y) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))) (z, x) (z, x) =
        (((2 : ℝ) ^ M)⁻¹ : ℂ) * pauli1Mat Pauli1.Y (Function.update z i (1 - z i) i) (z i) *
          (unitaryEvol (branchH 0 R u z) 1 * ω.m *
            (unitaryEvol (branchH 0 R u (Function.update z i (1 - z i))) 1)ᴴ) x x := by
      intro x
      let z' : QubitVec M := Function.update z i (1 - z i)
      have hYi : ∀ w : QubitVec M, pauliMat (probePauli M i .Y) w z =
          if w = z' then pauli1Mat Pauli1.Y (z' i) (z i) else 0 := by
        intro w
        rw [pauliMat_apply]
        by_cases hw : w = z'
        · subst hw
          simp only [↓reduceIte]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have h1 : ∏ j ∈ Finset.univ.erase i, pauli1Mat (probePauli M i .Y j) (z' j) (z j) = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hzj : z' j = z j := Function.update_of_ne hji _ _
            simp only [probePauli, hji, ↓reduceIte, pauli1Mat, Matrix.one_apply, hzj]
          rw [h1, mul_one]; simp [probePauli]
        · simp only [hw, ↓reduceIte]
          have hex : ∃ j : Fin M, w j ≠ z' j := by
            by_contra hall; push Not at hall; exact hw (funext hall)
          rcases hex with ⟨j, hj⟩
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          by_cases hji : j = i
          · subst hji
            simp only [probePauli, ↓reduceIte, pauli1Mat]
            have hne : w j ≠ 1 - z j := by simpa [z'] using hj
            generalize hqw : w j = qw
            generalize hqz : z j = qz
            rw [hqw, hqz] at hne
            fin_cases qw <;> fin_cases qz <;> simp_all [Qubit.Y]
          · simp only [probePauli, hji, ↓reduceIte, pauli1Mat, Matrix.one_apply]
            have hne : w j ≠ z j := by simpa [z', Function.update_of_ne hji] using hj
            simp [hne]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z']
      · rw [Finset.sum_eq_single x]
        · simp only [Matrix.kroneckerMap_apply, hYi z', ↓reduceIte, Matrix.one_apply, mul_one]
          have hmid : (WeakMeasurement.blockDiag (fun w => unitaryEvol (branchH 0 R u w) 1) *
              ((MState.pure (ketPlusAll M)).m ⊗ₖ ω.m) *
              WeakMeasurement.blockDiag (fun w => (unitaryEvol (branchH 0 R u w) 1)ᴴ)) (z, x) (z', x) =
              (((2 : ℝ) ^ M)⁻¹ : ℂ) *
                (unitaryEvol (branchH 0 R u z) 1 * ω.m * (unitaryEvol (branchH 0 R u z') 1)ᴴ) x x := by
            have hleft : ∀ y : QubitVec n,
                (WeakMeasurement.blockDiag (fun w => unitaryEvol (branchH 0 R u w) 1) *
                  ((MState.pure (ketPlusAll M)).m ⊗ₖ ω.m)) (z, x) (z', y) =
                (((2 : ℝ) ^ M)⁻¹ : ℂ) * (unitaryEvol (branchH 0 R u z) 1 * ω.m) x y := by
              intro y
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z]
              · simp only [WeakMeasurement.blockDiag, Matrix.of_apply, ↓reduceIte,
                  Matrix.kroneckerMap_apply, hplus z z', Matrix.mul_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
              · intro w _ hw; refine Finset.sum_eq_zero fun k _ => by
                  simp [WeakMeasurement.blockDiag, Ne.symm hw]
              · intro h; exact (h (Finset.mem_univ z)).elim
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z']
            · simp_rw [hleft]
              simp only [WeakMeasurement.blockDiag, Matrix.of_apply, ↓reduceIte]
              rw [Matrix.mul_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
            · intro w _ hw; refine Finset.sum_eq_zero fun y _ => by
                simp [WeakMeasurement.blockDiag, hw]
            · intro h; exact (h (Finset.mem_univ z')).elim
          rw [hmid]; ring
        · intro y _ hy; simp [Matrix.kroneckerMap_apply, hy]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      · intro w _ hw
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [Matrix.kroneckerMap_apply, hYi w]
        simp only [hw, ↓reduceIte, zero_mul, mul_zero]
      · intro hz'; exact (hz' (Finset.mem_univ z')).elim
    simp only [Matrix.diag_apply]
    simp_rw [hdiag, ← Finset.mul_sum]
    rfl
  rw [htr]
  have hterm : ∀ z : QubitVec M,
      pauli1Mat Pauli1.Y (Function.update z i (1 - z i) i) (z i) *
        (unitaryEvol (branchH 0 R u z) 1 * ω.m *
          (unitaryEvol (branchH 0 R u (Function.update z i (1 - z i))) 1)ᴴ).trace =
      ((Real.sin (u * Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) : ℝ) : ℂ) * (ω.m * pauliMat (P i)).trace +
      (Complex.I * (qubitSign (z i) : ℂ) * (((Real.cos α : ℝ) : ℂ) ^ 2 +
        ((Real.sin α / α : ℝ) : ℂ) ^ 2 * (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ))) +
      ((Real.sin α / α : ℝ) : ℂ) ^ 2 * Complex.I * (qubitSign (z i) : ℂ) *
        (ω.m * ((branchH 0 R u (Function.update z i (1 - z i))).mat * (branchH 0 R u z).mat -
          (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ) • 1)).trace := by
    intro z
    let z' := Function.update z i (1 - z i)
    have hY_entry : pauli1Mat Pauli1.Y (z' i) (z i) = Complex.I * (qubitSign (z i) : ℂ) := by
      simp only [z', Function.update_self, pauli1Mat, qubitSign]
      generalize hq : z i = q; fin_cases q <;> simp [Qubit.Y]
    have hHz_diff : (branchH (0 : HermitianMat (QubitVec n) ℂ) R u z').mat -
        (branchH (0 : HermitianMat (QubitVec n) ℂ) R u z).mat =
        ((-(u * qubitSign (z i)) : ℝ) : ℂ) • pauliMat (P i) := by
      ext x y
      simp only [branchH, zero_add, HermitianMat.mat_finset_sum, HermitianMat.mat_smul, R,
        pauliHerm_mat, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp only [z', Function.update_self, qubitSign_flip]; push_cast; ring
      · intro j _ hji; dsimp only [z']; rw [Function.update_of_ne hji, sub_self]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hbranch_evol z, hbranch_evol z', Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, (branchH 0 R u z').H]
    have hstar_c : star ((Real.cos α : ℝ) : ℂ) = ((Real.cos α : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hstar_s : star (-(Complex.I * ((Real.sin α / α : ℝ) : ℂ))) =
        Complex.I * ((Real.sin α / α : ℝ) : ℂ) := by
      rw [Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hstar_c, hstar_s, hY_entry]
    have hcyc : (((((Real.cos α : ℝ) : ℂ) • 1 +
          (-(Complex.I * ((Real.sin α / α : ℝ) : ℂ))) • (branchH 0 R u z).mat) * ω.m *
        (((Real.cos α : ℝ) : ℂ) • 1 +
          (Complex.I * ((Real.sin α / α : ℝ) : ℂ)) • (branchH 0 R u z').mat)).trace) =
        (ω.m * ((((Real.cos α : ℝ) : ℂ) • 1 +
            (Complex.I * ((Real.sin α / α : ℝ) : ℂ)) • (branchH 0 R u z').mat) *
          (((Real.cos α : ℝ) : ℂ) • 1 +
            (-(Complex.I * ((Real.sin α / α : ℝ) : ℂ))) • (branchH 0 R u z).mat))).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    rw [hcyc]
    have hprod : (((Real.cos α : ℝ) : ℂ) • 1 +
          (Complex.I * ((Real.sin α / α : ℝ) : ℂ)) • (branchH 0 R u z').mat) *
        (((Real.cos α : ℝ) : ℂ) • 1 +
          (-(Complex.I * ((Real.sin α / α : ℝ) : ℂ))) • (branchH 0 R u z).mat) =
        (((Real.cos α : ℝ) : ℂ) ^ 2 +
          ((Real.sin α / α : ℝ) : ℂ) ^ 2 * (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ)) • 1 +
        (Complex.I * ((Real.cos α : ℝ) : ℂ) * ((Real.sin α / α : ℝ) : ℂ)) •
          ((branchH 0 R u z').mat - (branchH 0 R u z).mat) +
        ((Real.sin α / α : ℝ) : ℂ) ^ 2 • ((branchH 0 R u z').mat * (branchH 0 R u z).mat -
          (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ) • 1) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        smul_smul, smul_sub]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(((Real.sin α / α : ℝ) : ℂ) ^ 2 *
        ((branchH 0 R u z').mat * (branchH 0 R u z).mat) x y) * Complex.I_sq
    have htrω : ω.m.trace = 1 := by simp
    rw [hprod, hHz_diff, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.mul_one, htrω]
    simp only [smul_eq_mul]
    have hcoeff : Complex.I * (qubitSign (z i) : ℂ) *
        (Complex.I * ((Real.cos α : ℝ) : ℂ) * ((Real.sin α / α : ℝ) : ℂ) *
          ((-(u * qubitSign (z i)) : ℝ) : ℂ)) =
        ((Real.sin (u * Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) : ℝ) : ℂ) := by
      have hqs : (qubitSign (z i) : ℂ) ^ 2 = 1 := by exact_mod_cast qubitSign_sq_one (z i)
      by_cases hu0 : u = 0
      · subst hu0; simp [α]
      · have h2α : 2 * α = u * Real.sqrt (M : ℝ) := by dsimp only [α]; ring
        have hsin2 : Real.sin (u * Real.sqrt (M : ℝ)) = 2 * Real.sin α * Real.cos α := by
          rw [← h2α, Real.sin_two_mul]
        have hreal : Real.cos α * (Real.sin α / α) * u =
            Real.sin (u * Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) := by
          rw [hsin2]; dsimp only [α]; field_simp [hsMpos.ne', hu0]
        have hreal_c : ((Real.cos α : ℝ) : ℂ) * ((Real.sin α / α : ℝ) : ℂ) * (u : ℂ) =
            ((Real.sin (u * Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) : ℝ) : ℂ) := by
          exact_mod_cast hreal
        rw [Complex.ofReal_neg, Complex.ofReal_mul]
        calc Complex.I * (qubitSign (z i) : ℂ) *
              (Complex.I * ((Real.cos α : ℝ) : ℂ) * ((Real.sin α / α : ℝ) : ℂ) *
                -((u : ℂ) * (qubitSign (z i) : ℂ)))
            = (-(Complex.I ^ 2)) * (qubitSign (z i) : ℂ) ^ 2 *
                (((Real.cos α : ℝ) : ℂ) * ((Real.sin α / α : ℝ) : ℂ) * (u : ℂ)) := by ring
          _ = ((Real.sin (u * Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) : ℝ) : ℂ) := by
              rw [Complex.I_sq, hqs, hreal_c]; ring
    linear_combination (ω.m * pauliMat (P i)).trace * hcoeff
  have hsum_rem : ∑ z : QubitVec M, (qubitSign (z i) : ℂ) *
      (ω.m * ((branchH (0 : HermitianMat (QubitVec n) ℂ) R u (Function.update z i (1 - z i))).mat *
        (branchH 0 R u z).mat - (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ) • 1)).trace = 0 := by
    have hmat_z : ∀ z : QubitVec M,
        (branchH (0 : HermitianMat (QubitVec n) ℂ) R u (Function.update z i (1 - z i))).mat *
          (branchH 0 R u z).mat - (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ) • 1 =
        ((-(u ^ 2 / 2) : ℝ) : ℂ) • 1 +
        ∑ j ∈ Finset.univ.erase i,
          ((-(u ^ 2 / 2) * (qubitSign (z i) * qubitSign (z j)) : ℝ) : ℂ) •
            (pauliMat (P i) * pauliMat (P j)) := by
      intro z
      let z' := Function.update z i (1 - z i)
      have hHz' : (branchH (0 : HermitianMat (QubitVec n) ℂ) R u z').mat =
          (branchH 0 R u z).mat + ((-(u * qubitSign (z i)) : ℝ) : ℂ) • pauliMat (P i) := by
        ext x y
        simp only [branchH, zero_add, HermitianMat.mat_finset_sum, HermitianMat.mat_smul, R,
          pauliHerm_mat, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
          smul_eq_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have htail : ∑ j ∈ Finset.univ.erase i,
              ((u * qubitSign (z' j) : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * pauliMat (P j) x y) =
            ∑ j ∈ Finset.univ.erase i,
              ((u * qubitSign (z j) : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * pauliMat (P j) x y) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          dsimp only [z']
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [htail]
        simp only [z', Function.update_self, qubitSign_flip]; push_cast; ring
      rw [hHz', add_mul, hbranch_sq z, add_sub_cancel_left]
      have hHz_exp : (branchH (0 : HermitianMat (QubitVec n) ℂ) R u z).mat =
          ∑ j : Fin M, (((u * qubitSign (z j) / 2 : ℝ) : ℂ)) • pauliMat (P j) := by
        simp only [branchH, zero_add, HermitianMat.mat_finset_sum, HermitianMat.mat_smul, R, pauliHerm_mat]
        refine Finset.sum_congr rfl fun j _ => ?_
        ext x y; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast; ring
      rw [hHz_exp, Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum]
      simp_rw [Matrix.mul_smul, smul_smul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), pauliMat_sq_one]
      congr 1
      · congr 1
        have hr : -(u * qubitSign (z i)) * (u * qubitSign (z i) / 2) = -(u ^ 2 / 2) := by
          nlinarith [qubitSign_sq_one (z i)]
        exact_mod_cast hr
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; push_cast; ring
    have htrω : ω.m.trace = 1 := by simp
    simp_rw [hmat_z, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_one, htrω, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, mul_one, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ z : QubitVec M, (qubitSign (z i) : ℂ) * ((-(u ^ 2 / 2) : ℝ) : ℂ) = 0 := by
      rw [← Finset.sum_mul, sum_qubitSign_eq_zero i, zero_mul]
    have h2 : ∑ z : QubitVec M, (qubitSign (z i) : ℂ) *
        ∑ j ∈ Finset.univ.erase i, ((-(u ^ 2 / 2) * (qubitSign (z i) * qubitSign (z j)) : ℝ) : ℂ) *
          (ω.m * (pauliMat (P i) * pauliMat (P j))).trace = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hterm_j : ∀ z : QubitVec M,
          (qubitSign (z i) : ℂ) *
            (((-(u ^ 2 / 2) * (qubitSign (z i) * qubitSign (z j)) : ℝ) : ℂ) *
              (ω.m * (pauliMat (P i) * pauliMat (P j))).trace) =
          (qubitSign (z j) : ℂ) *
            (((-(u ^ 2 / 2) : ℝ) : ℂ) * (ω.m * (pauliMat (P i) * pauliMat (P j))).trace) := by
        intro z
        have hqs : (qubitSign (z i) : ℂ) ^ 2 = 1 := by exact_mod_cast qubitSign_sq_one (z i)
        push_cast
        calc (qubitSign (z i) : ℂ) * (-((u : ℂ) ^ 2 / 2) * ((qubitSign (z i) : ℂ) * (qubitSign (z j) : ℂ)) *
              (ω.m * (pauliMat (P i) * pauliMat (P j))).trace)
            = (qubitSign (z i) : ℂ) ^ 2 * (qubitSign (z j) : ℂ) *
                (-((u : ℂ) ^ 2 / 2) * (ω.m * (pauliMat (P i) * pauliMat (P j))).trace) := by ring
          _ = _ := by rw [hqs, one_mul]
      simp_rw [hterm_j, ← Finset.sum_mul, sum_qubitSign_eq_zero j, zero_mul]
    rw [h1, h2, add_zero]
  have htr_rew : ∀ z : QubitVec M,
      (((2 : ℝ) ^ M)⁻¹ : ℂ) * pauli1Mat Pauli1.Y (Function.update z i (1 - z i) i) (z i) *
        (unitaryEvol (branchH 0 R u z) 1 * ω.m *
          (unitaryEvol (branchH 0 R u (Function.update z i (1 - z i))) 1)ᴴ).trace =
      (((2 : ℝ) ^ M)⁻¹ : ℂ) *
        (((Real.sin (u * Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) : ℝ) : ℂ) * (ω.m * pauliMat (P i)).trace) +
      (((2 : ℝ) ^ M)⁻¹ : ℂ) *
        (Complex.I * (qubitSign (z i) : ℂ) * (((Real.cos α : ℝ) : ℂ) ^ 2 +
          ((Real.sin α / α : ℝ) : ℂ) ^ 2 * (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ))) +
      (((2 : ℝ) ^ M)⁻¹ : ℂ) *
        (((Real.sin α / α : ℝ) : ℂ) ^ 2 * Complex.I * (qubitSign (z i) : ℂ) *
          (ω.m * ((branchH 0 R u (Function.update z i (1 - z i))).mat * (branchH 0 R u z).mat -
            (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ) • 1)).trace) := fun z => by
    rw [mul_assoc, hterm z]; ring
  simp_rw [htr_rew, Finset.sum_add_distrib]
  have hcardM : (Fintype.card (QubitVec M) : ℂ) = (((2 : ℝ) ^ M : ℝ) : ℂ) := by
    simp [QubitVec]
  have hpart1 : ∑ _z : QubitVec M, (((2 : ℝ) ^ M)⁻¹ : ℂ) *
      (((Real.sin (u * Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
        (ω.m * pauliMat (P i)).trace) =
      ((Real.sin (u * Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
        (ω.m * pauliMat (P i)).trace := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardM, ← mul_assoc]
    have hcancel : (((2 : ℝ) ^ M : ℝ) : ℂ) * (((2 : ℝ) ^ M)⁻¹ : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ M) ≠ 0)
    rw [hcancel, one_mul]
  have hpart2 : ∑ z : QubitVec M, (((2 : ℝ) ^ M)⁻¹ : ℂ) *
      (Complex.I * (qubitSign (z i) : ℂ) * (((Real.cos α : ℝ) : ℂ) ^ 2 +
        ((Real.sin α / α : ℝ) : ℂ) ^ 2 * (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ))) = 0 := by
    have hre : ∀ z : QubitVec M,
        (((2 : ℝ) ^ M)⁻¹ : ℂ) * (Complex.I * (qubitSign (z i) : ℂ) *
          (((Real.cos α : ℝ) : ℂ) ^ 2 + ((Real.sin α / α : ℝ) : ℂ) ^ 2 * (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ))) =
        (qubitSign (z i) : ℂ) * ((((2 : ℝ) ^ M)⁻¹ : ℂ) * Complex.I *
          (((Real.cos α : ℝ) : ℂ) ^ 2 + ((Real.sin α / α : ℝ) : ℂ) ^ 2 * (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ))) :=
      fun _ => by ring
    simp_rw [hre, ← Finset.sum_mul, sum_qubitSign_eq_zero i, zero_mul]
  have hpart3 : ∑ z : QubitVec M, (((2 : ℝ) ^ M)⁻¹ : ℂ) *
      (((Real.sin α / α : ℝ) : ℂ) ^ 2 * Complex.I * (qubitSign (z i) : ℂ) *
        (ω.m * ((branchH 0 R u (Function.update z i (1 - z i))).mat * (branchH 0 R u z).mat -
          (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ) • 1)).trace) = 0 := by
    have hre : ∀ z : QubitVec M,
        (((2 : ℝ) ^ M)⁻¹ : ℂ) * (((Real.sin α / α : ℝ) : ℂ) ^ 2 * Complex.I * (qubitSign (z i) : ℂ) *
          (ω.m * ((branchH 0 R u (Function.update z i (1 - z i))).mat * (branchH 0 R u z).mat -
            (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ) • 1)).trace) =
        ((((2 : ℝ) ^ M)⁻¹ : ℂ) * ((Real.sin α / α : ℝ) : ℂ) ^ 2 * Complex.I) *
          ((qubitSign (z i) : ℂ) *
            (ω.m * ((branchH 0 R u (Function.update z i (1 - z i))).mat * (branchH 0 R u z).mat -
              (((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ) • 1)).trace) := fun _ => by ring
    simp_rw [hre, ← Finset.mul_sum, hsum_rem, mul_zero]
  rw [hpart1, hpart2, hpart3, add_zero, add_zero, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hexpP : (ω.m * pauliMat (P i)).trace.re = ω.exp_val (pauliHerm (P i)) := by
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M, pauliHerm_mat]
  rw [hexpP]; ring

/-- **Unmodified-Pulse Signal Formula (`sec_overview.tex:70–76`):**
    For pairwise anticommuting Pauli strings `P_1, …, P_M` on `n` qubits, `R_i = (1/2) P_i`,
    `F = 0`, and any coupling strength `u ∈ ℝ`:
    1. `(weakMeasH 0 R u)² = (M u² / 4) · I`.
    2. For every state `ω : MState (QubitVec n)` and `i : Fin M` (`M ≥ 1`):
       `probeYMean 0 R u ω i = (ω.exp_val (pauliHerm (P i))) * Real.sin (u * √M) / √M`.
    3. Hence `|probeYMean 0 R u ω i| ≤ 1 / √M` at EVERY strength `u ∈ ℝ` (even when `⟨P_i⟩ = 1`). -/
theorem overview_unmodified_pulse_signal {n M : ℕ} (hM : 1 ≤ M)
    (P : Fin M → PauliString n)
    (hanti : ∀ i j : Fin M, i ≠ j → pauliMat (P i) * pauliMat (P j) = -(pauliMat (P j) * pauliMat (P i)))
    (u : ℝ) :
    let R : Fin M → HermitianMat (QubitVec n) ℂ := fun i => (1 / 2 : ℝ) • pauliHerm (P i)
    let H := weakMeasH (0 : HermitianMat (QubitVec n) ℂ) R u
    (H.mat * H.mat = ((((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ)) • 1) ∧
    (∀ (ω : MState (QubitVec n)) (i : Fin M),
      probeYMean 0 R u ω i = ω.exp_val (pauliHerm (P i)) * Real.sin (u * Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ) ∧
      |probeYMean 0 R u ω i| ≤ 1 / Real.sqrt (M : ℝ)) := by
  intro R H
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hH_sq : H.mat * H.mat = ((((M : ℝ) * u ^ 2 / 4 : ℝ) : ℂ)) • 1 := by
    have hmul : H.mat * H.mat = WeakMeasurement.blockDiag (fun z =>
        (branchH (0 : HermitianMat (QubitVec n) ℂ) R u z).mat *
        (branchH (0 : HermitianMat (QubitVec n) ℂ) R u z).mat) := by
      ext ⟨z₁, x⟩ ⟨z₂, y⟩
      change (WeakMeasurement.blockDiag (fun z => (branchH 0 R u z).mat) *
          WeakMeasurement.blockDiag (fun z => (branchH 0 R u z).mat)) (z₁, x) (z₂, y) = _
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z₁]
      · simp only [WeakMeasurement.blockDiag, Matrix.of_apply, ↓reduceIte]
        by_cases hz : z₁ = z₂
        · subst hz; simp [Matrix.mul_apply]
        · simp [hz]
      · intro z _ hzz; refine Finset.sum_eq_zero fun w _ => by
          simp [WeakMeasurement.blockDiag, Ne.symm hzz]
      · intro h; exact (h (Finset.mem_univ z₁)).elim
    rw [hmul]
    dsimp only [R]
    simp_rw [overview_branchH_sq P hanti u]
    ext ⟨z₁, x⟩ ⟨z₂, y⟩
    simp only [WeakMeasurement.blockDiag, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul]
    by_cases hz : z₁ = z₂
    · subst hz; simp
    · simp [hz]
  refine ⟨hH_sq, fun ω i => ?_⟩
  have hmean := overview_probeYMean_exact hM P hanti u ω i
  refine ⟨hmean, ?_⟩
  rw [hmean, abs_div, abs_mul, abs_of_pos hsMpos]
  have hP_le : |ω.exp_val (pauliHerm (P i))| ≤ 1 := by
    have hnorm : ‖(pauliHerm (P i)).mat‖ ≤ 1 := by
      rw [pauliHerm_mat]
      exact l2_opNorm_unitary_le_one (pauliMat_unitary (P i))
    exact (exp_val_abs_le_opNorm ω (pauliHerm (P i))).trans hnorm
  have hsin_le : |Real.sin (u * Real.sqrt (M : ℝ))| ≤ 1 := Real.abs_sin_le_one _
  have hprod_le : |ω.exp_val (pauliHerm (P i))| * |Real.sin (u * Real.sqrt (M : ℝ))| ≤ 1 := by
    nlinarith [abs_nonneg (ω.exp_val (pauliHerm (P i))), abs_nonneg (Real.sin (u * Real.sqrt (M : ℝ)))]
  exact div_le_div_of_nonneg_right hprod_le hsMpos.le

private lemma exp_val_unitaryConj_eq_heis {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (H' R : HermitianMat d ℂ) (t : ℝ) :
    (unitaryConjState (unitaryEvol H' t) (unitaryEvol_unitary H' t) ρ).exp_val R =
      (ρ.m * heis H' t R.mat).trace.re := by
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]
  change ((unitaryEvol H' t * ρ.m * (unitaryEvol H' t)ᴴ) * R.mat).trace.re =
    (ρ.m * ((unitaryEvol H' t)ᴴ * R.mat * unitaryEvol H' t)).trace.re
  congr 1
  rw [Matrix.mul_assoc (unitaryEvol H' t * ρ.m) (unitaryEvol H' t)ᴴ R.mat,
    Matrix.trace_mul_cycle, Matrix.trace_mul_comm]

/-- **Isolated-Sign Correlation Bound (`sec_overview.tex:239–247`):**
    For `B ≥ 1`, `u > 0`, uniform signs `χ : Fin B → Bool` (`s(χ_a) ∈ {±1}`),
    `x(χ) = (∑_{a : Fin B} s(χ_a)) / (u B)`, fixed input `ρ`, fixed Hermitian `H₀`, and
    Hermitian `R` with `‖R‖ ≤ 1`, define the time-averaged replay mean
    `m(χ) = ∫_0^1 Tr(ρ · heis (H₀ + (2u)² x(χ) R) t R) dt`. Then:
    1. `E[x²] = 1 / (B u²)`.
    2. Single-sign sensitivity: `|m(χ) - m(flip a χ)| ≤ 8 u / B`.
    3. Sign-replay correlation: `|E[s(χ_a) · m(χ)]| ≤ 4 u / B` for every `a : Fin B`.
    4. Scaled correlation: `|E[x(χ) · m(χ)]| ≤ 4 / B`, uniformly for ALL `u > 0`! -/
theorem overview_isolated_sign_correlation {d : Type} [Fintype d] [DecidableEq d]
    {B : ℕ} (hB : 1 ≤ B) {u : ℝ} (hu : 0 < u)
    (ρ : MState d) (H₀ R : HermitianMat d ℂ) (hR : ‖R.mat‖ ≤ 1) :
    let sgn : Bool → ℝ := fun b => if b then 1 else -1
    let xOf : (Fin B → Bool) → ℝ := fun χ => (∑ a : Fin B, sgn (χ a)) / (u * (B : ℝ))
    let mOf : (Fin B → Bool) → ℝ := fun χ =>
      ∫ t in (0 : ℝ)..1,
        (unitaryConjState (unitaryEvol (H₀ + ((2 * u) ^ 2 * xOf χ) • R) t)
          (unitaryEvol_unitary _ t) ρ).exp_val R
    let unifAvg : ((Fin B → Bool) → ℝ) → ℝ :=
      fun f => ((2 : ℝ) ^ B)⁻¹ * ∑ χ : Fin B → Bool, f χ
    (unifAvg (fun χ => xOf χ ^ 2) = 1 / ((B : ℝ) * u ^ 2)) ∧
    (∀ (a : Fin B) (χ : Fin B → Bool),
      |mOf χ - mOf (Function.update χ a (!χ a))| ≤ 8 * u / (B : ℝ)) ∧
    (∀ a : Fin B, |unifAvg (fun χ => sgn (χ a) * mOf χ)| ≤ 4 * u / (B : ℝ)) ∧
    (|unifAvg (fun χ => xOf χ * mOf χ)| ≤ 4 / (B : ℝ)) := by
  intro sgn xOf mOf unifAvg
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have h2Bpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hcard : (Fintype.card (Fin B → Bool) : ℝ) = (2 : ℝ) ^ B := by simp
  have hflip_bij : ∀ a : Fin B,
      Function.Bijective (fun χ : Fin B → Bool => Function.update χ a (!χ a)) := by
    intro a
    refine ⟨fun χ₁ χ₂ h => ?_, fun χ => ⟨Function.update χ a (!χ a), ?_⟩⟩
    · ext k
      by_cases hk : k = a
      · subst hk; have h1 := congrFun h k; simp only [Function.update_self] at h1
        cases hχ1 : χ₁ k <;> cases hχ2 : χ₂ k <;> simp_all
      · have h1 := congrFun h k; simpa [Function.update_of_ne hk] using h1
    · ext k
      by_cases hk : k = a
      · subst hk; simp
      · simp [Function.update_of_ne hk]
  have hvar : unifAvg (fun χ => xOf χ ^ 2) = 1 / ((B : ℝ) * u ^ 2) := by
    have hsum_sq : ∑ χ : Fin B → Bool, (∑ a : Fin B, sgn (χ a)) ^ 2 = (B : ℝ) * (2 : ℝ) ^ B := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ a : Fin B, ∑ χ : Fin B → Bool, ∑ b : Fin B, sgn (χ a) * sgn (χ b) = (2 : ℝ) ^ B := by
        intro a
        rw [Finset.sum_comm, Finset.sum_eq_single a]
        · have h1 : ∀ χ : Fin B → Bool, sgn (χ a) * sgn (χ a) = 1 := fun χ => by
            cases χ a <;> simp [sgn]
          simp [h1]
        · intro b _ hba
          have hneg : ∑ χ : Fin B → Bool, sgn (χ a) * sgn (χ b) =
              -(∑ χ : Fin B → Bool, sgn (χ a) * sgn (χ b)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun χ _ => Function.update χ b (!χ b))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => (hflip_bij b).1 h)
              (fun χ _ => let ⟨χ', hχ'⟩ := (hflip_bij b).2 χ; ⟨χ', Finset.mem_univ _, hχ'⟩) ?_
            intro χ _
            rw [Function.update_of_ne (Ne.symm hba), Function.update_self]
            cases χ b <;> simp [sgn]
          linarith
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [unifAvg, xOf, div_pow, ← Finset.sum_div, hsum_sq]
    field_simp [h2Bpos.ne', hu.ne', hBpos.ne']
  have hsens : ∀ (a : Fin B) (χ : Fin B → Bool),
      |mOf χ - mOf (Function.update χ a (!χ a))| ≤ 8 * u / (B : ℝ) := by
    intro a χ
    let χ' := Function.update χ a (!χ a)
    let H₁ := H₀ + ((2 * u) ^ 2 * xOf χ) • R
    let H₂ := H₀ + ((2 * u) ^ 2 * xOf χ') • R
    have hHdiff : ‖H₁.mat - H₂.mat‖ ≤ 8 * u / (B : ℝ) := by
      have hxdiff : |xOf χ - xOf χ'| = 2 / (u * (B : ℝ)) := by
        have hsum_d : (∑ k : Fin B, sgn (χ k)) - (∑ k : Fin B, sgn (χ' k)) = 2 * sgn (χ a) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
          · simp only [χ', Function.update_self]; cases χ a <;> simp [sgn] <;> norm_num
          · intro k _ hka; simp [χ', Function.update_of_ne hka]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        have hdiff : xOf χ - xOf χ' = (2 * sgn (χ a)) / (u * (B : ℝ)) := by
          simp only [xOf, ← sub_div, hsum_d]
        rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (mul_pos hu hBpos)]
        have hs1 : |sgn (χ a)| = 1 := by cases χ a <;> simp [sgn]
        rw [hs1, mul_one]
      have hmat : H₁.mat - H₂.mat = (((2 * u) ^ 2 * (xOf χ - xOf χ') : ℝ) : ℂ) • R.mat := by
        ext x y
        simp only [H₁, H₂, HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.sub_apply,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring
      rw [hmat, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg _), hxdiff]
      have hval : (2 * u) ^ 2 * (2 / (u * (B : ℝ))) = 8 * u / (B : ℝ) := by
        field_simp [hu.ne', hBpos.ne']; ring
      rw [hval]
      calc (8 * u / (B : ℝ)) * ‖R.mat‖ ≤ (8 * u / (B : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hR (by positivity)
        _ = 8 * u / (B : ℝ) := mul_one _
    have hcont : ∀ (H' : HermitianMat d ℂ),
        Continuous (fun t : ℝ => (unitaryConjState (unitaryEvol H' t) (unitaryEvol_unitary _ t) ρ).exp_val R) := by
      intro H'
      have heq : (fun t : ℝ => (unitaryConjState (unitaryEvol H' t) (unitaryEvol_unitary _ t) ρ).exp_val R) =
          (fun t : ℝ => (ρ.m * heis H' t R.mat).trace.re) :=
        funext fun t => exp_val_unitaryConj_eq_heis ρ H' R t
      rw [heq]
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
      let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      let lin : Matrix d d ℂ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A => (ρ.m * A).trace.re
            map_add' := fun A B => by simp [Matrix.mul_add, Matrix.trace_add]
            map_smul' := fun r A => by simp [Matrix.trace_smul, Complex.real_smul] }
      exact lin.continuous.comp (continuous_heis H' R.mat)
    have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        |(unitaryConjState (unitaryEvol H₁ t) (unitaryEvol_unitary _ t) ρ).exp_val R -
         (unitaryConjState (unitaryEvol H₂ t) (unitaryEvol_unitary _ t) ρ).exp_val R| ≤
        (16 * u / (B : ℝ)) * t := by
      intro t ht
      have ht0 : 0 ≤ t := by rw [Set.uIcc_of_le zero_le_one] at ht; exact ht.1
      have hheis : (unitaryConjState (unitaryEvol H₁ t) (unitaryEvol_unitary _ t) ρ).exp_val R -
          (unitaryConjState (unitaryEvol H₂ t) (unitaryEvol_unitary _ t) ρ).exp_val R =
          (ρ.m * (heis H₁ t R.mat - heis H₂ t R.mat)).trace.re := by
        rw [exp_val_unitaryConj_eq_heis ρ H₁ R t, exp_val_unitaryConj_eq_heis ρ H₂ R t,
          Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      rw [hheis]
      have hdiffH : (heis H₁ t R.mat - heis H₂ t R.mat).IsHermitian := by
        have h1 : (heis H₁ t R.mat).IsHermitian := by
          unfold heis
          change ((unitaryEvol H₁ t)ᴴ * R.mat * unitaryEvol H₁ t)ᴴ = _
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            R.H.eq, Matrix.mul_assoc]
        have h2 : (heis H₂ t R.mat).IsHermitian := by
          unfold heis
          change ((unitaryEvol H₂ t)ᴴ * R.mat * unitaryEvol H₂ t)ᴴ = _
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            R.H.eq, Matrix.mul_assoc]
        exact h1.sub h2
      let Dmat : HermitianMat d ℂ := ⟨heis H₁ t R.mat - heis H₂ t R.mat, hdiffH⟩
      have hbound : |(ρ.m * Dmat.mat).trace.re| ≤ ‖Dmat.mat‖ := by
        have h := exp_val_abs_le_opNorm ρ Dmat
        rwa [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M] at h
      calc |(ρ.m * (heis H₁ t R.mat - heis H₂ t R.mat)).trace.re|
          ≤ ‖heis H₁ t R.mat - heis H₂ t R.mat‖ := hbound
        _ ≤ 2 * |t| * ‖H₁.mat - H₂.mat‖ * ‖R.mat‖ := duhamel_heis_bound H₁ H₂ t R.mat
        _ ≤ 2 * t * (8 * u / (B : ℝ)) * 1 := by
            rw [abs_of_nonneg ht0]
            have h1 := mul_le_mul_of_nonneg_left hHdiff (by positivity : 0 ≤ 2 * t)
            calc 2 * t * ‖H₁.mat - H₂.mat‖ * ‖R.mat‖
                ≤ 2 * t * (8 * u / (B : ℝ)) * ‖R.mat‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              _ ≤ 2 * t * (8 * u / (B : ℝ)) * 1 := mul_le_mul_of_nonneg_left hR (by positivity)
        _ = (16 * u / (B : ℝ)) * t := by ring
    dsimp only [mOf]
    rw [← intervalIntegral.integral_sub ((hcont H₁).intervalIntegrable 0 1) ((hcont H₂).intervalIntegrable 0 1)]
    calc |∫ t in (0 : ℝ)..1, _|
        ≤ ∫ t in (0 : ℝ)..1, |(unitaryConjState (unitaryEvol H₁ t) (unitaryEvol_unitary _ t) ρ).exp_val R -
            (unitaryConjState (unitaryEvol H₂ t) (unitaryEvol_unitary _ t) ρ).exp_val R| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, (16 * u / (B : ℝ)) * t := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (((hcont H₁).sub (hcont H₂)).abs.intervalIntegrable 0 1)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
            fun t ht => hpt t (by rwa [Set.uIcc_of_le zero_le_one])
      _ = 8 * u / (B : ℝ) := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hcorr_a : ∀ a : Fin B, |unifAvg (fun χ => sgn (χ a) * mOf χ)| ≤ 4 * u / (B : ℝ) := by
    intro a
    have hpair : ∑ χ : Fin B → Bool, sgn (χ a) * mOf χ =
        (1 / 2 : ℝ) * ∑ χ : Fin B → Bool, sgn (χ a) * (mOf χ - mOf (Function.update χ a (!χ a))) := by
      have hrew : ∑ χ : Fin B → Bool, sgn (χ a) * mOf χ =
          ∑ χ : Fin B → Bool, (-sgn (χ a)) * mOf (Function.update χ a (!χ a)) := by
        refine Finset.sum_bij (fun χ _ => Function.update χ a (!χ a))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => (hflip_bij a).1 h)
          (fun χ _ => let ⟨χ', hχ'⟩ := (hflip_bij a).2 χ; ⟨χ', Finset.mem_univ _, hχ'⟩) ?_
        intro χ _
        have hupd : Function.update (Function.update χ a (!χ a)) a (!(!χ a)) = χ := by
          ext k; by_cases hk : k = a
          · subst hk; simp
          · simp [Function.update_of_ne hk]
        rw [Function.update_self, hupd]
        cases χ a <;> simp [sgn]
      have h2 : 2 * ∑ χ : Fin B → Bool, sgn (χ a) * mOf χ =
          ∑ χ : Fin B → Bool, sgn (χ a) * (mOf χ - mOf (Function.update χ a (!χ a))) := by
        calc 2 * ∑ χ : Fin B → Bool, sgn (χ a) * mOf χ
            = ∑ χ : Fin B → Bool, sgn (χ a) * mOf χ +
                ∑ χ : Fin B → Bool, (-sgn (χ a)) * mOf (Function.update χ a (!χ a)) := by
              rw [← hrew]; ring
          _ = ∑ χ : Fin B → Bool, sgn (χ a) * (mOf χ - mOf (Function.update χ a (!χ a))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun χ _ => by ring
      linarith
    simp only [unifAvg, hpair]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr h2Bpos), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum_le : |∑ χ : Fin B → Bool, sgn (χ a) * (mOf χ - mOf (Function.update χ a (!χ a)))| ≤
        (2 : ℝ) ^ B * (8 * u / (B : ℝ)) := by
      calc |∑ χ : Fin B → Bool, sgn (χ a) * (mOf χ - mOf (Function.update χ a (!χ a)))|
          ≤ ∑ χ : Fin B → Bool, |sgn (χ a) * (mOf χ - mOf (Function.update χ a (!χ a)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _χ : Fin B → Bool, (8 * u / (B : ℝ)) := by
            refine Finset.sum_le_sum fun χ _ => ?_
            rw [abs_mul]
            have hs1 : |sgn (χ a)| = 1 := by cases χ a <;> simp [sgn]
            rw [hs1, one_mul]
            exact hsens a χ
        _ = (2 : ℝ) ^ B * (8 * u / (B : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    calc ((2 : ℝ) ^ B)⁻¹ * ((1 / 2 : ℝ) * |∑ χ, sgn (χ a) * (mOf χ - mOf (Function.update χ a (!χ a)))|)
        ≤ ((2 : ℝ) ^ B)⁻¹ * ((1 / 2 : ℝ) * ((2 : ℝ) ^ B * (8 * u / (B : ℝ)))) := by gcongr
      _ = 4 * u / (B : ℝ) := by field_simp [h2Bpos.ne', hBpos.ne']; ring
  have hcorr_x : |unifAvg (fun χ => xOf χ * mOf χ)| ≤ 4 / (B : ℝ) := by
    have hsplit : unifAvg (fun χ => xOf χ * mOf χ) =
        (u * (B : ℝ))⁻¹ * ∑ a : Fin B, unifAvg (fun χ => sgn (χ a) * mOf χ) := by
      simp only [unifAvg, xOf, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul,
        ← Finset.mul_sum]
      rw [Finset.sum_comm]
      field_simp [hu.ne', hBpos.ne', h2Bpos.ne']
    rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hu hBpos))]
    calc (u * (B : ℝ))⁻¹ * |∑ a : Fin B, unifAvg (fun χ => sgn (χ a) * mOf χ)|
        ≤ (u * (B : ℝ))⁻¹ * ∑ a : Fin B, |unifAvg (fun χ => sgn (χ a) * mOf χ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (u * (B : ℝ))⁻¹ * ∑ _a : Fin B, (4 * u / (B : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hcorr_a a) (by positivity)
      _ = 4 / (B : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hu.ne', hBpos.ne']
  exact ⟨hvar, hsens, hcorr_a, hcorr_x⟩

end OverviewDerivations

/-! ## Section 3: Paper-Derived Comparison-Table Deductions & Cited Baseline Separation
    (`app_extensions.tex:334–398, 466–495`) -/

section ComparisonTableDeductions

/-! ### 3.1 Sign-Flag Conditioning & Anticommutation Preservation (`app_extensions.tex:354–356`) -/

/-- Prepending the common `-Y` flag qubit preserves pairwise commutation/anticommutation
    and leaves the entire `pauliCommMatrix` (and hence its binary rank `2 d₀`) IDENTICAL. -/
theorem flag_negY_commMatrix_eq {n M : ℕ} (P : Fin M → PauliString n) :
    pauliCommMatrix (fun i => Fin.cons Pauli1.Y (P i)) = pauliCommMatrix P ∧
    (∀ i j : Fin M,
      pauliMat (Fin.cons Pauli1.Y (P i)) * pauliMat (Fin.cons Pauli1.Y (P j)) =
        ((-1 : ℂ) ^ (pauliSymplectic (P i) (P j)).val) •
          (pauliMat (Fin.cons Pauli1.Y (P j)) * pauliMat (Fin.cons Pauli1.Y (P i)))) := by
  have hmat : pauliCommMatrix (fun i => Fin.cons Pauli1.Y (P i)) = pauliCommMatrix P := by
    ext i j
    simp only [pauliCommMatrix, Matrix.of_apply, pauliSymplectic, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    have hYY : pauli1Symplectic Pauli1.Y Pauli1.Y = 0 := by decide
    rw [hYY, zero_add]
  refine ⟨hmat, fun i j => ?_⟩
  have h := pauliMat_comm_or_anticomm (Fin.cons Pauli1.Y (P i)) (Fin.cons Pauli1.Y (P j))
  have hs : pauliSymplectic (Fin.cons Pauli1.Y (P i)) (Fin.cons Pauli1.Y (P j)) =
      pauliSymplectic (P i) (P j) := by
    simpa [pauliCommMatrix] using congrFun₂ hmat i j
  rwa [hs] at h

/-- **Sign-Flag Conditioning Preserves Second-Moment Bounds (`app_extensions.tex:354–355`):**
    On any flagged mixture `Σ = (1/2) |-y⟩⟨-y| ⊗ ρ_+ + (1/2) |+y⟩⟨+y| ⊗ ρ_-`, conditioning on the
    flag outcome `b ∈ {+1, -1}` (measuring `-Y` on the flag qubit) yields:
    1. Exact unbiased expectation `E[b · X_b] = (1/2) (E_{ρ_+}[X_+] - E_{ρ_-}[X_-])`;
    2. Exact preservation of any second-moment bound `E_{ρ_±}[X_±²] ≤ B₂`:
       `E[(b · X_b)²] = (1/2) E_{ρ_+}[X_+²] + (1/2) E_{ρ_-}[X_-²] ≤ B₂`
       (justifying transferring the `[WHLB23]` matchgate shadow second-moment bound onto `Σ`). -/
theorem flag_negY_conditioning_second_moment {α : Type} [Fintype α]
    (p_plus p_minus : ProbDistribution α) (X : α → ℝ) {B₂ : ℝ}
    (hB_plus : probExpect p_plus (fun a => X a ^ 2) ≤ B₂)
    (hB_minus : probExpect p_minus (fun a => X a ^ 2) ≤ B₂) :
    let joint : ProbDistribution (Bool × α) :=
      ProbDistribution.mk'
        (fun ba => (1 / 2 : ℝ) * (if ba.1 then (p_plus ba.2 : ℝ) else (p_minus ba.2 : ℝ)))
        (fun ba => mul_nonneg (by norm_num) (by split_ifs <;> exact prob_nonneg _ _))
        (by
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum,
            p_plus.normalized, p_minus.normalized]
          norm_num)
    let signedEst : Bool × α → ℝ := fun ba => (if ba.1 then 1 else -1) * X ba.2
    (probExpect joint signedEst = (1 / 2 : ℝ) * (probExpect p_plus X - probExpect p_minus X)) ∧
    (probExpect joint (fun ba => signedEst ba ^ 2) =
      (1 / 2 : ℝ) * (probExpect p_plus (fun a => X a ^ 2) + probExpect p_minus (fun a => X a ^ 2))) ∧
    (probExpect joint (fun ba => signedEst ba ^ 2) ≤ B₂) := by
  intro joint signedEst
  have hj : ∀ (b : Bool) (a : α),
      (joint (b, a) : ℝ) = (1 / 2 : ℝ) * (if b then (p_plus a : ℝ) else (p_minus a : ℝ)) :=
    fun _ _ => rfl
  have h1 : probExpect joint signedEst = (1 / 2 : ℝ) * (probExpect p_plus X - probExpect p_minus X) := by
    unfold probExpect
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [hj, signedEst]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, mul_neg, Finset.sum_neg_distrib,
      mul_assoc, ← Finset.mul_sum]
    ring
  have h2 : probExpect joint (fun ba => signedEst ba ^ 2) =
      (1 / 2 : ℝ) * (probExpect p_plus (fun a => X a ^ 2) + probExpect p_minus (fun a => X a ^ 2)) := by
    unfold probExpect
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [hj, signedEst]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, neg_sq, mul_assoc, ← Finset.mul_sum]
    ring
  exact ⟨h1, h2, by rw [h2]; linarith⟩

/-! ### 3.2 Majorana Support Overlap Commutation-Degree Bound (`app_extensions.tex:345–346`) -/

/-- **Majorana Support Overlap Commutation-Degree Bound (`app_extensions.tex:286, 345–346`):**
    If each single/double excitation Majorana term `ℓ` has support `S_ℓ` of size at most `4`,
    two terms anticommute only when `|S_ℓ ∩ S_k|` is odd (in particular `S_ℓ ∩ S_k ≠ ∅`), and
    `h = T / R ≥ 0` is the Trotter step size with `s_ℓ = sin(h θ_ℓ)`, then for every term `k`:
    1. `∑_{ℓ : Odd |S_ℓ ∩ S_k|} |θ_ℓ| ≤ 4 · max_q ∑_{ℓ : q ∈ S_ℓ} |θ_ℓ|`,
    2. `d_R(k) = ∑_{ℓ : Odd |S_ℓ ∩ S_k|} |sin(h θ_ℓ)| ≤ 4 h · max_q ∑_{ℓ : q ∈ S_ℓ} |θ_ℓ|`. -/
theorem majorana_odd_overlap_comm_deg_bound {ι Q : Type} [Fintype ι] [Fintype Q] [DecidableEq Q]
    [Nonempty Q]
    (S : ι → Finset Q) (hcard : ∀ ℓ, (S ℓ).card ≤ 4) (θ : ι → ℝ)
    {h : ℝ} (hh : 0 ≤ h) (k : ι) :
    let maxDeg : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun q : Q =>
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => q ∈ S ℓ), |θ ℓ|)
    (∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => Odd (S ℓ ∩ S k).card), |θ ℓ| ≤ 4 * maxDeg) ∧
    (∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => Odd (S ℓ ∩ S k).card), |Real.sin (h * θ ℓ)| ≤
      4 * h * maxDeg) := by
  intro maxDeg
  have h1 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => Odd (S ℓ ∩ S k).card), |θ ℓ| ≤ 4 * maxDeg := by
    calc ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => Odd (S ℓ ∩ S k).card), |θ ℓ|
        ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => (S ℓ ∩ S k).Nonempty), |θ ℓ| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
          intro ℓ hℓ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
          rcases hℓ with ⟨r, hr⟩
          exact Finset.card_pos.mp (by omega)
      _ ≤ ∑ q ∈ S k, ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => q ∈ S ℓ), |θ ℓ| := by
          have hrew : ∑ ℓ : ι, ∑ q ∈ (S k).filter (fun q => q ∈ S ℓ), |θ ℓ| =
              ∑ q ∈ S k, ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => q ∈ S ℓ), |θ ℓ| := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
          rw [← hrew]
          refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun ℓ : ι => (S ℓ ∩ S k).Nonempty) Finset.univ)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
          rcases hℓ with ⟨q₀, hq₀⟩
          rw [Finset.mem_inter] at hq₀
          have hmem : q₀ ∈ (S k).filter (fun q => q ∈ S ℓ) := Finset.mem_filter.mpr ⟨hq₀.2, hq₀.1⟩
          exact Finset.single_le_sum (f := fun _ => |θ ℓ|) (fun _ _ => abs_nonneg (θ ℓ)) hmem
      _ ≤ ∑ _q ∈ S k, maxDeg := by
          refine Finset.sum_le_sum fun q _ =>
            Finset.le_sup' (f := fun q : Q => ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => q ∈ S ℓ), |θ ℓ|)
              (Finset.mem_univ q)
      _ = ((S k).card : ℝ) * maxDeg := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * maxDeg := by
          have hmax_nn : 0 ≤ maxDeg := by
            obtain ⟨q₀⟩ := ‹Nonempty Q›
            exact le_trans (Finset.sum_nonneg fun ℓ _ => abs_nonneg (θ ℓ))
              (Finset.le_sup' (f := fun q : Q => ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => q ∈ S ℓ), |θ ℓ|)
                (Finset.mem_univ q₀))
          have h4 : ((S k).card : ℝ) ≤ 4 := by exact_mod_cast hcard k
          exact mul_le_mul_of_nonneg_right h4 hmax_nn
  have h2 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => Odd (S ℓ ∩ S k).card), |Real.sin (h * θ ℓ)| ≤
      4 * h * maxDeg := by
    calc ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => Odd (S ℓ ∩ S k).card), |Real.sin (h * θ ℓ)|
        ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => Odd (S ℓ ∩ S k).card), (h * |θ ℓ|) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          calc |Real.sin (h * θ ℓ)| ≤ |h * θ ℓ| := Real.abs_sin_le_abs
            _ = h * |θ ℓ| := by rw [abs_mul, abs_of_nonneg hh]
      _ = h * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ι => Odd (S ℓ ∩ S k).card), |θ ℓ| := by
          rw [← Finset.mul_sum]
      _ ≤ h * (4 * maxDeg) := mul_le_mul_of_nonneg_left h1 hh
      _ = 4 * h * maxDeg := by ring
  exact ⟨h1, h2⟩

/-! ### 3.3 Restricted Shifts, Threshold Skipping & Hoeffding Shot Reduction (`app_extensions.tex:383–395`) -/

/-- **Restricted Parameter-Shift Identity (`app_extensions.tex:383–387`):**
    For `H = ∑_{a : Fin A} c_a P_a`, Pauli generator `Q`, and the exact `±π/2` shift unitaries
    `U_± = (1 ∓ i Q) / √2` (`ρ_± = U_± ρ U_±†`):
    1. Both `U_+` and `U_-` are unitary;
    2. Commuting terms (`pauliSymplectic Q (P a) = 0`) cancel identically (`Tr(ρ_+ P_a) = Tr(ρ_- P_a)`);
    3. `gradDir H ρ (pauliHerm Q) = ∑_{a : pauliSymplectic Q (P a) = 1} c_a · (1/2) (Tr(ρ_+ P_a) - Tr(ρ_- P_a))`;
    4. Hence sampling ONLY from the anticommuting terms `A_Q = {a | pauliSymplectic Q (P a) = 1}`
       with weight `μ_Q = ∑_{a ∈ A_Q} |c_a|` gives an unbiased estimator bounded in `[-μ_Q, μ_Q]`
       and `|gradDir H ρ (pauliHerm Q)| ≤ μ_Q`. -/
theorem restricted_shift_unbiased {n A : ℕ}
    (c : Fin A → ℝ) (P : Fin A → PauliString n) (Q : PauliString n) (ρ : MState (QubitVec n)) :
    let H : HermitianMat (QubitVec n) ℂ := ∑ a : Fin A, c a • pauliHerm (P a)
    let Up : Matrix (QubitVec n) (QubitVec n) ℂ :=
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 - Complex.I • pauliMat Q)
    let Um : Matrix (QubitVec n) (QubitVec n) ℂ :=
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 + Complex.I • pauliMat Q)
    let A_Q : Finset (Fin A) := Finset.univ.filter (fun a => pauliSymplectic Q (P a) = 1)
    ∃ (hUp : Up ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
      (hUm : Um ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
      let ρp := unitaryConjState Up hUp ρ
      let ρm := unitaryConjState Um hUm ρ
      (gradDir H ρ (pauliHerm Q) =
        ∑ a ∈ A_Q, c a * ((1 / 2 : ℝ) * (ρp.exp_val (pauliHerm (P a)) - ρm.exp_val (pauliHerm (P a))))) ∧
      (|gradDir H ρ (pauliHerm Q)| ≤ ∑ a ∈ A_Q, |c a|) := by
  intro H Up Um A_Q
  have hQ_H : (pauliMat Q)ᴴ = pauliMat Q := (pauliMat_hermitian Q).eq
  have hQ_sq : pauliMat Q * pauliMat Q = 1 := pauliMat_sq_one Q
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    exact_mod_cast hr
  have hUp_adj : Upᴴ = Um := by
    simp only [Up, Um, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hQ_H, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, sub_neg_eq_add]
  have hUm_adj : Umᴴ = Up := by
    rw [← hUp_adj, Matrix.conjTranspose_conjTranspose]
  have hUpUm : Up * Um = 1 := by
    dsimp only [Up, Um]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2]
    simp only [sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hQ_sq]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    linear_combination -((1 / 2 : ℂ) * (1 : Matrix (QubitVec n) (QubitVec n) ℂ) x y) * Complex.I_sq
  have hUmUp : Um * Up = 1 := by
    dsimp only [Up, Um]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2]
    simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hQ_sq]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    linear_combination -((1 / 2 : ℂ) * (1 : Matrix (QubitVec n) (QubitVec n) ℂ) x y) * Complex.I_sq
  have hUp : Up ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hUp_adj]; exact hUpUm
  have hUm : Um ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hUm_adj]; exact hUmUp
  refine ⟨hUp, hUm, ?_⟩
  intro ρp ρm
  have hconj_diff : ∀ a : Fin A,
      ((1 / 2 : ℂ) • (Upᴴ * pauliMat (P a) * Up - Umᴴ * pauliMat (P a) * Um)) =
        (hermCommutator (pauliHerm Q) (pauliHerm (P a))).mat := by
    intro a
    rw [hUp_adj, hUm_adj, hermCommutator_mat, pauliHerm_mat, pauliHerm_mat]
    dsimp only [Up, Um]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2]
    simp only [add_mul, sub_mul, mul_add, mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    push_cast; ring
  have hterm_eq : ∀ a : Fin A,
      (1 / 2 : ℝ) * (ρp.exp_val (pauliHerm (P a)) - ρm.exp_val (pauliHerm (P a))) =
        gradDir (pauliHerm (P a)) ρ (pauliHerm Q) := by
    intro a
    have hexp_pm : ∀ (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        (unitaryConjState U hU ρ).exp_val (pauliHerm (P a)) =
          (ρ.m * (Uᴴ * pauliMat (P a) * U)).trace.re := by
      intro U hU
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M, pauliHerm_mat]
      change ((U * ρ.m * Uᴴ) * pauliMat (P a)).trace.re = _
      congr 1
      rw [Matrix.mul_assoc (U * ρ.m) Uᴴ (pauliMat (P a)), Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    rw [hexp_pm Up hUp, hexp_pm Um hUm, gradDir, MState.exp_val, HermitianMat.inner_eq_re_trace,
      RCLike.re_to_complex, MState.mat_M, ← hconj_diff a]
    rw [Matrix.mul_smul ρ.m (1 / 2 : ℂ), Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub]
    simp only [smul_eq_mul, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero, Complex.sub_re]
  have hcomm_zero : ∀ a : Fin A, a ∉ A_Q →
      gradDir (pauliHerm (P a)) ρ (pauliHerm Q) = 0 := by
    intro a ha
    have hneq : pauliSymplectic Q (P a) ≠ 1 := by simpa [A_Q] using ha
    have h0 : pauliSymplectic Q (P a) = 0 := by
      have hv := (pauliSymplectic Q (P a)).val_lt
      have h01 : (pauliSymplectic Q (P a)).val = 0 ∨ (pauliSymplectic Q (P a)).val = 1 := by omega
      rcases h01 with hval | hval
      · exact (ZMod.val_eq_zero _).mp hval
      · exfalso; apply hneq
        have h1 : (pauliSymplectic Q (P a)).val = (1 : ZMod 2).val := by rw [hval]; decide
        exact ZMod.val_injective 2 h1
    have hcomm := pauliMat_comm_or_anticomm Q (P a)
    rw [h0, ZMod.val_zero, pow_zero, one_smul] at hcomm
    rw [gradDir, MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
      hermCommutator_mat, pauliHerm_mat, pauliHerm_mat, hcomm, sub_self, smul_zero, Matrix.mul_zero,
      Matrix.trace_zero, Complex.zero_re]
  have hgrad_sum : gradDir H ρ (pauliHerm Q) =
      ∑ a ∈ A_Q, c a * gradDir (pauliHerm (P a)) ρ (pauliHerm Q) := by
    have hcommH : hermCommutator (pauliHerm Q) H =
        ∑ a : Fin A, c a • hermCommutator (pauliHerm Q) (pauliHerm (P a)) := by
      apply Subtype.ext
      change (hermCommutator (pauliHerm Q) H).mat =
        (∑ a : Fin A, c a • hermCommutator (pauliHerm Q) (pauliHerm (P a))).mat
      rw [hermCommutator_mat, HermitianMat.mat_finset_sum]
      rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [HermitianMat.mat_smul, HermitianMat.mat_smul, hermCommutator_mat]
      ext x y
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul,
        Complex.real_smul, smul_eq_mul]
      ring
    have hexp_sum : ρ.exp_val (∑ a : Fin A, c a • hermCommutator (pauliHerm Q) (pauliHerm (P a))) =
        ∑ a : Fin A, ρ.exp_val (c a • hermCommutator (pauliHerm Q) (pauliHerm (P a))) := by
      simp only [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
        HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [gradDir, hcommH, hexp_sum]
    simp_rw [MState.exp_val_smul]
    exact (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun a _ ha => by
      change c a * gradDir (pauliHerm (P a)) ρ (pauliHerm Q) = 0
      rw [hcomm_zero a ha, mul_zero]).symm
  refine ⟨?_, ?_⟩
  · rw [hgrad_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [hterm_eq a]
  · rw [hgrad_sum]
    calc |∑ a ∈ A_Q, c a * gradDir (pauliHerm (P a)) ρ (pauliHerm Q)|
        ≤ ∑ a ∈ A_Q, |c a * gradDir (pauliHerm (P a)) ρ (pauliHerm Q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ A_Q, |c a| := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, ← hterm_eq a]
          have hP1 : |ρp.exp_val (pauliHerm (P a))| ≤ 1 :=
            (exp_val_abs_le_opNorm ρp (pauliHerm (P a))).trans
              (by rw [pauliHerm_mat]; exact l2_opNorm_unitary_le_one (pauliMat_unitary (P a)))
          have hP2 : |ρm.exp_val (pauliHerm (P a))| ≤ 1 :=
            (exp_val_abs_le_opNorm ρm (pauliHerm (P a))).trans
              (by rw [pauliHerm_mat]; exact l2_opNorm_unitary_le_one (pauliMat_unitary (P a)))
          have hhalf : |(1 / 2 : ℝ) * (ρp.exp_val (pauliHerm (P a)) - ρm.exp_val (pauliHerm (P a)))| ≤ 1 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith [abs_sub (ρp.exp_val (pauliHerm (P a))) (ρm.exp_val (pauliHerm (P a)))]
          calc |c a| * |(1 / 2 : ℝ) * (ρp.exp_val (pauliHerm (P a)) - ρm.exp_val (pauliHerm (P a)))|
              ≤ |c a| * 1 := mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)
            _ = |c a| := mul_one _

/-- **Threshold-Skipping Lemma (`app_extensions.tex:393–394`):**
    Given exact commutator bound `μ_j ≥ |g_j|` (`μ_j ≥ 0`) and approximate weight
    `μ_hat_j ∈ [μ_j, μ_j + ε / (2 β)]` (`ε > 0, β > 0`):
    1. If `μ_hat_j ≤ ε / β`, then skipping `j` (outputting `0`) has error `|0 - g_j| ≤ ε / β`.
    2. If `ε / β < μ_hat_j`, then `μ_hat_j ≤ 2 * μ_j` (and `0 < μ_j`). -/
theorem threshold_skip_mu_estimation {μ g μ_hat ε β : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hg : |g| ≤ μ)
    (hlo : μ ≤ μ_hat) (hhi : μ_hat ≤ μ + ε / (2 * β)) :
    (μ_hat ≤ ε / β → |0 - g| ≤ ε / β) ∧
    (ε / β < μ_hat → μ_hat ≤ 2 * μ ∧ 0 < μ) := by
  refine ⟨fun hskip => ?_, fun hact => ?_⟩
  · rw [zero_sub, abs_neg]; linarith
  · have hhalf : ε / (2 * β) < μ := by
      have h1 : ε / β = 2 * (ε / (2 * β)) := by ring
      linarith
    have hpos : 0 < ε / (2 * β) := div_pos hε (by positivity)
    exact ⟨by linarith, lt_trans hpos hhalf⟩

/-- **Restricted-Shifts Hoeffding Shot Reduction with Threshold Skipping (`app_extensions.tex:383–395`,
    Table 4 Row 1 deduction):**
    Given `M ≥ 1` coordinates with bounded unbiased single-shot estimators in `[-μ_j, μ_j]`
    (such as restricted parameter-shifts sampling only anticommuting terms `P_a`), approximate
    weights `μ_hat_j ∈ [μ_j, μ_j + ε / (2 β)]`, and total `ℓ₂` norm `∑ μ_j² ≤ S₂`:
    skipping coordinates with `μ_hat_j ≤ ε / β` (`N_j = 0`, NO `+ 1` charge on skipped terms!)
    and allocating `N_j = ⌈2 β² μ_hat_j² ln(2 M / δ) / ε²⌉` independent shots to each active
    coordinate (`ε / β < μ_hat_j ≤ 2 μ_j`, whence `1 ≤ 4 β² μ_j² / ε²`) achieves:
    1. Every skipped coordinate has error `|0 - g_j| ≤ ε / β`;
    2. Every active coordinate satisfies `μ_hat_j ≤ 2 μ_j` and Hoeffding tail `≤ δ / M`;
    3. Total shots `∑_j N_j ≤ (8 ln(2 M / δ) + 4) · β² S₂ / ε²` (ZERO `+ M` term!). -/
theorem hoeffding_threshold_skipped_shots {M : ℕ} (hM : 1 ≤ M)
    (μ g μ_hat : Fin M → ℝ) {ε β δ S₂ : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hg : ∀ j, |g j| ≤ μ j)
    (hlo : ∀ j, μ j ≤ μ_hat j) (hhi : ∀ j, μ_hat j ≤ μ j + ε / (2 * β))
    (hS₂ : ∑ j : Fin M, (μ j) ^ 2 ≤ S₂) :
    let active : Finset (Fin M) := Finset.univ.filter (fun j => ε / β < μ_hat j)
    let N_j : Fin M → ℕ := fun j =>
      if ε / β < μ_hat j then Nat.ceil (2 * β ^ 2 * (μ_hat j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2) else 0
    (∀ j : Fin M, j ∉ active → |0 - g j| ≤ ε / β) ∧
    (∀ j ∈ active, μ_hat j ≤ 2 * μ j ∧
      2 * Real.exp (-2 * (N_j j : ℝ) * (ε / β) ^ 2 / (2 * μ j) ^ 2) ≤ δ / (M : ℝ)) ∧
    ((∑ j : Fin M, (N_j j : ℝ)) ≤
      (8 * Real.log (2 * (M : ℝ) / δ) + 4) * β ^ 2 * S₂ / ε ^ 2) := by
  intro active N_j
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h2Md : 1 < 2 * (M : ℝ) / δ := by
    rw [one_lt_div hδ0]; have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hlog_pos : 0 < Real.log (2 * (M : ℝ) / δ) := Real.log_pos h2Md
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have hnot : ¬ (ε / β < μ_hat j) := by simpa [active] using hj
    exact (threshold_skip_mu_estimation hε hβ (hg j) (hlo j) (hhi j)).1 (not_lt.mp hnot)
  · intro j hj
    have hact : ε / β < μ_hat j := (Finset.mem_filter.mp hj).2
    have ⟨h2μ, hμpos⟩ := (threshold_skip_mu_estimation hε hβ (hg j) (hlo j) (hhi j)).2 hact
    refine ⟨h2μ, ?_⟩
    have hNj_ge : 2 * β ^ 2 * (μ_hat j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 ≤ (N_j j : ℝ) := by
      simp only [N_j, hact, ↓reduceIte]
      exact Nat.le_ceil _
    have hμ_le_hat : (μ j) ^ 2 ≤ (μ_hat j) ^ 2 :=
      pow_le_pow_left₀ hμpos.le (hlo j) 2
    have hexp_arg : Real.log (2 * (M : ℝ) / δ) ≤
        2 * (N_j j : ℝ) * (ε / β) ^ 2 / (2 * μ j) ^ 2 := by
      have hden_pos : 0 < (2 * μ j) ^ 2 := by positivity
      rw [le_div_iff₀ hden_pos]
      have h1 : 2 * (2 * β ^ 2 * (μ_hat j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2) * (ε / β) ^ 2 =
          4 * (μ_hat j) ^ 2 * Real.log (2 * (M : ℝ) / δ) := by
        field_simp [hε.ne', hβ.ne']; ring
      have h2 : 4 * (μ j) ^ 2 * Real.log (2 * (M : ℝ) / δ) ≤
          4 * (μ_hat j) ^ 2 * Real.log (2 * (M : ℝ) / δ) := by
        nlinarith [hμ_le_hat, hlog_pos]
      have h3 : 2 * (2 * β ^ 2 * (μ_hat j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2) * (ε / β) ^ 2 ≤
          2 * (N_j j : ℝ) * (ε / β) ^ 2 := by
        have hsq : 0 ≤ (ε / β) ^ 2 := sq_nonneg _
        nlinarith [hNj_ge, hsq]
      nlinarith
    have hneg : -(2 * (N_j j : ℝ) * (ε / β) ^ 2 / (2 * μ j) ^ 2) ≤ -Real.log (2 * (M : ℝ) / δ) :=
      neg_le_neg hexp_arg
    calc 2 * Real.exp (-2 * (N_j j : ℝ) * (ε / β) ^ 2 / (2 * μ j) ^ 2)
        = 2 * Real.exp (-(2 * (N_j j : ℝ) * (ε / β) ^ 2 / (2 * μ j) ^ 2)) := by
            congr 2; ring
      _ ≤ 2 * Real.exp (-Real.log (2 * (M : ℝ) / δ)) := by gcongr
      _ = 2 * (2 * (M : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / (M : ℝ) := by field_simp [hMpos.ne', hδ0.ne']
  · have hsum_le : (∑ j : Fin M, (N_j j : ℝ)) ≤
        ∑ j : Fin M, ((8 * Real.log (2 * (M : ℝ) / δ) + 4) * β ^ 2 * (μ j) ^ 2 / ε ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hact : ε / β < μ_hat j
      · simp only [N_j, hact, ↓reduceIte]
        have ⟨h2μ, hμpos⟩ := (threshold_skip_mu_estimation hε hβ (hg j) (hlo j) (hhi j)).2 hact
        have hceil : (Nat.ceil (2 * β ^ 2 * (μ_hat j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2) : ℝ) ≤
            2 * β ^ 2 * (μ_hat j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hsq : (μ_hat j) ^ 2 ≤ 4 * (μ j) ^ 2 := by nlinarith [h2μ, hμpos, hlo j]
        have hterm : 2 * β ^ 2 * (μ_hat j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 ≤
            8 * β ^ 2 * (μ j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 := by
          have hc : 0 ≤ β ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 := by positivity
          calc 2 * β ^ 2 * (μ_hat j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2
              = (2 * (μ_hat j) ^ 2) * (β ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2) := by ring
            _ ≤ (8 * (μ j) ^ 2) * (β ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith) hc
            _ = 8 * β ^ 2 * (μ j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 := by ring
        -- On active coordinates, `ε / β < μ_hat j ≤ 2 μ j` implies `1 ≤ 4 β² μ_j² / ε²`!
        have hone_le : 1 ≤ 4 * β ^ 2 * (μ j) ^ 2 / ε ^ 2 := by
          have hεβ : ε / β < 2 * μ j := lt_of_lt_of_le hact h2μ
          have hsq1 : (ε / β) ^ 2 ≤ (2 * μ j) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hεβ.le 2
          rw [one_le_div (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg β)
          have hlhs : (ε / β) ^ 2 * β ^ 2 = ε ^ 2 := by field_simp [hβ.ne']
          linarith [hlhs, hmul]
        have hcomb : 8 * β ^ 2 * (μ j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2 +
            4 * β ^ 2 * (μ j) ^ 2 / ε ^ 2 =
            (8 * Real.log (2 * (M : ℝ) / δ) + 4) * β ^ 2 * (μ j) ^ 2 / ε ^ 2 := by ring
        linarith
      · simp only [N_j, hact, ↓reduceIte, Nat.cast_zero]
        positivity
    have hfac : ∑ j : Fin M, (8 * Real.log (2 * (M : ℝ) / δ) + 4) * β ^ 2 * (μ j) ^ 2 / ε ^ 2 =
        (∑ j : Fin M, (μ j) ^ 2) * ((8 * Real.log (2 * (M : ℝ) / δ) + 4) * β ^ 2 / ε ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac] at hsum_le
    have hc : 0 ≤ (8 * Real.log (2 * (M : ℝ) / δ) + 4) * β ^ 2 / ε ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hS₂ hc
    have hrhs : S₂ * ((8 * Real.log (2 * (M : ℝ) / δ) + 4) * β ^ 2 / ε ^ 2) =
        (8 * Real.log (2 * (M : ℝ) / δ) + 4) * β ^ 2 * S₂ / ε ^ 2 := by ring
    linarith

/-- **Table 4 Row 1 Fermionic Pool Specialization (`app_extensions.tex:383–395`, `tab:chemistry-adapt`):**
    Combining `hoeffding_threshold_skipped_shots` with the from-scratch Jordan–Wigner `ℓ₂` bound
    `fermionic_pool_mu_l2_bound` (`∑_e μ_e² ≤ 96 n³ λ_H²`) and `card_fullExcPool_le` (`M ≤ n⁴`)
    on `FullExcPool n` (`n ≥ 2`): threshold-skipped restricted shifts achieve error `≤ ε / β`
    across ALL `M = |FullExcPool n| = Θ(n⁴)` excitations with Hoeffding failure `≤ δ / M` per
    active excitation in total shots:
    `∑_e N_e ≤ (768 ln(2 n⁴ / δ) + 384) · β² · n³ · (λ_H / ε)² = O(n³ L² log(n / δ))`! -/
theorem table4_restricted_shifts_fermionic_shots {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (ρ : MState (QubitVec n))
    (μ_hat : FullExcPool n → ℝ) {ε β δ : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlo : ∀ e : FullExcPool n, poolAnticommWeight H e ≤ μ_hat e)
    (hhi : ∀ e : FullExcPool n, μ_hat e ≤ poolAnticommWeight H e + ε / (2 * β)) :
    let M : ℕ := Fintype.card (FullExcPool n)
    let active : Finset (FullExcPool n) := Finset.univ.filter (fun e => ε / β < μ_hat e)
    let N_e : FullExcPool n → ℕ := fun e =>
      if ε / β < μ_hat e then
        Nat.ceil (2 * β ^ 2 * (μ_hat e) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2)
      else 0
    (∀ e : FullExcPool n, e ∉ active → |0 - ρ.exp_val (poolCommOp H.mat e)| ≤ ε / β) ∧
    (∀ e ∈ active, μ_hat e ≤ 2 * poolAnticommWeight H e ∧
      2 * Real.exp (-2 * (N_e e : ℝ) * (ε / β) ^ 2 / (2 * poolAnticommWeight H e) ^ 2) ≤
        δ / (M : ℝ)) ∧
    ((∑ e : FullExcPool n, (N_e e : ℝ)) ≤
      (768 * Real.log (2 * (n : ℝ) ^ 4 / δ) + 384) * β ^ 2 * (n : ℝ) ^ 3 * (H.lambdaH / ε) ^ 2) := by
  intro M active N_e
  have hn1 : 1 ≤ n := by omega
  have hnonempty : Nonempty (FullExcPool n) :=
    ⟨Sum.inl ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩
  have hM1 : 1 ≤ M := Fintype.card_pos
  have hM_le : M ≤ n ^ 4 := card_fullExcPool_le n hn1
  have hbound := fermionic_pool_mu_l2_bound hn1 H
  let eqv : FullExcPool n ≃ Fin M := Fintype.equivFin (FullExcPool n)
  let μ' : Fin M → ℝ := fun j => poolAnticommWeight H (eqv.symm j)
  let g' : Fin M → ℝ := fun j => ρ.exp_val (poolCommOp H.mat (eqv.symm j))
  let μh' : Fin M → ℝ := fun j => μ_hat (eqv.symm j)
  have hg' : ∀ j : Fin M, |g' j| ≤ μ' j := fun j =>
    (exp_val_abs_le_opNorm ρ (poolCommOp H.mat (eqv.symm j))).trans (hbound.2.1 (eqv.symm j))
  have hS2' : ∑ j : Fin M, (μ' j) ^ 2 ≤ 96 * (n : ℝ) ^ 3 * H.lambdaH ^ 2 := by
    have hsum_eq : ∑ j : Fin M, (μ' j) ^ 2 = ∑ e : FullExcPool n, (poolAnticommWeight H e) ^ 2 :=
      Equiv.sum_comp eqv.symm (fun e => (poolAnticommWeight H e) ^ 2)
    rw [hsum_eq]; exact hbound.2.2.2.1
  have hmain := hoeffding_threshold_skipped_shots hM1 μ' g' μh' hε hβ hδ0 hδ1 hg'
    (fun j => hlo (eqv.symm j)) (fun j => hhi (eqv.symm j)) hS2'
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have hj : eqv e ∉ Finset.univ.filter (fun j : Fin M => ε / β < μh' j) := by
      simpa [active, μh'] using he
    simpa [g'] using hmain.1 (eqv e) hj
  · intro e he
    have hj : eqv e ∈ Finset.univ.filter (fun j : Fin M => ε / β < μh' j) := by
      simpa [active, μh'] using he
    simpa [N_e, μ', μh'] using hmain.2.1 (eqv e) hj
  · have hsum_N : (∑ e : FullExcPool n, (N_e e : ℝ)) =
        ∑ j : Fin M, ((if ε / β < μh' j then
          Nat.ceil (2 * β ^ 2 * (μh' j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2) else 0 : ℕ) : ℝ) :=
      (Equiv.sum_comp eqv.symm (fun e => (N_e e : ℝ))).symm
    rw [hsum_N]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hlog_mono : Real.log (2 * (M : ℝ) / δ) ≤ Real.log (2 * (n : ℝ) ^ 4 / δ) := by
      refine Real.log_le_log (by positivity) ?_
      have hMR : (M : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast hM_le
      gcongr
    have hfac_nn : 0 ≤ β ^ 2 * (96 * (n : ℝ) ^ 3 * H.lambdaH ^ 2) / ε ^ 2 := by positivity
    calc ∑ j : Fin M, ((if ε / β < μh' j then
            Nat.ceil (2 * β ^ 2 * (μh' j) ^ 2 * Real.log (2 * (M : ℝ) / δ) / ε ^ 2) else 0 : ℕ) : ℝ)
        ≤ (8 * Real.log (2 * (M : ℝ) / δ) + 4) * β ^ 2 * (96 * (n : ℝ) ^ 3 * H.lambdaH ^ 2) / ε ^ 2 :=
          hmain.2.2
      _ = (8 * Real.log (2 * (M : ℝ) / δ) + 4) * (β ^ 2 * (96 * (n : ℝ) ^ 3 * H.lambdaH ^ 2) / ε ^ 2) := by
          ring
      _ ≤ (8 * Real.log (2 * (n : ℝ) ^ 4 / δ) + 4) * (β ^ 2 * (96 * (n : ℝ) ^ 3 * H.lambdaH ^ 2) / ε ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hfac_nn
      _ = (768 * Real.log (2 * (n : ℝ) ^ 4 / δ) + 384) * β ^ 2 * (n : ℝ) ^ 3 * (H.lambdaH / ε) ^ 2 := by
          field_simp [hε.ne']; ring

/-! ### 3.4 Explicit Hermitian LCU Block Encoding of `H` & Coherent Indexed-Suffix Purification
    (`app_extensions.tex:466–474`) -/

/-- **Explicit Hermitian LCU Block Encoding `U_H = PREP† · SELECT · PREP` (`app_extensions.tex:470–472`):**
    For any Pauli-sum Hamiltonian `H = ∑_{a : Fin A} c_a P_a` with `λ_H = ∑_a |c_a| > 0`,
    preparing amplitudes `√(|c_a| / λ_H)` on `a_H = Nat.clog 2 (max 1 A)` ancilla qubits,
    selecting `sgn(c_a) P_a`, and unpreparing gives an explicit unitary matrix `U_H` that is
    simultaneously:
    1. Unitary (`U_H ∈ unitaryGroup`),
    2. Hermitian (`U_H.IsHermitian`, i.e., `U_H† = U_H` and `U_H² = I`),
    3. Exact error-0 scale-1 block encoding of `λ_H⁻¹ H`: `IsBlockEncoding U_H ((λ_H⁻¹ : ℂ) • H) 1 0`. -/
theorem uccsd_hermitian_lcu_block_encoding {n A : ℕ}
    (c : Fin A → ℝ) (P : Fin A → PauliString n)
    (hlam : 0 < ∑ a : Fin A, |c a|) :
    let lamH : ℝ := ∑ a : Fin A, |c a|
    let H : HermitianMat (QubitVec n) ℂ := ∑ a : Fin A, c a • pauliHerm (P a)
    let a_H : ℕ := Nat.clog 2 (max 1 A)
    ∃ (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ),
      U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ ∧
      U_H.IsHermitian ∧
      IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0 := by
  intro lamH H a_H
  have hlam' : 0 < lamH := hlam
  have hle_pow : A ≤ Fintype.card (QubitVec a_H) := by
    have h1 : max 1 A ≤ 2 ^ a_H := Nat.le_pow_clog (by norm_num) _
    have h2 : A ≤ max 1 A := le_max_right _ _
    have hc : Fintype.card (QubitVec a_H) = 2 ^ a_H := by simp [QubitVec]
    omega
  let emb : Fin A ↪ QubitVec a_H :=
    (Fin.castLEOrderEmb hle_pow).toEmbedding.trans (Fintype.equivFin (QubitVec a_H)).symm.toEmbedding
  let α : Ket (QubitVec a_H) :=
    ⟨fun q => ∑ a : Fin A, if emb a = q then ((Real.sqrt (|c a| / lamH) : ℝ) : ℂ) else 0, by
      have hterm : ∀ q : QubitVec a_H,
          ‖∑ a : Fin A, if emb a = q then ((Real.sqrt (|c a| / lamH) : ℝ) : ℂ) else 0‖ ^ 2 =
          ∑ a : Fin A, if emb a = q then |c a| / lamH else 0 := by
        intro q
        by_cases hq : ∃ a : Fin A, emb a = q
        · rcases hq with ⟨a₀, ha₀⟩
          rw [Finset.sum_eq_single a₀, Finset.sum_eq_single a₀]
          · simp only [ha₀, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sq_sqrt (div_nonneg (abs_nonneg _) hlam'.le)
          · intro a _ ha
            have hne : emb a ≠ q := fun he => ha (emb.injective (he.trans ha₀.symm))
            simp [hne]
          · intro h; exact (h (Finset.mem_univ a₀)).elim
          · intro a _ ha
            have hne : emb a ≠ q := fun he => ha (emb.injective (he.trans ha₀.symm))
            simp [hne]
          · intro h; exact (h (Finset.mem_univ a₀)).elim
        · push Not at hq; simp [hq]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ a : Fin A, ∑ q : QubitVec a_H, (if emb a = q then |c a| / lamH else 0) =
          |c a| / lamH := by
        intro a; rw [Finset.sum_eq_single (emb a)]
        · simp
        · intro q _ hq; simp [Ne.symm hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner, ← Finset.sum_div]
      exact div_self hlam'.ne'⟩
  let PREP : Matrix (QubitVec a_H) (QubitVec a_H) ℂ := statePrepUnitaryOfKet α
  have hPREP_u : PREP ∈ Matrix.unitaryGroup (QubitVec a_H) ℂ := statePrepUnitaryOfKet_mem α
  have hPREP_0 : ∀ q : QubitVec a_H, PREP q 0 = α.vec q := by
    intro q
    have h := congrArg (fun k => k.vec q) (statePrepUnitaryOfKet_apply_zero α)
    change (PREP *ᵥ (stdBasisKet (QubitVec a_H) 0).vec) q = α.vec q at h
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : QubitVec a_H)] at h
    · simpa [stdBasisKet] using h
    · intro y _ hy; simp [stdBasisKet, hy]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  let blockMat : QubitVec a_H → Matrix (QubitVec n) (QubitVec n) ℂ := fun q =>
    if hq : ∃ a : Fin A, emb a = q then
      let a := Classical.choose hq
      ((if 0 ≤ c a then (1 : ℝ) else -1 : ℝ) : ℂ) • pauliMat (P a)
    else 1
  have hblock_u : ∀ q, blockMat q ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
    intro q
    dsimp only [blockMat]
    by_cases hq : ∃ a : Fin A, emb a = q
    · simp only [hq, ↓reduceDIte]
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, (pauliMat_hermitian _).eq, pauliMat_sq_one]
      have hs : (((if 0 ≤ c (Classical.choose hq) then (1 : ℝ) else -1 : ℝ) : ℂ)) *
          star (((if 0 ≤ c (Classical.choose hq) then (1 : ℝ) else -1 : ℝ) : ℂ)) = 1 := by
        split_ifs <;> simp
      rw [hs, one_smul]
    · simp only [hq, ↓reduceDIte]; exact Submonoid.one_mem _
  have hblock_H : ∀ q, (blockMat q).IsHermitian := by
    intro q
    dsimp only [blockMat]
    by_cases hq : ∃ a : Fin A, emb a = q
    · simp only [hq, ↓reduceDIte]
      change ((((if 0 ≤ c (Classical.choose hq) then (1 : ℝ) else -1 : ℝ) : ℂ)) •
        pauliMat (P (Classical.choose hq)))ᴴ = _
      rw [Matrix.conjTranspose_smul, (pauliMat_hermitian _).eq]
      congr 1; simp
    · simp only [hq, ↓reduceDIte]; exact Matrix.isHermitian_one
  let SELECT : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ :=
    WeakMeasurement.blockDiag blockMat
  have hSEL_H : SELECT.IsHermitian := by
    change (WeakMeasurement.blockDiag blockMat)ᴴ = WeakMeasurement.blockDiag blockMat
    rw [WeakMeasurement.blockDiag_conjTranspose]
    congr 1; funext q; exact (hblock_H q).eq
  have hSEL_u : SELECT ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨q₁, x⟩ ⟨q₂, y⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₁]
    · simp only [SELECT, WeakMeasurement.blockDiag, Matrix.of_apply, Matrix.conjTranspose_apply, ↓reduceIte]
      by_cases hq : q₁ = q₂
      · subst hq
        have hu := congrFun₂ ((Matrix.mem_unitaryGroup_iff).mp (hblock_u q₁)) x y
        rw [Matrix.star_eq_conjTranspose] at hu
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
      · simp [hq, Ne.symm hq]
    · intro q _ hqq; refine Finset.sum_eq_zero fun w _ => by
        simp [SELECT, WeakMeasurement.blockDiag, Ne.symm hqq]
    · intro h; exact (h (Finset.mem_univ q₁)).elim
  let P_ext : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ :=
    PREP ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)
  have hPext_u : P_ext ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hu := (Matrix.mem_unitaryGroup_iff).mp hPREP_u
    rw [Matrix.star_eq_conjTranspose] at hu
    dsimp only [P_ext]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hu, Matrix.one_mul, Matrix.one_kronecker_one]
  let U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ :=
    P_extᴴ * SELECT * P_ext
  have hUH_u : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ := by
    have hPext_adj : P_extᴴ ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      have hu := (Matrix.mem_unitaryGroup_iff').mp hPext_u
      rwa [Matrix.star_eq_conjTranspose] at hu
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hPext_adj hSEL_u) hPext_u
  have hUH_H : U_H.IsHermitian := by
    change (P_extᴴ * SELECT * P_ext)ᴴ = P_extᴴ * SELECT * P_ext
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hSEL_H.eq, Matrix.mul_assoc]
  have hzb : zeroBlock U_H = (((lamH⁻¹ : ℝ) : ℂ) • H.mat) := by
    ext x y
    change (P_extᴴ * SELECT * P_ext) (0, x) (0, y) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hstep1 : ∀ q : QubitVec a_H, ∀ z : QubitVec n,
        (P_extᴴ * SELECT) (0, x) (q, z) = star (α.vec q) * blockMat q x z := by
      intro q z
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single x]
        · simp only [P_ext, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            ↓reduceIte, mul_one, hPREP_0 q, SELECT, WeakMeasurement.blockDiag, Matrix.of_apply]
        · intro w _ hwx
          simp [P_ext, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hwx]
        · intro h; exact (h (Finset.mem_univ x)).elim
      · intro q' _ hqq'
        refine Finset.sum_eq_zero fun w _ => by simp [SELECT, WeakMeasurement.blockDiag, hqq']
      · intro h; exact (h (Finset.mem_univ q)).elim
    have hstep2 : ∀ q : QubitVec a_H, ∀ z : QubitVec n,
        P_ext (q, z) (0, y) = if z = y then α.vec q else 0 := by
      intro q z
      simp only [P_ext, Matrix.kroneckerMap_apply, hPREP_0 q, Matrix.one_apply]
      split_ifs <;> simp
    simp_rw [hstep1, hstep2]
    have hcollapse : ∀ q : QubitVec a_H,
        ∑ z : QubitVec n, star (α.vec q) * blockMat q x z * (if z = y then α.vec q else 0) =
        (star (α.vec q) * α.vec q) * blockMat q x y := by
      intro q
      rw [Finset.sum_eq_single y]
      · simp; ring
      · intro z _ hzy; simp [hzy]
      · intro h; exact (h (Finset.mem_univ y)).elim
    simp_rw [hcollapse]
    have hq_val : ∀ q : QubitVec a_H,
        (star (α.vec q) * α.vec q) * blockMat q x y =
        ∑ a : Fin A, if emb a = q then (((c a / lamH : ℝ) : ℂ)) * pauliMat (P a) x y else 0 := by
      intro q
      by_cases hq : ∃ a : Fin A, emb a = q
      · rcases hq with ⟨a₀, ha₀⟩
        have hch : Classical.choose (⟨a₀, ha₀⟩ : ∃ a : Fin A, emb a = q) = a₀ :=
          emb.injective ((Classical.choose_spec (⟨a₀, ha₀⟩ : ∃ a : Fin A, emb a = q)).trans ha₀.symm)
        have hαq : α.vec q = ((Real.sqrt (|c a₀| / lamH) : ℝ) : ℂ) := by
          change (∑ a : Fin A, if emb a = q then ((Real.sqrt (|c a| / lamH) : ℝ) : ℂ) else 0) = _
          rw [Finset.sum_eq_single a₀]
          · simp [ha₀]
          · intro a _ ha
            have hne : emb a ≠ q := fun he => ha (emb.injective (he.trans ha₀.symm))
            simp [hne]
          · intro h; exact (h (Finset.mem_univ a₀)).elim
        have hbm : blockMat q = ((if 0 ≤ c a₀ then (1 : ℝ) else -1 : ℝ) : ℂ) • pauliMat (P a₀) := by
          dsimp only [blockMat]
          have hex : ∃ a : Fin A, emb a = q := ⟨a₀, ha₀⟩
          simp only [hex, ↓reduceDIte, hch]
        rw [hαq, hbm, Finset.sum_eq_single a₀]
        · simp only [ha₀, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply,
            smul_eq_mul]
          have hreal : (Real.sqrt (|c a₀| / lamH) * Real.sqrt (|c a₀| / lamH)) *
              (if 0 ≤ c a₀ then (1 : ℝ) else -1) = c a₀ / lamH := by
            rw [Real.mul_self_sqrt (div_nonneg (abs_nonneg _) hlam'.le)]
            by_cases hc : 0 ≤ c a₀
            · simp only [hc, ↓reduceIte, abs_of_nonneg hc, mul_one]
            · simp only [hc, ↓reduceIte, abs_of_neg (not_le.mp hc)]; ring
          have hrc : (((Real.sqrt (|c a₀| / lamH) : ℝ) : ℂ) * ((Real.sqrt (|c a₀| / lamH) : ℝ) : ℂ)) *
              ((if 0 ≤ c a₀ then (1 : ℝ) else -1 : ℝ) : ℂ) = ((c a₀ / lamH : ℝ) : ℂ) := by
            exact_mod_cast hreal
          rw [← mul_assoc, hrc]
        · intro a _ ha
          have hne : emb a ≠ q := fun he => ha (emb.injective (he.trans ha₀.symm))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ a₀)).elim
      · push Not at hq
        have hαq : α.vec q = 0 := by
          change (∑ a : Fin A, if emb a = q then ((Real.sqrt (|c a| / lamH) : ℝ) : ℂ) else 0) = 0
          simp [hq]
        simp [hαq, hq]
    simp_rw [hq_val]
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin A,
        ∑ q : QubitVec a_H, (if emb a = q then ((c a / lamH : ℝ) : ℂ) * pauliMat (P a) x y else 0) =
        ((c a / lamH : ℝ) : ℂ) * pauliMat (P a) x y := by
      intro a
      rw [Finset.sum_eq_single (emb a)]
      · simp
      · intro q _ hq; simp [Ne.symm hq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]
    simp only [H, HermitianMat.mat_finset_sum, HermitianMat.mat_smul, pauliHerm_mat,
      Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast; ring
  exact ⟨U_H, hUH_u, hUH_H, ⟨hUH_u, by simp [hzb]⟩⟩

private lemma blockDiag_mul_blockDiag {k n : ℕ}
    (f g : QubitVec k → Matrix (QubitVec n) (QubitVec n) ℂ) :
    WeakMeasurement.blockDiag f * WeakMeasurement.blockDiag g =
      WeakMeasurement.blockDiag (fun q => f q * g q) := by
  ext ⟨q₁, a⟩ ⟨q₂, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₁]
  · simp only [WeakMeasurement.blockDiag, Matrix.of_apply, ↓reduceIte]
    by_cases hq : q₁ = q₂
    · subst hq; simp [Matrix.mul_apply]
    · simp [hq]
  · intro q _ hqq; refine Finset.sum_eq_zero fun w _ => by
      simp [WeakMeasurement.blockDiag, Ne.symm hqq]
  · intro h; exact (h (Finset.mem_univ q₁)).elim

private lemma one_kronecker_eq_blockDiag {k n : ℕ} (A : Matrix (QubitVec n) (QubitVec n) ℂ) :
    (1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ A = WeakMeasurement.blockDiag (fun _ => A) := by
  ext ⟨q₁, a⟩ ⟨q₂, b⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, WeakMeasurement.blockDiag, Matrix.of_apply]
  by_cases hq : q₁ = q₂ <;> simp [hq]

private lemma reindex_blockDiag_opNorm_le_one {k n : ℕ}
    (eqv : (QubitVec k × QubitVec n) ≃ QubitVec (k + n))
    (B : QubitVec k → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hB : ∀ q, ‖B q‖ ≤ 1) :
    ‖Matrix.reindex eqv eqv (WeakMeasurement.blockDiag B)‖ ≤ 1 := by
  refine l2_opNorm_le_of_sq _ zero_le_one fun v => ?_
  rw [one_pow, one_mul, ← Equiv.sum_comp eqv, ← Equiv.sum_comp eqv,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun q _ => ?_
  have hrow : ∀ a : QubitVec n,
      ((Matrix.reindex eqv eqv (WeakMeasurement.blockDiag B)) *ᵥ v.ofLp) (eqv (q, a)) =
        (B q *ᵥ (fun b => v.ofLp (eqv (q, b)))) a := by
    intro a
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eqv, Fintype.sum_prod_type,
      Finset.sum_eq_single q]
    · simp [Matrix.reindex_apply, WeakMeasurement.blockDiag, Matrix.mulVec, dotProduct]
    · intro r _ hr; refine Finset.sum_eq_zero fun b _ => by
        simp [Matrix.reindex_apply, WeakMeasurement.blockDiag, Ne.symm hr]
    · intro h; exact (h (Finset.mem_univ q)).elim
  simp_rw [hrow]
  calc ∑ a : QubitVec n, ‖(B q *ᵥ fun b => v.ofLp (eqv (q, b))) a‖ ^ 2
      ≤ ‖B q‖ ^ 2 * ∑ b : QubitVec n, ‖v.ofLp (eqv (q, b))‖ ^ 2 :=
        l2_opNorm_mulVec_sq_le _ _
    _ ≤ 1 ^ 2 * ∑ b : QubitVec n, ‖v.ofLp (eqv (q, b))‖ ^ 2 := by
        gcongr; exact hB q
    _ = ∑ b : QubitVec n, ‖v.ofLp (eqv (q, b))‖ ^ 2 := by ring

private lemma normalized_conj_comm_opNorm_le_one {n : ℕ}
    (H Qj : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (hH : ‖H.mat‖ ≤ lamH) (hQ : ‖Qj.mat‖ ≤ 1)
    {U : Matrix (QubitVec n) (QubitVec n) ℂ} (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    ‖(lamH⁻¹ • hermCommutator (unitaryConjHerm U Qj) H).mat‖ ≤ 1 := by
  rw [HermitianMat.mat_smul, hermCommutator_mat, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
  have hI2 : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hI2]
  have hUq : ‖U‖ ≤ 1 := l2_opNorm_unitary_le_one hU
  have hQj_conj : ‖(unitaryConjHerm U Qj).mat‖ ≤ 1 := by
    change ‖U * Qj.mat * Uᴴ‖ ≤ 1
    have h1 : ‖U * Qj.mat‖ ≤ 1 :=
      (Matrix.l2_opNorm_mul _ _).trans (by nlinarith [hUq, hQ, norm_nonneg Qj.mat])
    have h2 : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
    exact (Matrix.l2_opNorm_mul _ _).trans (by nlinarith [h1, h2, norm_nonneg (U * Qj.mat)])
  have hcomm_le : ‖(unitaryConjHerm U Qj).mat * H.mat - H.mat * (unitaryConjHerm U Qj).mat‖ ≤ 2 * lamH := by
    have ha : ‖(unitaryConjHerm U Qj).mat * H.mat‖ ≤ lamH :=
      (Matrix.l2_opNorm_mul _ _).trans (by nlinarith [hQj_conj, hH, norm_nonneg H.mat])
    have hb : ‖H.mat * (unitaryConjHerm U Qj).mat‖ ≤ lamH :=
      (Matrix.l2_opNorm_mul _ _).trans (by nlinarith [hQj_conj, hH, norm_nonneg H.mat])
    exact (norm_sub_le _ _).trans (by linarith)
  calc lamH⁻¹ * ((1 / 2 : ℝ) * ‖(unitaryConjHerm U Qj).mat * H.mat -
          H.mat * (unitaryConjHerm U Qj).mat‖)
      ≤ lamH⁻¹ * ((1 / 2 : ℝ) * (2 * lamH)) := by gcongr
    _ = 1 := by field_simp [hlam.ne']

/-- **Coherent Indexed-Suffix Purification at `r = 0` (`app_extensions.tex:466–474`, Table 5 Row 2):**
    For continuous UCCSD (`r = 0`, keeping the coherent time-grid register `|s⟩` and using both
    directions `W_idx`, `W_idx†` of the coherently indexed suffix), even when `Δ_H(ψ) = 0`:
    1. On the purified state `|Φ⟩ = (∑_s √(p_suf s) |emb s⟩) ⊗ |ψ⟩` on `(k_suf + n)` qubits,
       the normalized observable `G_j := λ_H⁻¹ • hermCommutator (W_idx · (I ⊗ Q_j) · W_idx†) (I ⊗ H)`
       has operator norm `‖G_j‖ ≤ 1` and exact expectation
       `(1 / λ_H) · ∑_s p_suf s · gradDir H |ψ⟩ (V_suf s · Q_j · V_suf s†)`!
    2. Applying our from-scratch `operationalCoherentGradInstance` (ZERO external spec!) at
       accuracy `ε / (β * λ_H * T) = 1 / (β L)` gives ONE state-independent `StatePrepQueryProgram`
       with **`Õ(√M · β · L)`** (`= Õ(n² L)` for `M = Θ(n⁴)`) queries achieving simultaneous error
       `≤ ε` across all `B_tied` continuous UCCSD derivatives with probability `≥ 2/3`! -/
theorem uccsd_indexed_suffix_coherent_purification
    {n M B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (hM : 1 ≤ M)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH) (hH : ‖H.mat‖ ≤ lamH)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ) (hQ : ∀ j, ‖(Q j).mat‖ ≤ 1)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε : ℝ} (hε : 0 < ε) :
    let k_suf : ℕ := Nat.clog 2 (max 1 (Fintype.card ι))
    let L : ℝ := lamH * T / ε
    let coh := operationalCoherentGradInstance
    ∃ (emb : ι ↪ QubitVec k_suf)
      (W_idx : Matrix (QubitVec (k_suf + n)) (QubitVec (k_suf + n)) ℂ)
      (G_norm : Fin M → HermitianMat (QubitVec (k_suf + n)) ℂ)
      (prog : StatePrepQueryProgram (k_suf + n) (Fin B_tied → ℝ)),
      (W_idx ∈ Matrix.unitaryGroup (QubitVec (k_suf + n)) ℂ) ∧
      (∀ j, ‖(G_norm j).mat‖ ≤ 1) ∧
      ((prog.queryCount : ℝ) ≤ coh.constC * (Real.sqrt (M : ℝ) * (β * L)) *
        (paperLog (max 2 ((M : ℝ) * (1 + Real.sqrt (M : ℝ) * (β * L))))) ^ coh.logExp) ∧
      ∀ (ψ : Ket (QubitVec n))
        (U_pur : Matrix (QubitVec (k_suf + n)) (QubitVec (k_suf + n)) ℂ)
        (hU_pur : U_pur ∈ Matrix.unitaryGroup (QubitVec (k_suf + n)) ℂ),
        (∀ x : QubitVec (k_suf + n),
          (unitaryMulKet U_pur hU_pur (stdBasisKet (QubitVec (k_suf + n)) 0)).vec x =
            (∑ s : ι, if emb s = (fun i : Fin k_suf => x (Fin.castAdd n i))
              then ((Real.sqrt (p_suf s : ℝ) : ℝ) : ℂ) else 0) *
            ψ.vec (fun i : Fin n => x (Fin.natAdd k_suf i))) →
        (∀ j : Fin M,
          (MState.pure (unitaryMulKet U_pur hU_pur (stdBasisKet (QubitVec (k_suf + n)) 0))).exp_val (G_norm j) =
            lamH⁻¹ * probExpect p_suf (fun s =>
              gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j)))) ∧
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_pur hU_pur) (fun z =>
          ∀ b : Fin B_tied,
            |prog.decode z b -
              ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
                gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))| ≤ ε) := by
  intro k_suf L coh
  have hle_pow : Fintype.card ι ≤ Fintype.card (QubitVec k_suf) := by
    have h1 : max 1 (Fintype.card ι) ≤ 2 ^ k_suf := Nat.le_pow_clog (by norm_num) _
    have h2 : Fintype.card ι ≤ max 1 (Fintype.card ι) := le_max_right _ _
    have hc : Fintype.card (QubitVec k_suf) = 2 ^ k_suf := by simp [QubitVec]
    omega
  let emb : ι ↪ QubitVec k_suf :=
    (Fintype.equivFin ι).toEmbedding.trans
      ((Fin.castLEOrderEmb hle_pow).toEmbedding.trans (Fintype.equivFin (QubitVec k_suf)).symm.toEmbedding)
  let eqv : (QubitVec k_suf × QubitVec n) ≃ QubitVec (k_suf + n) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun x => (fun i => x (Fin.castAdd n i), fun i => x (Fin.natAdd k_suf i))
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp [Fin.append_left])
        (funext fun _ => by simp [Fin.append_right])
      right_inv := fun x => funext fun i => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  let suffixAt : QubitVec k_suf → Matrix (QubitVec n) (QubitVec n) ℂ := fun q =>
    if hq : ∃ s : ι, emb s = q then V_suf (Classical.choose hq) else 1
  have hsuffix_u : ∀ q, suffixAt q ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
    intro q; dsimp only [suffixAt]
    by_cases hq : ∃ s : ι, emb s = q
    · simp only [hq, ↓reduceDIte]; exact hV_suf _
    · simp only [hq, ↓reduceDIte]; exact Submonoid.one_mem _
  let W_idx : Matrix (QubitVec (k_suf + n)) (QubitVec (k_suf + n)) ℂ :=
    Matrix.reindex eqv eqv (WeakMeasurement.blockDiag suffixAt)
  have hW_u : W_idx ∈ Matrix.unitaryGroup (QubitVec (k_suf + n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext x y
    change ((Matrix.reindex eqv eqv (WeakMeasurement.blockDiag suffixAt)) *
      (Matrix.reindex eqv eqv (WeakMeasurement.blockDiag suffixAt))ᴴ) x y = _
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_apply]
    have hbd : WeakMeasurement.blockDiag suffixAt * (WeakMeasurement.blockDiag suffixAt)ᴴ = 1 := by
      ext ⟨q₁, a⟩ ⟨q₂, b⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₁]
      · simp only [WeakMeasurement.blockDiag, Matrix.of_apply, Matrix.conjTranspose_apply, ↓reduceIte]
        by_cases hq : q₁ = q₂
        · subst hq
          have hu := congrFun₂ ((Matrix.mem_unitaryGroup_iff).mp (hsuffix_u q₁)) a b
          rw [Matrix.star_eq_conjTranspose] at hu
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu
        · simp [hq, Ne.symm hq]
      · intro q _ hqq; refine Finset.sum_eq_zero fun w _ => by
          simp [WeakMeasurement.blockDiag, Ne.symm hqq]
      · intro h; exact (h (Finset.mem_univ q₁)).elim
    rw [hbd, Matrix.one_apply, Matrix.one_apply]
    simp [eqv.symm.injective.eq_iff]
  let H_ext : HermitianMat (QubitVec (k_suf + n)) ℂ :=
    ⟨Matrix.reindex eqv eqv ((1 : Matrix (QubitVec k_suf) (QubitVec k_suf) ℂ) ⊗ₖ H.mat), by
      change (Matrix.reindex eqv eqv _ )ᴴ = _
      rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, H.H]⟩
  let Q_ext : Fin M → HermitianMat (QubitVec (k_suf + n)) ℂ := fun j =>
    ⟨Matrix.reindex eqv eqv ((1 : Matrix (QubitVec k_suf) (QubitVec k_suf) ℂ) ⊗ₖ (Q j).mat), by
      change (Matrix.reindex eqv eqv _)ᴴ = _
      rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, (Q j).H]⟩
  let G_norm : Fin M → HermitianMat (QubitVec (k_suf + n)) ℂ := fun j =>
    lamH⁻¹ • hermCommutator (unitaryConjHerm W_idx (Q_ext j)) H_ext
  have hG_block : ∀ j : Fin M,
      (G_norm j).mat = Matrix.reindex eqv eqv (WeakMeasurement.blockDiag (fun q : QubitVec k_suf =>
        (lamH⁻¹ • hermCommutator (unitaryConjHerm (suffixAt q) (Q j)) H).mat)) := by
    intro j
    have hQext_mat : (Q_ext j).mat =
        Matrix.reindex eqv eqv (WeakMeasurement.blockDiag fun _ => (Q j).mat) := by
      change Matrix.reindex eqv eqv _ = _
      rw [one_kronecker_eq_blockDiag]
    have hHext_mat : H_ext.mat = Matrix.reindex eqv eqv (WeakMeasurement.blockDiag fun _ => H.mat) := by
      change Matrix.reindex eqv eqv _ = _
      rw [one_kronecker_eq_blockDiag]
    have hQmat : (unitaryConjHerm W_idx (Q_ext j)).mat =
        Matrix.reindex eqv eqv (WeakMeasurement.blockDiag fun q =>
          (unitaryConjHerm (suffixAt q) (Q j)).mat) := by
      change W_idx * (Q_ext j).mat * W_idxᴴ = _
      rw [hQext_mat]
      dsimp only [W_idx]
      rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        WeakMeasurement.blockDiag_conjTranspose, blockDiag_mul_blockDiag, blockDiag_mul_blockDiag]
      rfl
    change (lamH⁻¹ • hermCommutator (unitaryConjHerm W_idx (Q_ext j)) H_ext).mat = _
    rw [HermitianMat.mat_smul, hermCommutator_mat, hQmat, hHext_mat,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      blockDiag_mul_blockDiag, blockDiag_mul_blockDiag]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.submatrix_apply,
      WeakMeasurement.blockDiag, Matrix.of_apply, Complex.real_smul, smul_eq_mul]
    by_cases hq : (eqv.symm x).1 = (eqv.symm y).1
    · simp only [hq, ↓reduceIte, HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]
      rw [hermCommutator_mat]
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    · simp [hq]
  have hG_norm : ∀ j : Fin M, ‖(G_norm j).mat‖ ≤ 1 := by
    intro j
    rw [hG_block j]
    exact reindex_blockDiag_opNorm_le_one eqv _ fun q =>
      normalized_conj_comm_opNorm_le_one H (Q j) hlam hH (hQ j) (hsuffix_u q)
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hLpos : 0 < L := by positivity
  let ε_norm : ℝ := (β * L)⁻¹
  have hε_norm : 0 < ε_norm := inv_pos.mpr (mul_pos hβpos hLpos)
  obtain ⟨prog0, hq0, hacc0⟩ := coh.estimate (k_suf + n) M G_norm (fun _ => (1 : ℝ))
    hG_norm (fun _ => zero_le_one) ε_norm hε_norm
  let prog : StatePrepQueryProgram (k_suf + n) (Fin B_tied → ℝ) :=
    prog0.mapDecode (fun est b => ∑ j : Fin M, β_mat b j * (lamH * T * est j))
  have hmu2 : Real.sqrt (∑ _j : Fin M, (1 : ℝ) ^ 2) = Real.sqrt (M : ℝ) := by simp
  have hq_bd : (prog.queryCount : ℝ) ≤ coh.constC * (Real.sqrt (M : ℝ) * (β * L)) *
      (paperLog (max 2 ((M : ℝ) * (1 + Real.sqrt (M : ℝ) * (β * L))))) ^ coh.logExp := by
    change (prog0.queryCount : ℝ) ≤ _
    rw [hmu2] at hq0
    have hdiv : Real.sqrt (M : ℝ) / ε_norm = Real.sqrt (M : ℝ) * (β * L) := by
      dsimp only [ε_norm]; field_simp [hβpos.ne', hLpos.ne']
    rwa [hdiv] at hq0
  refine ⟨emb, W_idx, G_norm, prog, hW_u, hG_norm, hq_bd, ?_⟩
  intro ψ U_pur hU_pur hpur_vec
  let Φ := unitaryMulKet U_pur hU_pur (stdBasisKet (QubitVec (k_suf + n)) 0)
  have hexp_eq : ∀ j : Fin M,
      (MState.pure Φ).exp_val (G_norm j) =
        lamH⁻¹ * probExpect p_suf (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))) := by
    intro j
    rw [pure_exp_val_eq_vecInner_re, hG_block j]
    unfold vecInner
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    have hmul_row : ∀ q : QubitVec k_suf, ∀ a : QubitVec n,
        ((Matrix.reindex eqv eqv (WeakMeasurement.blockDiag fun r =>
          (lamH⁻¹ • hermCommutator (unitaryConjHerm (suffixAt r) (Q j)) H).mat)) *ᵥ Φ.vec) (eqv (q, a)) =
        (∑ s : ι, if emb s = q then ((Real.sqrt (p_suf s : ℝ) : ℝ) : ℂ) else 0) *
          ((lamH⁻¹ • hermCommutator (unitaryConjHerm (suffixAt q) (Q j)) H).mat *ᵥ ψ.vec) a := by
      intro q a
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eqv, Fintype.sum_prod_type, Finset.sum_eq_single q]
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          WeakMeasurement.blockDiag, Matrix.of_apply, ↓reduceIte]
        have hvec_q : ∀ b : QubitVec n, Φ.vec (eqv (q, b)) =
            (∑ s : ι, if emb s = q then ((Real.sqrt (p_suf s : ℝ) : ℝ) : ℂ) else 0) * ψ.vec b := by
          intro b
          have h := hpur_vec (eqv (q, b))
          simpa [eqv, Fin.append_left, Fin.append_right] using h
        simp_rw [hvec_q]
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      · intro r _ hr; refine Finset.sum_eq_zero fun b _ => by
          simp [Matrix.reindex_apply, WeakMeasurement.blockDiag, Ne.symm hr]
      · intro h; exact (h (Finset.mem_univ q)).elim
    have hvec_q : ∀ q : QubitVec k_suf, ∀ a : QubitVec n,
        Φ.vec (eqv (q, a)) =
          (∑ s : ι, if emb s = q then ((Real.sqrt (p_suf s : ℝ) : ℝ) : ℂ) else 0) * ψ.vec a := by
      intro q a
      have h := hpur_vec (eqv (q, a))
      simpa [eqv, Fin.append_left, Fin.append_right] using h
    simp_rw [hmul_row, hvec_q, star_mul]
    have hfac : ∀ q : QubitVec k_suf, ∀ a : QubitVec n,
        star (ψ.vec a) * star (∑ s : ι, if emb s = q then ((Real.sqrt (p_suf s : ℝ) : ℝ) : ℂ) else 0) *
          ((∑ s : ι, if emb s = q then ((Real.sqrt (p_suf s : ℝ) : ℝ) : ℂ) else 0) *
            ((lamH⁻¹ • hermCommutator (unitaryConjHerm (suffixAt q) (Q j)) H).mat *ᵥ ψ.vec) a) =
        (star (∑ s : ι, if emb s = q then ((Real.sqrt (p_suf s : ℝ) : ℝ) : ℂ) else 0) *
          (∑ s : ι, if emb s = q then ((Real.sqrt (p_suf s : ℝ) : ℝ) : ℂ) else 0)) *
          (star (ψ.vec a) *
            ((lamH⁻¹ • hermCommutator (unitaryConjHerm (suffixAt q) (Q j)) H).mat *ᵥ ψ.vec) a) :=
      fun _ _ => by ring
    simp_rw [hfac, ← Finset.mul_sum]
    have hq_collapse : ∀ q : QubitVec k_suf,
        (star (∑ s : ι, if emb s = q then ((Real.sqrt (p_suf s : ℝ) : ℝ) : ℂ) else 0) *
          (∑ s : ι, if emb s = q then ((Real.sqrt (p_suf s : ℝ) : ℝ) : ℂ) else 0)) *
          (∑ a : QubitVec n, star (ψ.vec a) *
            ((lamH⁻¹ • hermCommutator (unitaryConjHerm (suffixAt q) (Q j)) H).mat *ᵥ ψ.vec) a) =
        ∑ s : ι, if emb s = q then ((p_suf s : ℝ) : ℂ) *
          (∑ a : QubitVec n, star (ψ.vec a) *
            ((lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf s) (Q j)) H).mat *ᵥ ψ.vec) a) else 0 := by
      intro q
      by_cases hq : ∃ s : ι, emb s = q
      · rcases hq with ⟨s₀, hs₀⟩
        have hch : Classical.choose (⟨s₀, hs₀⟩ : ∃ s : ι, emb s = q) = s₀ :=
          emb.injective ((Classical.choose_spec (⟨s₀, hs₀⟩ : ∃ s : ι, emb s = q)).trans hs₀.symm)
        have hsum_q : (∑ s : ι, if emb s = q then ((Real.sqrt (p_suf s : ℝ) : ℝ) : ℂ) else 0) =
            ((Real.sqrt (p_suf s₀ : ℝ) : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single s₀]
          · simp [hs₀]
          · intro s _ hs
            have hne : emb s ≠ q := fun he => hs (emb.injective (he.trans hs₀.symm))
            simp [hne]
          · intro h; exact (h (Finset.mem_univ s₀)).elim
        have hsq : star (((Real.sqrt (p_suf s₀ : ℝ) : ℝ) : ℂ)) * ((Real.sqrt (p_suf s₀ : ℝ) : ℝ) : ℂ) =
            ((p_suf s₀ : ℝ) : ℂ) := by
          simp only [Complex.star_def, Complex.conj_ofReal]
          exact_mod_cast Real.mul_self_sqrt (prob_nonneg p_suf s₀)
        have hsuf : suffixAt q = V_suf s₀ := by
          dsimp only [suffixAt]
          have hex : ∃ s : ι, emb s = q := ⟨s₀, hs₀⟩
          simp only [hex, ↓reduceDIte, hch]
        rw [hsum_q, hsq, hsuf, Finset.sum_eq_single s₀]
        · simp [hs₀]
        · intro s _ hs
          have hne : emb s ≠ q := fun he => hs (emb.injective (he.trans hs₀.symm))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ s₀)).elim
      · push Not at hq; simp [hq]
    simp_rw [hq_collapse]
    rw [Finset.sum_comm]
    have hinner : ∀ s : ι,
        ∑ q : QubitVec k_suf, (if emb s = q then ((p_suf s : ℝ) : ℂ) *
          (∑ a : QubitVec n, star (ψ.vec a) *
            ((lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf s) (Q j)) H).mat *ᵥ ψ.vec) a) else 0) =
        ((p_suf s : ℝ) : ℂ) *
          (∑ a : QubitVec n, star (ψ.vec a) *
            ((lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf s) (Q j)) H).mat *ᵥ ψ.vec) a) := by
      intro s
      rw [Finset.sum_eq_single (emb s)]
      · simp
      · intro q _ hq; simp [Ne.symm hq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    unfold probExpect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hexp_s : (∑ a : QubitVec n, star (ψ.vec a) *
        ((lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf s) (Q j)) H).mat *ᵥ ψ.vec) a).re =
        lamH⁻¹ * gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j)) := by
      have h := pure_exp_val_eq_vecInner_re ψ (lamH⁻¹ • hermCommutator (unitaryConjHerm (V_suf s) (Q j)) H)
      rw [MState.exp_val_smul] at h
      exact h.symm
    rw [hexp_s]; ring
  refine ⟨hexp_eq, ?_⟩
  have hrun := hacc0 U_pur hU_pur
  refine le_trans hrun (probEvent_mono _ fun z hz => ?_)
  intro b
  show |∑ j : Fin M, β_mat b j * (lamH * T * prog0.decode z j) -
        ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j))))| ≤ ε
  rw [← Finset.sum_sub_distrib]
  have hdiff_j : ∀ j : Fin M,
      β_mat b j * (lamH * T * prog0.decode z j) -
        β_mat b j * (T * probExpect p_suf (fun s =>
          gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (Q j)))) =
      β_mat b j * (lamH * T) * (prog0.decode z j - (MState.pure Φ).exp_val (G_norm j)) := by
    intro j; rw [hexp_eq j]; field_simp [hlam.ne']
  simp_rw [hdiff_j]
  calc |∑ j : Fin M, β_mat b j * (lamH * T) * (prog0.decode z j - (MState.pure Φ).exp_val (G_norm j))|
      ≤ ∑ j : Fin M, |β_mat b j * (lamH * T) * (prog0.decode z j - (MState.pure Φ).exp_val (G_norm j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin M, |β_mat b j| * (lamH * T * ε_norm) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_pos (mul_pos hlam hT), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz j) (mul_pos hlam hT).le) (abs_nonneg _)
    _ = (∑ j : Fin M, |β_mat b j|) * (lamH * T * ε_norm) := by rw [← Finset.sum_mul]
    _ ≤ β * (lamH * T * ε_norm) := mul_le_mul_of_nonneg_right (hβ_row b) (by positivity)
    _ = ε := by
        simp only [ε_norm, L]
        field_simp [hβpos.ne', hlam.ne', hT.ne', hε.ne']

/-! ### 3.5 Explicitly Separated External Cited Baselines & Paper-Derived Table 4 / Table 5 Reductions
    (`app_extensions.tex:351–381, 475–495`) -/

/-- **Explicitly Labeled External Literature Baseline Contract (`app_extensions.tex:351–358`):**
    Captures an external shadow-tomography baseline cited from the literature (NEVER an `axiom`,
    cleanly separated from the paper's own internally proved zero-premise theorems):
    - Matchgates (`[WHLB23]`): `copiesOf n M α δ = C * n² * α² * paperLog(M / δ)`, `batchSize = 1`.
    - Fermionic coloring (`[KGKB24, JJSW25]`): `copiesOf n M α δ = C * α⁶ * paperLog(M / δ)`, `batchSize = 2`.
    - Bell + collective signs (`[HKP21]`): `copiesOf n M α δ = C * α⁴ * paperLog(M / δ)`, `batchSize = O(α² log(M/δ))`. -/
structure CitedBaselineTomoContract (n M : ℕ) where
  batchOf : ℝ → ℝ → ℕ
  copiesOf : ℝ → ℝ → ℝ
  copiesOf_nonneg : ∀ α δ, 0 < α → 0 < δ → 0 ≤ copiesOf α δ
  copiesOf_mono : ∀ {α₁ α₂ δ}, 1 ≤ α₁ → α₁ ≤ α₂ → 0 < δ → copiesOf α₁ δ ≤ copiesOf α₂ δ
  batchOf_mono : ∀ {α₁ α₂ δ}, 1 ≤ α₁ → α₁ ≤ α₂ → 0 < δ → batchOf α₁ δ ≤ batchOf α₂ δ
  run : ∀ (Q : Fin M → PauliString (n + 1)) {α δ : ℝ} (_hα : 1 ≤ α) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
    ∃ (Prot : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin M → ℝ) (batchOf α δ)),
      (∀ τ : AdaptiveBatchProtocol.Transcript Prot,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ copiesOf α δ) ∧
      ∀ ρ : MState (QubitVec (n + 1)),
        1 - δ ≤ protocolEventProb Prot ρ (fun est =>
          ∀ j : Fin M, |est j - ρ.exp_val (pauliHerm (Q j))| ≤ 1 / α)

/-- **Paper-Derived Table 4 Deduction (`app_extensions.tex:351–381`, `tab:chemistry-adapt`):**
    Wired directly through `direct_reverse_shift_identity` on the concrete flagged shifted
    mixture `liftFlagState (revShiftFlagState c P_H hlam ρ)` for `H = h0 • 1 + ∑ c_ℓ P_{H,ℓ}`
    (`λ_H = ∑ |c_ℓ| > 0`, `L = λ_H / ε ≥ 1`): applying any cited external baseline
    `base : CitedBaselineTomoContract n M` at accuracy `1 / (β L)` recovers the ACTUAL tied
    derivatives `∑_j β_mat b j * gradDir H ρ (pauliHerm (P j))` simultaneously to error `≤ ε`
    with probability `≥ 1 - δ` in `≤ base.copiesOf (β L) δ` copies of `revShiftFlagState`:
    - Matchgates `[WHLB23]` (`C n² α² log(M/δ)` at `B = 1`): `O(n² L² log(M/δ))` copies;
    - Fermionic coloring `[KGKB24, JJSW25]` (`C α⁶ log(M/δ)` at `B = 2`): `O(L⁶ log(M/δ))` copies;
    - Bell + sign tests `[HKP21]` (`C α⁴ log(M/δ)` at `B = O(α² log(M/δ))`): `O(L⁴ log(M/δ))` copies. -/
theorem table4_shifted_mixture_deduction {n M T_H B_tied : ℕ}
    (base : CitedBaselineTomoContract n M)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (P : Fin M → PauliString n)
    (β_mat : Fin B_tied → Fin M → ℝ) {β ε δ : ℝ}
    (hβ : 1 ≤ β) (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    (hε : 0 < ε) (hL : 1 ≤ (∑ l : Fin T_H, |c l|) / ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    let H : HermitianMat (QubitVec n) ℂ :=
      h0 • (1 : HermitianMat (QubitVec n) ℂ) + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let L := lamH / ε
    let α := β * L
    ∃ (Prot : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) (base.batchOf α δ)),
      (∀ τ : AdaptiveBatchProtocol.Transcript Prot,
        (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ base.copiesOf α δ) ∧
      ∀ (ρ : MState (QubitVec n)),
        1 - δ ≤ protocolEventProb Prot (liftFlagState (revShiftFlagState c P_H hlam ρ)) (fun out =>
          ∀ b : Fin B_tied,
            |out b - ∑ j : Fin M, β_mat b j * gradDir H ρ (pauliHerm (P j))| ≤ ε) := by
  intro lamH H L α
  have hlam' : 0 < lamH := hlam
  have hα : 1 ≤ α := one_le_mul_of_one_le_of_one_le hβ hL
  let Q : Fin M → PauliString (n + 1) := fun j => Fin.cons Pauli1.Y (P j)
  obtain ⟨rawProt, hcopies, hacc⟩ := base.run Q hα hδ0 hδ1
  let post : (Fin M → ℝ) → Fin B_tied → ℝ := fun est b => ∑ j : Fin M, β_mat b j * (-(lamH * est j))
  refine ⟨extMapProtocolOut post rawProt, ?_, ?_⟩
  · intro τ
    rcases extMapProtocolOut_copies post rawProt τ with ⟨τ₀, hτ₀⟩
    rw [hτ₀]; exact hcopies τ₀
  · intro ρ
    rw [extMapProtocolOut_event_prob]
    refine le_trans (hacc (liftFlagState (revShiftFlagState c P_H hlam ρ)))
      (probEvent_mono _ fun τ hτ b => ?_)
    have hshift := (direct_reverse_shift_identity h0 c P_H hlam ρ).2.1
    have hgrad_eq : ∀ j : Fin M,
        gradDir H ρ (pauliHerm (P j)) =
          -(lamH * (liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j))) := by
      intro j
      have h1 := hshift (pauliHerm (P j))
      have h2 := liftFlagState_exp_val (revShiftFlagState c P_H hlam ρ) (negYFlagOp (pauliHerm (P j)))
      rw [liftFlagHerm_negY_pauli (P j)] at h2
      have hneg : (liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (-(pauliHerm (Q j))) =
          -((liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j))) := by
        rw [MState.exp_val, MState.exp_val, inner_neg_right]
      have hdiv : -((liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j))) =
          gradDir H ρ (pauliHerm (P j)) / lamH := by
        rw [← hneg, h2]; exact h1
      have hmul := congrArg (lamH * ·) hdiv
      have hrhs : lamH * (gradDir H ρ (pauliHerm (P j)) / lamH) = gradDir H ρ (pauliHerm (P j)) := by
        field_simp [hlam'.ne']
      linarith
    dsimp only [post]
    simp_rw [hgrad_eq]
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ j : Fin M,
        β_mat b j * (-(lamH * AdaptiveBatchProtocol.transcriptOut τ j)) -
          β_mat b j * (-(lamH * (liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j)))) =
        -(β_mat b j * lamH * (AdaptiveBatchProtocol.transcriptOut τ j -
          (liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j)))) :=
      fun _ => by ring
    simp_rw [hrew, Finset.sum_neg_distrib, abs_neg]
    have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    calc |∑ j : Fin M, β_mat b j * lamH * (AdaptiveBatchProtocol.transcriptOut τ j -
            (liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j)))|
        ≤ ∑ j : Fin M, |β_mat b j * lamH * (AdaptiveBatchProtocol.transcriptOut τ j -
            (liftFlagState (revShiftFlagState c P_H hlam ρ)).exp_val (pauliHerm (Q j)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, |β_mat b j| * (lamH * (1 / α)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos hlam', mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hτ j) hlam'.le) (abs_nonneg _)
      _ = (∑ j : Fin M, |β_mat b j|) * (lamH * (1 / α)) := by rw [← Finset.sum_mul]
      _ ≤ β * (lamH * (1 / α)) := mul_le_mul_of_nonneg_right (hβ_row b) (by positivity)
      _ = ε := by simp only [α, L]; field_simp [hβpos.ne', hlam'.ne', hε.ne']

private lemma stage2_clipped_tied_err_le {M : ℕ} {β_row m raw : Fin M → ℝ}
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
        rw [hτ_eq]; have hβ0 : β ≠ 0 := by linarith only [hβ]
        field_simp [hT.ne', hβ0]; ring
    _ ≤ ε / 2 := by linarith

/-- **Paper-Derived Table 5 Amplified-Suffix Query Deduction (`app_extensions.tex:357–358, 475–495`,
    `tab:chemistry-uccsd`):**
    Wired directly into a genuine state-independent `TwoStageGradProtocol n (Fin B_tied → ℝ)`
    running Stage-1 QPE calibration (`qpeCalDist`) + Stage-2 external baseline `base` on the
    ACTUAL residual-amplified suffix state `ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (rOf runs) ψ`,
    with exact proved Grover preparation cost `4 * (2 * r + 1) ≤ 24 β (L / x)` queries per Stage-2
    copy (ZERO free `C_prep` parameter!). On EVERY pure state `ψ` (`Δ = Δ_H(ψ)`, `x = max 1 (Δ T / ε)`),
    with Born-rule probability `≥ 1 - δ`:
    - `P_prot.batchSize τ ≤ base.batchOf (24 * β * x) (δ / 4)`,
    - `(P_prot.totalQueries τ : ℝ) ≤ 1441792 * β * L * paperLog (M / δ) + 24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4)`,
    - `∀ b, |P_prot.output τ b - ∑ j, β_mat b j * (T * E_s[gradDir H |ψ⟩ (V_s P_j V_s†)])| ≤ ε / 2`.
    Substituting the 3 cited external baselines yields Table 5's cited rows:
    - Matchgates `[WHLB23]` (`n² α² log(M/δ)`, `B = 1`): `O(n² L x log(M/δ))` queries;
    - Fermionic coloring `[KGKB24, JJSW25]` (`α⁶ log(M/δ)`, `B = 2`): `O(L x⁵ log(M/δ))` queries;
    - Bell + sign tests `[HKP21]` (`α⁴ log(M/δ)`, `B = O(α² log(M/δ))`): `O(L x³ log(M/δ))` queries.
    *(The paper's own two rows — Amplified Pauli `O(L x³ log² M)` and Amplified General Retained
    `O(L x log⁵ M)` — are proved 100% unconditionally without any external baseline in
    `WUP.cor_adapt_uccsd_fully_unconditional` and `WUP.cor_adapt_uccsd_general_fully_unconditional`.)* -/
theorem table5_amplified_suffix_deduction {n M a_H B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (base : CitedBaselineTomoContract n M) (hM : 1 ≤ M)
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
    ∃ P_prot : TwoStageGradProtocol n (Fin B_tied → ℝ),
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            gradDir H (MState.pure ψ) (unitaryConjHerm (V_suf s) (pauliHerm (P j)))))
        1 - δ ≤ probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          P_prot.batchSize τ ≤ base.batchOf (24 * β * x) (δ / 4) ∧
          (P_prot.totalQueries τ : ℝ) ≤
            1441792 * β * L * paperLog ((M : ℝ) / δ) +
              24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4) ∧
          (∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2)) := by
  intro L
  have hP_norm : ∀ j : Fin M, ‖(pauliHerm (P j)).mat‖ ≤ 1 := fun j => by
    rw [pauliHerm_mat]; exact l2_opNorm_unitary_le_one (pauliMat_unitary (P j))
  let τ_thr : ℝ := ε / (2 * β * T)
  have hτ : 0 < τ_thr := by dsimp only [τ_thr]; positivity
  let A : ℝ := lamH / τ_thr
  have hA_eq : A = 2 * β * L := by
    dsimp only [A, τ_thr, L]
    have hβ0 : β ≠ 0 := by linarith
    field_simp [hε.ne', hT.ne', hβ0]
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hδ4_pos : 0 < δ / 4 := by positivity
  have hδ4_lt : δ / 4 < 1 / 2 := by linarith
  -- Case 1: `A ≤ 1` — state-independent zero-query early-return protocol.
  by_cases hA_le : A ≤ 1
  · refine ⟨TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0), fun ψ => ?_⟩
    intro E Δ x target
    have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
    have hΔ_le_τ : Δ ≤ τ_thr := hAA.2.1.2.2.1.trans ((div_le_one hτ).mp hA_le)
    have hx_ge1 : 1 ≤ x := le_max_left _ _
    have hok : ∀ τ : (TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).Transcript,
        (TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).batchSize τ ≤
          base.batchOf (24 * β * x) (δ / 4) ∧
        ((TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).totalQueries τ : ℝ) ≤
          1441792 * β * L * paperLog ((M : ℝ) / δ) +
            24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4) ∧
        ∀ b : Fin B_tied, |(TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).output τ b - target b| ≤ ε / 2 := by
      intro τ
      rw [TwoStageGradProtocol.constZero_totalQueries, TwoStageGradProtocol.constZero_output, Nat.cast_zero]
      have hM_pos := paperLog_pos ((M : ℝ) / δ)
      have hcp_nn : 0 ≤ base.copiesOf (24 * β * x) (δ / 4) :=
        base.copiesOf_nonneg _ _ (by positivity) hδ4_pos
      refine ⟨Nat.zero_le _, by positivity, fun b => ?_⟩
      rw [zero_sub, abs_neg]
      calc |target b|
          ≤ β * T * Δ := tied_grad_abs_le_of_Delta H ψ (fun j => pauliHerm (P j)) hP_norm
            p_suf V_suf hV_suf hT (β_mat b) (hβ_row b)
        _ ≤ β * T * τ_thr := mul_le_mul_of_nonneg_left hΔ_le_τ (by positivity)
        _ = ε / 2 := by
          dsimp only [τ_thr]
          have hβ0 : β ≠ 0 := by linarith
          field_simp [hT.ne', hβ0]
    have h1 : probEvent ((TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).runLaw
        U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).batchSize τ ≤
            base.batchOf (24 * β * x) (δ / 4) ∧
          ((TwoStageGradProtocol.constZero n (n + 1 + a_H) (fun _ => 0)).totalQueries τ : ℝ) ≤
            1441792 * β * L * paperLog ((M : ℝ) / δ) +
              24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4) ∧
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
  have hstage2 : ∀ runs : CalType,
      ∃ (r_r B_r : ℕ) (prot_r : AdaptiveBatchProtocol (QubitVec (n + 1)) (Fin B_tied → ℝ) B_r),
        (1 / 4 < A * t_hat runs →
          let r := Nat.ceil ((1 / (4 * t_hat runs) - 1) / 2)
          let k := 2 * r + 1
          let f_tilde := max (τ_thr / 4) (min (2 * lamH) (lamH * calibRatio k (t_hat runs)))
          let y := Nat.ceil (f_tilde / τ_thr)
          let α_r : ℝ := 4 * (y : ℝ)
          r_r = r ∧ B_r = base.batchOf α_r (δ / 4) ∧
          (∀ t : prot_r.Transcript,
            (AdaptiveBatchProtocol.transcriptCopies t : ℝ) ≤ base.copiesOf α_r (δ / 4)) ∧
          ∀ (ρ : MState (QubitVec (n + 1))) (E : (Fin B_tied → ℝ) → Prop) [DecidablePred E],
            (∀ raw : Fin M → ℝ,
              (∀ i : Fin M, |raw i - ρ.exp_val (pauliHerm (liftedP i))| ≤ 1 / α_r) →
              E (fun b => ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (-(raw j)))))) →
            1 - δ / 4 ≤ protocolEventProb prot_r ρ E) ∧
        (A * t_hat runs ≤ 1 / 4 →
          r_r = 0 ∧ B_r = 0 ∧ (∀ t : prot_r.Transcript, AdaptiveBatchProtocol.transcriptCopies t = 0) ∧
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
      let α_r : ℝ := 4 * (y : ℝ)
      have hprops0 := (calib_least_odd_props hε hT hβ hlam (le_refl (0 : ℝ)) hlam.le hA_le hth_lo hth_hi hbig).1
      have hy_ge1 : 1 ≤ y := hprops0.2.2.2.1
      have hα_ge1 : 1 ≤ α_r := by
        dsimp only [α_r]
        have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
        linarith
      obtain ⟨rawProt, hNt_bd, hacc_t⟩ := base.run liftedP hα_ge1 hδ4_pos hδ4_lt
      let postProc : (Fin M → ℝ) → Fin B_tied → ℝ := fun raw b =>
        ∑ j : Fin M, β_mat b j * (T * f_tilde * max (-1) (min 1 (-(raw j))))
      refine ⟨r, base.batchOf α_r (δ / 4), extMapProtocolOut postProc rawProt, ?_, ?_⟩
      · intro _
        refine ⟨rfl, rfl, fun t => ?_, fun ρ E _ hE => ?_⟩
        · rcases extMapProtocolOut_copies postProc rawProt t with ⟨t₀, ht₀⟩
          rw [ht₀]; exact hNt_bd t₀
        · rw [extMapProtocolOut_event_prob]
          exact (hacc_t ρ).trans (probEvent_mono _ fun t ht => hE _ ht)
      · intro hle; linarith
    · push Not at hbig
      refine ⟨0, 0, .halt (fun _ => 0),
        fun hgt => (not_lt_of_ge hbig hgt).elim,
        fun _ => ⟨rfl, rfl, fun t => by cases t; rfl,
          fun ρ E _ hE => by rw [protocolEventProb_halt]; simp [hE]⟩⟩
  choose rOf batchOf protOf hbig_of hsmall_of using hstage2
  let P_prot : TwoStageGradProtocol n (Fin B_tied → ℝ) :=
    { m_bits := m_bits, k_med := k_med, rOf := rOf, batchOf := batchOf,
      liveQubitsOf := fun runs => (batchOf runs) * (n + 1) + a_H, protOf := protOf }
  refine ⟨P_prot, fun ψ => ?_⟩
  intro E Δ x target
  have hAA := grover_residual_aa_identity H hlam U_H hBE_H ψ
  have hΔ0 : 0 ≤ Δ := vecNorm_nonneg _
  have hΔ_le : Δ ≤ lamH := hAA.2.1.2.2.1
  have ht0 : 0 ≤ Real.arcsin (Δ / lamH) / Real.pi := hAA.2.1.2.2.2.1
  have ht1 : Real.arcsin (Δ / lamH) / Real.pi ≤ 1 / 2 := hAA.2.1.2.2.2.2.1
  have hQPE := grover_qpe_calibration H hlam hA_le hδ0 U_H hBE_H ψ
  let t : ℝ := Real.arcsin (Δ / lamH) / Real.pi
  have hx_ge1 : 1 ≤ x := le_max_left _ _
  let QBound : ℝ := 1441792 * β * L * paperLog ((M : ℝ) / δ) +
    24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4)
  have hQ_cal_bd : (P_prot.calQueries : ℝ) ≤ 1441792 * β * L * paperLog ((M : ℝ) / δ) := by
    have hmed_bd := two_mul_clog_ceil_four_div_le hδ0 hδ1
    have hlog_mono : paperLog (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
      paperLog_mono (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hM) hδ0.le)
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
  let Good : P_prot.CalRuns → Prop := fun runs => |t_hat runs - t| ≤ 1 / (1024 * A)
  let Bad : P_prot.Transcript → Prop := fun τ =>
    ¬ (P_prot.batchSize τ ≤ base.batchOf (24 * β * x) (δ / 4) ∧
       (P_prot.totalQueries τ : ℝ) ≤ QBound ∧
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
      let α_r : ℝ := 4 * (y : ℝ)
      rcases hbig_of runs hbig with ⟨hr_eq, hB_eq, hN_tr, hacc_r⟩
      have hprops := calib_least_odd_props hε hT hβ hlam hΔ0 hΔ_le hA_le hth_lo hth_hi hbig
      rcases hprops.2 hgood with ⟨⟨hΔ_pos, _⟩, hk_bd, hsin_kt, _, ⟨_, hft_err⟩, hy_bd⟩
      have hy_ge1 : 1 ≤ y := hprops.1.2.2.2.1
      have hα_ge1 : 1 ≤ α_r := by
        dsimp only [α_r]
        have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge1
        linarith
      have hα_le : α_r ≤ 24 * β * x := by
        dsimp only [α_r]; have hy_bd' : (y : ℝ) ≤ 6 * β * x := hy_bd; linarith only [hy_bd']
      have hB_le : ∀ tr : (P_prot.protOf runs).Transcript,
          P_prot.batchSize ⟨runs, tr⟩ ≤ base.batchOf (24 * β * x) (δ / 4) := fun _ => by
        change batchOf runs ≤ base.batchOf (24 * β * x) (δ / 4)
        rw [hB_eq]; exact base.batchOf_mono hα_ge1 hα_le hδ4_pos
      have hQ_all : ∀ tr : (P_prot.protOf runs).Transcript, (P_prot.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hNt' : (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤ base.copiesOf (24 * β * x) (δ / 4) :=
          (hN_tr tr).trans (base.copiesOf_mono hα_ge1 hα_le hδ4_pos)
        have hk_bd' : (k : ℝ) ≤ 6 * β * (L / x) := hk_bd
        have h4k_bd : ((4 * k : ℕ) : ℝ) ≤ 24 * β * (L / x) := by push_cast; linarith only [hk_bd']
        have htomo_q : ((4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤
            24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4) := by
          change ((4 * (2 * rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ _
          rw [hr_eq, Nat.cast_mul]
          exact mul_le_mul h4k_bd hNt' (Nat.cast_nonneg _) (by positivity)
        change ((P_prot.calQueries + 4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies tr : ℕ) : ℝ) ≤ QBound
        rw [Nat.cast_add]; dsimp only [QBound]; linarith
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
        rw [hcommon (pauliHerm (P j)), ← liftFlagState_exp_val _ (negYFlagOp (pauliHerm (P j))),
          liftFlagHerm_negY_pauli (P j)]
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
          have hft_η : f_tilde * (1 / α_r) ≤ τ_thr / 4 := by
            dsimp only [α_r]
            have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hft_le_yt : f_tilde ≤ (y : ℝ) * τ_thr := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
            linarith only [hft_le_yt]
          exact stage2_clipped_tied_err_le hT hε hβ rfl (hβ_row b)
            (le_trans (by positivity) hprops.1.2.2.1.1) hft_η hft_err
            (fun j => by
              rw [abs_neg]
              exact (exp_val_abs_le_opNorm ρ_tomo (pauliHerm (liftedP j))).trans (by
                rw [pauliHerm_mat]; exact l2_opNorm_unitary_le_one (pauliMat_unitary (liftedP j))))
            (fun j => by
              have h1 : -(raw j) - -(ρ_tomo.exp_val (pauliHerm (liftedP j))) =
                  -(raw j - ρ_tomo.exp_val (pauliHerm (liftedP j))) := by ring
              rw [h1, abs_neg]; exact hraw j)
        exact hacc'.trans (probEvent_mono _ fun tr htr => by
          rw [not_not]; exact ⟨hB_le tr, hQ_all tr, htr⟩)
      have hcompl := probEvent_compl ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl]
    · push Not at hbig
      rcases hsmall_of runs hbig with ⟨_, hB0, hcp0, hout0⟩
      have hcal := (calibration_ratio_deriv_bound hτ hlam le_rfl (by linarith only [hτ]) hA_le hΔ0 hΔ_le hgood).1 hbig
      have hΔ_lt_τ : Δ < τ_thr := lt_of_le_of_lt hcal.1 hcal.2
      have hB_le : ∀ tr : (P_prot.protOf runs).Transcript,
          P_prot.batchSize ⟨runs, tr⟩ ≤ base.batchOf (24 * β * x) (δ / 4) := fun _ => by
        change batchOf runs ≤ base.batchOf (24 * β * x) (δ / 4)
        rw [hB0]; exact Nat.zero_le _
      have hQ_all : ∀ tr : (P_prot.protOf runs).Transcript, (P_prot.totalQueries ⟨runs, tr⟩ : ℝ) ≤ QBound := by
        intro tr
        have hzero_tr : P_prot.totalQueries ⟨runs, tr⟩ = P_prot.calQueries := by
          dsimp only [TwoStageGradProtocol.totalQueries]; rw [hcp0 tr]; simp
        rw [hzero_tr]
        have hcp_nn : 0 ≤ base.copiesOf (24 * β * x) (δ / 4) :=
          base.copiesOf_nonneg _ _ (by positivity) hδ4_pos
        dsimp only [QBound]
        have h2 : 0 ≤ 24 * β * (L / x) * base.copiesOf (24 * β * x) (δ / 4) := by positivity
        linarith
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
            _ = ε / 2 := by
              dsimp only [τ_thr]
              have hβ0 : β ≠ 0 := by linarith
              field_simp [hT.ne', hβ0]
        have h1 : protocolEventProb (P_prot.protOf runs)
            (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ) E_est = 1 :=
          hout0 _ E_est h0_ok
        calc (1 : ℝ)
            = protocolEventProb (P_prot.protOf runs)
                (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ) E_est := h1.symm
          _ ≤ probEvent ((P_prot.protOf runs).transcriptLaw
                (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
                (fun tr => ¬ Bad ⟨runs, tr⟩) := probEvent_mono _ fun tr htr => by
                  rw [not_not]; exact ⟨hB_le tr, hQ_all tr, htr⟩
      have hcompl := probEvent_compl ((P_prot.protOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hBE_H.1 p_suf V_suf hV_suf (P_prot.rOf runs) ψ)))
        (fun tr => Bad ⟨runs, tr⟩)
      linarith only [hsucc, hcompl, hδ0]
  have hbad_le : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad ≤ δ / 4 + δ / 4 :=
    probEvent_bindSigma_le _ _ Good Bad (by positivity) hcal_fail hcond_fail
  have hcompl := probEvent_compl (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) Bad
  have hnn : probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ => ¬ Bad τ) =
      probEvent (P_prot.runLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
        P_prot.batchSize τ ≤ base.batchOf (24 * β * x) (δ / 4) ∧
        (P_prot.totalQueries τ : ℝ) ≤ QBound ∧
        ∀ b : Fin B_tied, |P_prot.output τ b - target b| ≤ ε / 2) := by
    unfold probEvent; refine Finset.sum_congr ?_ fun _ _ => rfl; ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, not_not]
  rw [← hnn, hcompl]; linarith only [hbad_le, hδ0]

/-- **Table 5 Coherent-Estimation Crossover Points (`app_extensions.tex:492–493`):**
    Up to logarithms, the paper's two amplified UCCSD rows match coherent estimation (`L √M`) at:
    - Amplified Pauli (`L x³`): matches `L √M` at `x = M^(1/6)` (`L x³ ≤ L √M ↔ x ≤ M^(1/6)`).
    - Amplified General Retained (`L x`): matches `L √M` at `x = √M` (`L x ≤ L √M ↔ x ≤ √M`). -/
theorem table5_coherent_crossover_points {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    (L * (M ^ ((1 : ℝ) / 6)) ^ 3 = L * Real.sqrt M) ∧
    (∀ x : ℝ, 0 ≤ x → (L * x ^ 3 ≤ L * Real.sqrt M ↔ x ≤ M ^ ((1 : ℝ) / 6))) ∧
    (∀ x : ℝ, 0 ≤ x → (L * x ≤ L * Real.sqrt M ↔ x ≤ Real.sqrt M)) := by
  have h16 : (M ^ ((1 : ℝ) / 6)) ^ 3 = Real.sqrt M := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (M ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul hM.le]
    norm_num
  have h16_nn : 0 ≤ M ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hM.le _
  refine ⟨by rw [h16], fun x hx0 => ?_, fun x _ => ?_⟩
  · constructor
    · intro hle
      have hpow : x ^ 3 ≤ (M ^ ((1 : ℝ) / 6)) ^ 3 := by
        rw [h16]; nlinarith
      by_contra hgt
      push Not at hgt
      have hlt : (M ^ ((1 : ℝ) / 6)) ^ 3 < x ^ 3 := pow_lt_pow_left₀ hgt h16_nn (by norm_num)
      linarith
    · intro hxle
      have hpow : x ^ 3 ≤ (M ^ ((1 : ℝ) / 6)) ^ 3 := pow_le_pow_left₀ hx0 hxle 3
      rw [h16] at hpow
      nlinarith
  · constructor <;> intro h <;> nlinarith

end ComparisonTableDeductions

end WUP.ADAPTGradients
