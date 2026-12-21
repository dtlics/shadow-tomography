import WUP.FeedbackInfo.RatesGeneral

/-!
# Parallel-Probe Feedback Estimator Rates (WUP.FeedbackInfo.Rates)

Concrete N-parallel-probe instantiation on QubitVec (M * N) × d:
boolToQubit, weakMeasState_n_spin_tail, parallelProbeProtocol, and
Proposition C.2 (prop_feedback_rates, sec_estimator.tex:185–286).
-/

noncomputable section

namespace WUP.FeedbackInfo

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

section FeedbackRates

/-! ### Concrete `N`-Parallel-Probe Instantiation (`prop_feedback_rates`, Proposition C.2) -/

open WUP.WeakMeasurement

/-- Canonical bijection `Bool ≃ Qubit` matching `signVal` (`true ↦ 1, false ↦ -1`) with
    `qubitSign` (`0 ↦ 1, 1 ↦ -1`). -/
def boolToQubit : Bool ≃ Qubit where
  toFun := fun b => if b then (0 : Qubit) else (1 : Qubit)
  invFun := fun q => q = (0 : Qubit)
  left_inv := fun b => by cases b <;> decide
  right_inv := fun q => by fin_cases q <;> decide

lemma qubitSign_boolToQubit (b : Bool) : WeakMeasurement.qubitSign (boolToQubit b) = signVal b := by
  cases b <;> simp [boolToQubit, WeakMeasurement.qubitSign, signVal]

lemma signVal_boolToQubit_symm (q : Qubit) : signVal (boolToQubit.symm q) = WeakMeasurement.qubitSign q := by
  fin_cases q <;> simp [boolToQubit, WeakMeasurement.qubitSign, signVal]

/-- Repeated probe operators `R_rep : Fin (M * N) → HermitianMat d ℂ` placing `N` copies of `(tests i).R`. -/
def repTestsR {M N : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) : Fin (M * N) → HermitianMat d ℂ :=
  fun p => (tests (finProdFinEquiv.symm p).1).R

/-- Step-`j` field operator `F_j(ĉ) = (-16 u² / γ) Q(ĉ)` (`sec_estimator.tex:161`). -/
def feedbackFieldOp {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (u γ : ℝ) (cHat : Fin M → ℝ) : HermitianMat d ℂ :=
  (-16 * u ^ 2 / γ) • lossOp tests cHat

open scoped Matrix.Norms.L2Operator in
/-- Helper: `|ω.exp_val A| ≤ ‖A.mat‖` from `hermitian_bounds_of_l2_opNorm`. -/
lemma abs_exp_val_le_l2_opNorm {d : Type} [Fintype d] [DecidableEq d]
    (ω : MState d) (A : HermitianMat d ℂ) :
    |ω.exp_val A| ≤ ‖A.mat‖ := by
  have hb := hermitian_bounds_of_l2_opNorm A
  have h1 := ω.exp_val_le_exp_val hb.1
  have h2 := ω.exp_val_le_exp_val hb.2
  rw [ω.exp_val_smul, ω.exp_val_one, mul_one] at h1 h2
  exact abs_le.mpr ⟨h1, h2⟩

open scoped Matrix.Norms.L2Operator in
/-- Helper: `‖A.mat ^ 2‖ ≤ ‖A.mat‖ ^ 2` and `0 ≤ ω.exp_val (A ^ 2) ≤ ‖A.mat‖ ^ 2`. -/
lemma exp_val_sq_bounds {d : Type} [Fintype d] [DecidableEq d]
    (ω : MState d) (A : HermitianMat d ℂ) :
    0 ≤ ω.exp_val (A ^ 2) ∧ ω.exp_val (A ^ 2) ≤ ‖A.mat‖ ^ 2 := by
  have hnn : (0 : HermitianMat d ℂ) ≤ A ^ 2 := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
    simpa [A.H] using Matrix.posSemidef_conjTranspose_mul_self A.mat
  have h1 : 0 ≤ ω.exp_val (A ^ 2) := by
    have := ω.exp_val_le_exp_val hnn
    simpa [MState.exp_val] using this
  have h2 : ω.exp_val (A ^ 2) ≤ ‖A.mat‖ ^ 2 := by
    have habs := abs_exp_val_le_l2_opNorm ω (A ^ 2)
    have hnorm : ‖(A ^ 2).mat‖ = ‖A.mat‖ ^ 2 := by
      rw [HermitianMat.mat_pow, sq, sq]
      simpa [A.H] using Matrix.l2_opNorm_conjTranspose_mul_self A.mat
    linarith [(le_abs_self _).trans habs]
  exact ⟨h1, h2⟩

open scoped Matrix.Norms.L2Operator in
/-- Reindexing helper: unitary similarity under a basis bijection `e : d₁ ≃ d₂` commutes with `unitaryEvol`. -/
lemma unitaryEvol_reindex {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (e : d₁ ≃ d₂) (H₁ : HermitianMat d₁ ℂ) (H₂ : HermitianMat d₂ ℂ)
    (hH : ∀ i j, H₁.mat i j = H₂.mat (e i) (e j)) (t : ℝ) (i j : d₁) :
    unitaryEvol H₁ t i j = unitaryEvol H₂ t (e i) (e j) := by
  let g : ℝ → Matrix d₁ d₁ ℂ := fun s => Matrix.of fun a b => unitaryEvol H₂ s (e a) (e b)
  have hg0 : g 0 = 1 := by
    ext a b; simp [g, unitaryEvol_zero, Matrix.one_apply, e.injective.eq_iff]
  have hgd : ∀ s : ℝ,
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d₁)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d₁)
      let _ : NormedAlgebra ℝ (Matrix d₁ d₁ ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      HasDerivAt g (((-Complex.I) • H₁.mat) * g s) s := by
    intro s
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d₁)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d₁)
    let _ : NormedAlgebra ℝ (Matrix d₁ d₁ ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
    let hclm : Matrix d₂ d₂ ℂ →L[ℝ] Matrix d₁ d₁ ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun (M : Matrix d₂ d₂ ℂ) => Matrix.of fun a b => M (e a) (e b)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have h2 : HasDerivAt (fun r => unitaryEvol H₂ r) (((-Complex.I) • H₂.mat) * unitaryEvol H₂ s) s := by
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d₂)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d₂)
      let _ : NormedAlgebra ℝ (Matrix d₂ d₂ ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      exact hasDerivAt_unitaryEvol H₂ s
    have hcomp : HasDerivAt (fun r => hclm (unitaryEvol H₂ r)) (hclm (((-Complex.I) • H₂.mat) * unitaryEvol H₂ s)) s :=
      hclm.hasFDerivAt.comp_hasDerivAt s h2
    refine hcomp.congr_deriv ?_
    ext a b
    change ((-Complex.I • H₂.mat) * unitaryEvol H₂ s) (e a) (e b) =
      ((-Complex.I • H₁.mat) * g s) a b
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, g]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => by rw [hH a k, Matrix.of_apply]
  have heq := unitaryEvol_unique_of_hasDerivAt H₁ hg0 hgd t
  exact (congrFun₂ heq i j).symm

open scoped Matrix.Norms.L2Operator in
/-- Sub-Gaussian tail bound for coordinate `i₀`'s `N` parallel probes in `weakMeasState`:
    isolating the `N` probes of `i₀` via `Equiv` and applying `n_spin_subgaussian_mgf` Part 4! -/
theorem weakMeasState_n_spin_tail {M N : ℕ} (hN : 0 < N) {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (tests : Fin M → QuantumTest d)
    (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    {u : ℝ} (hu : 0 ≤ u) (ω : MState d) (i₀ : Fin M) {x : ℝ} (hx : 0 ≤ x) :
    let R_rep := repTestsR (N := N) tests
    let Q := (probeYPOVM (M * N) d).measure (weakMeasState F R_rep (u / Real.sqrt (N : ℝ)) ω 1)
    let ySum : QubitVec (M * N) → ℝ := fun y =>
      (∑ t : Fin N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i₀, t)))) / Real.sqrt (N : ℝ)
    probEvent Q (fun y => x ≤ |ySum y|) ≤ 2 * Real.exp (-3 * x ^ 2 / 8 + u * x) := by
  intro R_rep Q ySum
  let RestIdx : Type := { p : Fin (M * N) // (finProdFinEquiv.symm p).1 ≠ i₀ }
  let d_rest : Type := (RestIdx → Qubit) × d
  let eQ : QubitVec N × (RestIdx → Qubit) ≃ QubitVec (M * N) :=
    { toFun := fun q p =>
        if h : (finProdFinEquiv.symm p).1 = i₀ then q.1 (finProdFinEquiv.symm p).2 else q.2 ⟨p, h⟩
      invFun := fun y => (fun t => y (finProdFinEquiv (i₀, t)), fun p => y p.1)
      left_inv := fun ⟨qN, qR⟩ => Prod.ext
        (funext fun t => by simp [Equiv.symm_apply_apply])
        (funext fun ⟨p, hp⟩ => by dsimp only; simp only [hp, ↓reduceDIte])
      right_inv := fun y => funext fun p => by
        by_cases h : (finProdFinEquiv.symm p).1 = i₀
        · simp only [h, ↓reduceDIte]
          congr 1
          have hp_eq : finProdFinEquiv (i₀, (finProdFinEquiv.symm p).2) = p := by
            conv_rhs => rw [← finProdFinEquiv.apply_symm_apply p]
            congr 1; exact Prod.ext h.symm rfl
          exact hp_eq
        · dsimp only; simp only [h, ↓reduceDIte] }
  let eHilb : QubitVec N × d_rest ≃ QubitVec (M * N) × d :=
    (Equiv.prodAssoc (QubitVec N) (RestIdx → Qubit) d).symm.trans (eQ.prodCongr (Equiv.refl d))
  have hcard_rest : N + Fintype.card RestIdx = M * N := by
    let eSplit : Fin N ⊕ RestIdx ≃ Fin (M * N) :=
      { toFun := Sum.elim (fun t => finProdFinEquiv (i₀, t)) Subtype.val
        invFun := fun p => if h : (finProdFinEquiv.symm p).1 = i₀ then Sum.inl (finProdFinEquiv.symm p).2
                           else Sum.inr ⟨p, h⟩
        left_inv := fun s => by
          cases s with
          | inl t => simp [Equiv.symm_apply_apply]
          | inr p => dsimp only; simp only [Sum.elim_inr, p.2, ↓reduceDIte]; rfl
        right_inv := fun p => by
          by_cases h : (finProdFinEquiv.symm p).1 = i₀
          · simp only [h, ↓reduceDIte, Sum.elim_inl]
            conv_rhs => rw [← finProdFinEquiv.apply_symm_apply p]
            congr 1; exact Prod.ext h.symm rfl
          · simp only [h, ↓reduceDIte, Sum.elim_inr] }
    have := Fintype.card_congr eSplit
    simpa [Fintype.card_sum, Fintype.card_fin] using this
  let ketPlusRest : Ket (RestIdx → Qubit) :=
    { vec := fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ Fintype.card RestIdx
      normalized' := by
        have h1 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) ^ Fintype.card RestIdx‖ ^ 2 = (1 / 2 : ℝ) ^ Fintype.card RestIdx := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm,
            pow_mul, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
        rw [Finset.sum_congr rfl fun _ _ => h1]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          show Fintype.card Qubit = 2 from rfl, nsmul_eq_mul, one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_inv_cancel₀ (by positivity) }
  let ρ_rest : MState d_rest := (MState.pure ketPlusRest) ⊗ᴹ ω
  let singleZRest : RestIdx → HermitianMat (RestIdx → Qubit) ℂ := fun p =>
    ⟨Matrix.diagonal (fun z => (WeakMeasurement.qubitSign (z p) : ℂ)), by
      show (Matrix.diagonal (fun z : RestIdx → Qubit => (WeakMeasurement.qubitSign (z p) : ℂ)))ᴴ = _
      ext a b; by_cases h : a = b
      · subst h; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]⟩
  let H_rest : HermitianMat d_rest ℂ :=
    ((1 : HermitianMat (RestIdx → Qubit) ℂ) ⊗ₖ F) +
    (u / Real.sqrt (N : ℝ)) • ∑ p : RestIdx, (singleZRest p) ⊗ₖ R_rep p.1
  let H_comm : HermitianMat (QubitVec N × d_rest) ℂ :=
    (1 : HermitianMat (QubitVec N) ℂ) ⊗ₖ H_rest
  let R_sub : Fin N → HermitianMat d_rest ℂ :=
    fun _ => (1 : HermitianMat (RestIdx → Qubit) ℂ) ⊗ₖ (tests i₀).R
  have hR_sub_norm : ∀ t : Fin N, ‖(R_sub t).mat‖ ≤ 1 / 2 := fun _ =>
    (l2_opNorm_kronecker_of_unitary (by simp) (tests i₀).R.mat).trans (hR_norm i₀)
  have hcomm : ∀ a : ℝ,
      (expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ)) * H_comm.mat =
        H_comm.mat * (expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ)) := fun a => by
    change (expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ)) * ((1 : Matrix (QubitVec N) (QubitVec N) ℂ) ⊗ₖ H_rest.mat) =
      ((1 : Matrix (QubitVec N) (QubitVec N) ℂ) ⊗ₖ H_rest.mat) * (expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  -- Apply `n_spin_subgaussian_mgf` Part 4!
  have hmgf4 := (n_spin_subgaussian_mgf hN ρ_rest u hu H_comm R_sub hR_sub_norm hcomm).2.2.2 x hx
  let H_split : HermitianMat (QubitVec N × d_rest) ℂ :=
    H_comm + (u / Real.sqrt (N : ℝ)) • ∑ t : Fin N, (pauliHerm (singleSpinPauli N t .Z)).kronecker (R_sub t)
  let ρ₀_split : MState (QubitVec N × d_rest) := (MState.pure (ketPlusN N)) ⊗ᴹ ρ_rest
  let U₁ : Matrix.unitaryGroup (QubitVec N × d_rest) ℂ := ⟨unitaryEvol H_split 1, unitaryEvol_unitary H_split 1⟩
  let ρ₁_spins : MState (QubitVec N) := (ρ₀_split.uConj U₁).traceRight
  -- Verify `H_split` matches `weakMeasH F R_rep (u / √N)` under `eHilb`!
  have hH_match : ∀ i j : QubitVec N × d_rest,
      H_split.mat i j = (weakMeasH F R_rep (u / Real.sqrt (N : ℝ))).mat (eHilb i) (eHilb j) := by
    intro ⟨qN₁, ⟨qR₁, x₁⟩⟩ ⟨qN₂, ⟨qR₂, x₂⟩⟩
    rw [weakMeasH_eq_sum]
    have hdiagZ : ∀ (t : Fin N),
        pauliMat (singleSpinPauli N t .Z) qN₁ qN₂ =
          if qN₁ = qN₂ then (WeakMeasurement.qubitSign (qN₁ t) : ℂ) else 0 := fun t => by
      simp only [pauliMat_apply, singleSpinPauli]
      by_cases heq : qN₁ = qN₂
      · subst heq; simp only [↓reduceIte]; rw [Finset.prod_eq_single t]
        · simp only [pauli1Mat]
          generalize hb : qN₁ t = b; fin_cases b <;> simp [Qubit.Z, WeakMeasurement.qubitSign]
        · intro r _ hrt; simp [hrt, pauli1Mat]
        · simp
      · simp only [heq, ↓reduceIte]
        have hex : ∃ r : Fin N, qN₁ r ≠ qN₂ r := by by_contra h; push Not at h; exact heq (funext h)
        rcases hex with ⟨r, hr⟩
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        by_cases hrt : r = t
        · subst hrt; simp only [pauli1Mat]
          generalize h1 : qN₁ r = b1 at hr; generalize h2 : qN₂ r = b2 at hr
          fin_cases b1 <;> fin_cases b2 <;> simp_all [Qubit.Z]
        · simp [hrt, pauli1Mat, hr]
    have hprobeZ : ∀ (p : Fin (M * N)),
        probeZ (M * N) p (eQ (qN₁, qR₁)) (eQ (qN₂, qR₂)) =
          if qN₁ = qN₂ ∧ qR₁ = qR₂ then (WeakMeasurement.qubitSign (eQ (qN₁, qR₁) p) : ℂ) else 0 := fun p => by
      rw [probeZ_apply]
      have hiff : eQ (qN₁, qR₁) = eQ (qN₂, qR₂) ↔ qN₁ = qN₂ ∧ qR₁ = qR₂ := by
        rw [eQ.injective.eq_iff, Prod.mk.injEq]
      simp [hiff]
    have hH_split_entry : H_split.mat (qN₁, (qR₁, x₁)) (qN₂, (qR₂, x₂)) =
        (if qN₁ = qN₂ then 1 else 0) *
          ((if qR₁ = qR₂ then 1 else 0) * F.mat x₁ x₂ +
            ((u / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ∑ p : RestIdx,
              (if qR₁ = qR₂ then (WeakMeasurement.qubitSign (qR₁ p) : ℂ) else 0) * (R_rep p.1).mat x₁ x₂) +
        ((u / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ∑ t : Fin N,
          pauliMat (singleSpinPauli N t .Z) qN₁ qN₂ * ((if qR₁ = qR₂ then 1 else 0) * (tests i₀).R.mat x₁ x₂) := by
      dsimp only [H_split, H_comm, H_rest, R_sub, pauliHerm]
      rw [HermitianMat.mat_add, HermitianMat.kronecker_mat, HermitianMat.mat_one,
        HermitianMat.mat_add, HermitianMat.kronecker_mat, HermitianMat.mat_one,
        HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
        HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Complex.real_smul]
      rfl
    have heH : ∀ qN qR x, eHilb (qN, (qR, x)) = (eQ (qN, qR), x) := fun _ _ _ => rfl
    rw [hH_split_entry, heH, heH]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, smul_eq_mul, hdiagZ, hprobeZ]
    have hiff : eQ (qN₁, qR₁) = eQ (qN₂, qR₂) ↔ qN₁ = qN₂ ∧ qR₁ = qR₂ := by
      rw [eQ.injective.eq_iff, Prod.mk.injEq]
    by_cases hq : qN₁ = qN₂ ∧ qR₁ = qR₂
    · rcases hq with ⟨rfl, rfl⟩
      simp only [↓reduceIte, one_mul, and_self]
      -- Split `∑ p : Fin (M * N)` into `(finProdFinEquiv.symm p).1 = i₀` and `≠ i₀`!
      have hsplit : ∑ p : Fin (M * N), ((u / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((WeakMeasurement.qubitSign (eQ (qN₁, qR₁) p) : ℂ) * (R_rep p).mat x₁ x₂) =
          ((u / Real.sqrt (N : ℝ) : ℝ) : ℂ) * (∑ p : RestIdx, (WeakMeasurement.qubitSign (qR₁ p) : ℂ) * (R_rep p.1).mat x₁ x₂) +
          ((u / Real.sqrt (N : ℝ) : ℝ) : ℂ) * (∑ t : Fin N, (WeakMeasurement.qubitSign (qN₁ t) : ℂ) * (tests i₀).R.mat x₁ x₂) := by
        rw [← Finset.mul_sum, ← mul_add]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (M * N) => (finProdFinEquiv.symm p).1 ≠ i₀)]
        congr 1
        · refine Finset.sum_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ : RestIdx))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun p _ => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
            (fun p hp => by
              have hne : (finProdFinEquiv.symm p).1 ≠ i₀ := (Finset.mem_filter.mp hp).2
              dsimp only [eQ, Equiv.coe_fn_mk]; simp only [hne, ↓reduceDIte])
        · refine Finset.sum_bij (fun p _ => (finProdFinEquiv.symm p).2)
            (fun _ _ => Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ heq => by
              have h1 : (finProdFinEquiv.symm p₁).1 = i₀ := not_not.mp (Finset.mem_filter.mp hp₁).2
              have h2 : (finProdFinEquiv.symm p₂).1 = i₀ := not_not.mp (Finset.mem_filter.mp hp₂).2
              exact finProdFinEquiv.symm.injective (Prod.ext (h1.trans h2.symm) heq))
            (fun t _ => ⟨finProdFinEquiv (i₀, t),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Equiv.symm_apply_apply]⟩,
              by simp [Equiv.symm_apply_apply]⟩)
            (fun p hp => by
              have h1 : (finProdFinEquiv.symm p).1 = i₀ := not_not.mp (Finset.mem_filter.mp hp).2
              dsimp only [eQ, Equiv.coe_fn_mk, R_rep, repTestsR]; simp only [h1, ↓reduceDIte])
      rw [hsplit]; ring
    · have hnot : ¬ (eQ (qN₁, qR₁) = eQ (qN₂, qR₂)) := fun hc => hq (hiff.mp hc)
      by_cases h1 : qN₁ = qN₂
      · have h2 : qR₁ ≠ qR₂ := fun hc => hq ⟨h1, hc⟩
        simp [h1, h2]
      · simp [h1, hnot]
  -- Initial state `ρ₀_split` matches `|+⟩^{⊗ MN} ⊗ ω` under `eHilb`!
  have hρ0_match : ∀ i j : QubitVec N × d_rest,
      ρ₀_split.m i j = ((MState.pure (ketPlusAll (M * N))) ⊗ᴹ ω).m (eHilb i) (eHilb j) := by
    intro ⟨qN₁, ⟨qR₁, x₁⟩⟩ ⟨qN₂, ⟨qR₂, x₂⟩⟩
    change ((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N * star (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N)) *
      ((((1 / Real.sqrt 2 : ℝ) : ℂ) ^ Fintype.card RestIdx *
        star (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ Fintype.card RestIdx)) * ω.m x₁ x₂)) =
      ((((1 / Real.sqrt 2 : ℝ) ^ (M * N) : ℝ) : ℂ) * star ((((1 / Real.sqrt 2 : ℝ) ^ (M * N) : ℝ) : ℂ))) * ω.m x₁ x₂
    have hpow : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ Fintype.card RestIdx =
        (((1 / Real.sqrt 2 : ℝ) ^ (M * N) : ℝ) : ℂ) := by
      rw [← pow_add, hcard_rest, Complex.ofReal_pow]
    have hstar : star (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N) * star (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ Fintype.card RestIdx) =
        star ((((1 / Real.sqrt 2 : ℝ) ^ (M * N) : ℝ) : ℂ)) := by
      rw [← star_mul', hpow]
    calc _ = (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ Fintype.card RestIdx) *
          (star (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N) * star (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ Fintype.card RestIdx)) * ω.m x₁ x₂ := by ring
      _ = _ := by rw [hpow, hstar]
  -- Evolved state `ρ₀_split.uConj U₁` matches `weakMeasState ... 1` under `eHilb`!
  have hρ1_match : ∀ i j : QubitVec N × d_rest,
      (ρ₀_split.uConj U₁).m i j = (weakMeasState F R_rep (u / Real.sqrt (N : ℝ)) ω 1).m (eHilb i) (eHilb j) := by
    intro i j
    change (unitaryEvol H_split 1 * ρ₀_split.m * (unitaryEvol H_split 1)ᴴ) i j =
      (unitaryEvol (weakMeasH F R_rep (u / Real.sqrt (N : ℝ))) 1 *
        ((MState.pure (ketPlusAll (M * N))) ⊗ᴹ ω).m *
        (unitaryEvol (weakMeasH F R_rep (u / Real.sqrt (N : ℝ))) 1)ᴴ) (eHilb i) (eHilb j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← Equiv.sum_comp eHilb]; refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · rw [← Equiv.sum_comp eHilb]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [unitaryEvol_reindex eHilb H_split _ hH_match 1 i l, hρ0_match l k]
    · rw [unitaryEvol_reindex eHilb H_split _ hH_match 1 j k]
  -- Marginal probability of `yN : QubitVec N` under `Q` equals `(spinYPOVM N).measure ρ₁_spins yN`!
  have hmarg : ∀ yN : QubitVec N,
      ∑ yR : RestIdx → Qubit, (Q (eQ (yN, yR)) : ℝ) = ((spinYPOVM N).measure ρ₁_spins yN : ℝ) := by
    intro yN
    have hL : ∀ yR : RestIdx → Qubit, (Q (eQ (yN, yR)) : ℝ) =
        ((weakMeasState F R_rep (u / Real.sqrt (N : ℝ)) ω 1).m *
          (projYAll (M * N) (eQ (yN, yR)) ⊗ₖ (1 : Matrix d d ℂ))).trace.re := fun yR => by
      dsimp only [Q]; rw [← probeYProb_eq_povm]; rfl
    simp_rw [hL, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    have hsum_proj : ∑ yR : RestIdx → Qubit, (projYAll (M * N) (eQ (yN, yR)) ⊗ₖ (1 : Matrix d d ℂ)) =
        Matrix.of fun a b =>
          let a' := eHilb.symm a; let b' := eHilb.symm b
          if a'.2 = b'.2 then (MState.pure (yEigenKetN N yN)).m a'.1 b'.1 else 0 := by
      ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
        projYAll]
      rw [← Finset.sum_mul]
      have hket1 : ∀ (b q : Qubit), ketY1 b q = (yEigenKet b).vec q := fun b q => by
        fin_cases b <;> fin_cases q <;> simp [ketY1, yEigenKet]
      have hproj1 : ∀ (q₁ q₂ b : Qubit), projY1 b q₁ q₂ = (MState.pure (yEigenKet b)).m q₁ q₂ := fun q₁ q₂ b => by
        change ketY1 b q₁ * star (ketY1 b q₂) = (yEigenKet b).vec q₁ * star ((yEigenKet b).vec q₂)
        rw [hket1, hket1]
      have hprod_split : ∀ yR : RestIdx → Qubit,
          ∏ p : Fin (M * N), projY1 (eQ (yN, yR) p) (z₁ p) (z₂ p) =
          (∏ t : Fin N, projY1 (yN t) (z₁ (finProdFinEquiv (i₀, t))) (z₂ (finProdFinEquiv (i₀, t)))) *
          (∏ p : RestIdx, projY1 (yR p) (z₁ p.1) (z₂ p.1)) := fun yR => by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun p : Fin (M * N) => (finProdFinEquiv.symm p).1 = i₀)]
        congr 1
        · refine Finset.prod_bij (fun p _ => (finProdFinEquiv.symm p).2)
            (fun _ _ => Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ heq => finProdFinEquiv.symm.injective
              (Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq))
            (fun t _ => ⟨finProdFinEquiv (i₀, t),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Equiv.symm_apply_apply]⟩,
              by simp [Equiv.symm_apply_apply]⟩)
            (fun p hp => by
              have h1 : (finProdFinEquiv.symm p).1 = i₀ := (Finset.mem_filter.mp hp).2
              have hp_eq : finProdFinEquiv (i₀, (finProdFinEquiv.symm p).2) = p := by
                conv_rhs => rw [← finProdFinEquiv.apply_symm_apply p]
                congr 1; exact Prod.ext h1.symm rfl
              dsimp only [eQ, Equiv.coe_fn_mk]
              simp only [h1, ↓reduceDIte, hp_eq])
        · refine Finset.prod_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ : RestIdx))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun p _ => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
            (fun p hp => by
              have hne : (finProdFinEquiv.symm p).1 ≠ i₀ := (Finset.mem_filter.mp hp).2
              dsimp only [eQ, Equiv.coe_fn_mk]
              simp only [hne, ↓reduceDIte])
      simp_rw [hprod_split, ← Finset.mul_sum]
      have hsumR : ∑ yR : RestIdx → Qubit, ∏ p : RestIdx, projY1 (yR p) (z₁ p.1) (z₂ p.1) =
          if (fun p : RestIdx => z₁ p.1) = (fun p : RestIdx => z₂ p.1) then 1 else 0 := by
        rw [← Fintype.prod_sum (fun (p : RestIdx) (b : Qubit) => projY1 b (z₁ p.1) (z₂ p.1))]
        have h1 : ∀ p : RestIdx, ∑ b : Qubit, projY1 b (z₁ p.1) (z₂ p.1) = if z₁ p.1 = z₂ p.1 then 1 else 0 := fun p => by
          rw [Fin.sum_univ_two]
          have := congrFun₂ projY1_sum (z₁ p.1) (z₂ p.1)
          simpa [Matrix.add_apply, Matrix.one_apply] using this
        simp_rw [h1]
        by_cases h : (fun p : RestIdx => z₁ p.1) = (fun p : RestIdx => z₂ p.1)
        · simp only [h, ↓reduceIte]
          exact Finset.prod_eq_one fun p _ => by simp only [congrFun h p, ↓reduceIte]
        · simp only [h, ↓reduceIte]
          have hex : ∃ p : RestIdx, z₁ p.1 ≠ z₂ p.1 := by by_contra ha; push Not at ha; exact h (funext ha)
          rcases hex with ⟨p, hp⟩
          exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp only [hp, ↓reduceIte])
      rw [hsumR]
      have hprodN : ∏ t : Fin N, projY1 (yN t) (z₁ (finProdFinEquiv (i₀, t))) (z₂ (finProdFinEquiv (i₀, t))) =
          (MState.pure (yEigenKetN N yN)).m (eHilb.symm (z₁, x₁)).1 (eHilb.symm (z₂, x₂)).1 := by
        simp_rw [hproj1]
        change ∏ t : Fin N, ((yEigenKet (yN t)).vec (z₁ (finProdFinEquiv (i₀, t))) *
            star ((yEigenKet (yN t)).vec (z₂ (finProdFinEquiv (i₀, t))))) =
          (∏ t : Fin N, (yEigenKet (yN t)).vec (z₁ (finProdFinEquiv (i₀, t)))) *
            star (∏ t : Fin N, (yEigenKet (yN t)).vec (z₂ (finProdFinEquiv (i₀, t))))
        rw [star_prod, Finset.prod_mul_distrib]
      rw [hprodN]
      have h2_iff : ((eHilb.symm (z₁, x₁)).2 = (eHilb.symm (z₂, x₂)).2) ↔
          ((fun p : RestIdx => z₁ p.1) = (fun p : RestIdx => z₂ p.1) ∧ x₁ = x₂) := by
        change ((fun p : RestIdx => z₁ p.1), x₁) = ((fun p : RestIdx => z₂ p.1), x₂) ↔ _
        exact iff_of_eq (Prod.mk.injEq _ _ _ _)
      by_cases h : (eHilb.symm (z₁, x₁)).2 = (eHilb.symm (z₂, x₂)).2
      · rcases h2_iff.mp h with ⟨hR, rfl⟩; simp [h, hR]
      · simp only [h, ↓reduceIte]
        by_cases hR : (fun p : RestIdx => z₁ p.1) = (fun p : RestIdx => z₂ p.1)
        · have hxne : x₁ ≠ x₂ := fun hx => h (h2_iff.mpr ⟨hR, hx⟩)
          simp [hR, hxne]
        · simp [hR]
    rw [hsum_proj]
    have htr_eq : ((weakMeasState F R_rep (u / Real.sqrt (N : ℝ)) ω 1).m *
        Matrix.of (fun a b => if (eHilb.symm a).2 = (eHilb.symm b).2 then
          (MState.pure (yEigenKetN N yN)).m (eHilb.symm a).1 (eHilb.symm b).1 else 0)).trace =
        (ρ₁_spins.m * (MState.pure (yEigenKetN N yN)).m).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      rw [← Equiv.sum_comp eHilb, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun qN₁ _ => ?_
      have hinner : ∀ dr : d_rest,
          ∑ b : QubitVec (M * N) × d,
            (weakMeasState F R_rep (u / Real.sqrt (N : ℝ)) ω 1).m (eHilb (qN₁, dr)) b *
              (if (eHilb.symm b).2 = dr then (MState.pure (yEigenKetN N yN)).m (eHilb.symm b).1 qN₁ else 0) =
          ∑ qN₂ : QubitVec N,
            (ρ₀_split.uConj U₁).m (qN₁, dr) (qN₂, dr) * (MState.pure (yEigenKetN N yN)).m qN₂ qN₁ := fun dr => by
        rw [← Equiv.sum_comp eHilb, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun qN₂ _ => ?_
        rw [Finset.sum_eq_single dr]
        · simp only [eHilb.symm_apply_apply, ↓reduceIte, hρ1_match]
        · intro dr' _ hne; simp [eHilb.symm_apply_apply, hne]
        · simp
      simp_rw [eHilb.symm_apply_apply, hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun qN₂ _ => ?_
      rw [← Finset.sum_mul]; rfl
    rw [htr_eq]
    change ((ρ₁_spins.m * (MState.pure (yEigenKetN N yN)).m).trace).re =
      ⟪((spinYPOVM N).mats yN), ρ₁_spins.M⟫
    rw [real_inner_comm]; rfl
  -- Now transfer `probEvent Q` to `probEvent ((spinYPOVM N).measure ρ₁_spins)` and apply `hmgf4`!
  have hev : probEvent Q (fun y => x ≤ |ySum y|) =
      probEvent ((spinYPOVM N).measure ρ₁_spins)
        (fun s => x ≤ |(∑ t : Fin N, InfoGain.qubitSign (s t)) / Real.sqrt (N : ℝ)|) := by
    rw [probEvent_eq_expect, probEvent_eq_expect]
    unfold probExpect
    rw [← Equiv.sum_comp eQ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun yN _ => ?_
    have hy_eq : ∀ yR : RestIdx → Qubit,
        ySum (eQ (yN, yR)) = (∑ t : Fin N, InfoGain.qubitSign (yN t)) / Real.sqrt (N : ℝ) := fun yR => by
      dsimp only [ySum]; congr 1; refine Finset.sum_congr rfl fun t _ => ?_
      simp only [eQ, Equiv.coe_fn_mk, Equiv.symm_apply_apply, ↓reduceDIte]; rfl
    simp_rw [hy_eq]
    by_cases hc : x ≤ |(∑ t : Fin N, InfoGain.qubitSign (yN t)) / Real.sqrt (N : ℝ)|
    · simp only [hc, ↓reduceIte, mul_one]; exact hmarg yN
    · simp only [hc, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [hev]; exact hmgf4

/-- Required batch multiplier `Λ` for `N`-parallel-probe `prop_feedback_rates` (`C_noise = max 12 C_noise0`,
    `C_β = 1/8`, `C_T = 1`, `C_hol = 0`). -/
def feedbackParLambda (C_noise0 : ℝ) : ℝ :=
  feedbackGeneralLambda (max 12 C_noise0) (1 / 8) 1 0

/-- **Concrete `N`-Parallel-Probe Protocol C.2 (`parallelProbeProtocol`)**:
    Step `0` uses the caller-provided initial readout `shotLaw0`; every step `j > 0` runs the
    genuine multi-probe weak measurement `weakMeasH ((-16 u_j² / γ) Q(ĉ_j)) R_rep (u_j / √N)`
    on `|+⟩^{⊗ M N} ⊗ ω` with `probeYPOVM (M * N) d`. -/
def parallelProbeProtocol {r g M N B : ℕ} {γ : ℝ} {d : Type} [Fintype d] [DecidableEq d]
    (hN : 0 < N)
    (tests : Fin M → QuantumTest d) (ω : MState d)
    (u : Fin (g * rotStep r γ + 1) → ℝ) (hu_pos : ∀ k, 0 < u k)
    (N0 : Fin M → ℕ) (hN0 : ∀ i, 0 < N0 i)
    (M_cell : ℕ → Fin M → ℕ) (hM_cell : ∀ k i, 0 < M_cell k i)
    (d0 : Fin M → ℝ) (hd0 : ∀ i, |d0 i| ≤ 2)
    (shotLaw0 : ProbDistribution (Fin (∑ i : Fin M, N0 i) → Bool)) :
    FeedbackProtocol r g M B γ where
  N_cnt := fun k i => if k = 0 then N0 i else N
  hN_cnt := fun k i => by split_ifs; exact hN0 i; exact hN
  M_cell := M_cell
  hM_cell := hM_cell
  u := u
  hu_pos := hu_pos
  d_mult := fun k i => if k.val = 0 then d0 i else 1
  hd_mult_pos := fun j hj i => by simp [hj.ne']
  hd_mult_bound := fun k i => by split_ifs; exact hd0 i; norm_num
  shotLaw := fun k y_past =>
    if hk : k.val = 0 then
      (show (∑ i : Fin M, N0 i) = ∑ i : Fin M, if k.val = 0 then N0 i else N from
        Finset.sum_congr rfl fun _ _ => by simp [hk]) ▸ shotLaw0
    else
      let y_ext : Fin (g * rotStep r γ + 1) → Fin M → ℝ :=
        fun j i => if hj : j.val < k.val then y_past ⟨j.val, hj⟩ i else 0
      let cHat := pathPred (rotp r g γ) y_ext k
      let F_k := feedbackFieldOp tests (u k) γ cHat
      let R_rep := repTestsR (N := N) tests
      let Q_q := (probeYPOVM (M * N) d).measure (weakMeasState F_k R_rep (u k / Real.sqrt (N : ℝ)) ω 1)
      let eShot : (Σ _i : Fin M, Fin N) ≃ Fin (∑ _i : Fin M, (if k.val = 0 then N0 _i else N)) :=
        Fintype.equivFinOfCardEq (by simp [hk, Fintype.card_sigma, Fintype.card_fin])
      let perm : Fin (∑ _i : Fin M, (if k.val = 0 then N0 _i else N)) ≃ Fin (M * N) :=
        eShot.symm.trans ((Equiv.sigmaEquivProd (Fin M) (Fin N)).trans finProdFinEquiv)
      probMap (fun y : QubitVec (M * N) => fun q => boolToQubit.symm (y (perm q))) Q_q

set_option maxHeartbeats 1200000 in
open scoped Matrix.Norms.L2Operator in
/-- **Proposition C.2 (Concrete `N`-Parallel-Probe Instantiation, `prop:feedback-rates` / `cor:full-path`,
    `sec_estimator.tex:185–286`):**
    Discharges EVERY hypothesis of `prop_feedback_rates_general` from `lem_conservation`,
    `weakMeasState_exp_val_data`, `replayState_exp_val`, `weakMeasState_n_spin_tail`,
    `mgf_of_subgaussian_tail`, and Option (i) of `lem_feedback_noise`! -/
theorem prop_feedback_rates
    {r g M N B : ℕ} {γ : ℝ} {d : Type} [Fintype d] [DecidableEq d]
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hN : 0 < N)
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) (v W : ℝ)
    (hv_min : ∀ τ : MState d, v ≤ totalVar tests τ)
    (hW_ge : totalVar tests ω + vecNormSq (fun i => (tests i).testMean ω) / (N : ℝ) ≤ W)
    (u : Fin (g * rotStep r γ + 1) → ℝ) (u_star : ℝ)
    (hu_pos : ∀ k, 0 < u k) (hu_le : ∀ k, u k ≤ u_star) (hu_mono : Monotone u)
    (hu_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → u j ≤ 2 * u k)
    (hu_last : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 → u j = u_star)
    (hu_star_sq : u_star ^ 2 ≤ γ / (9216 * (r : ℝ)))
    (N0 : Fin M → ℕ) (hN0 : ∀ i, 0 < N0 i)
    (M_cell : ℕ → Fin M → ℕ) (hM_cell : ∀ k i, 0 < M_cell k i)
    (hmesh : ∀ k : Fin (g * rotStep r γ + 1),
      ∑ i : Fin M, ((if k.val = 0 then N0 i else N : ℕ) : ℝ) / ((M_cell k.val i : ℝ) ^ 2) ≤ (u k) ^ 2 * W)
    (d0 : Fin M → ℝ) (hd0 : ∀ i, |d0 i| ≤ 2)
    (shotLaw0 : ProbDistribution (Fin (∑ i : Fin M, N0 i) → Bool))
    (C_noise0 Λ : ℝ) (hCnoise0 : 0 ≤ C_noise0)
    (hΛ_ge : feedbackParLambda C_noise0 ≤ Λ)
    (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    (hnoise0 :
      let P := parallelProbeProtocol (r := r) (g := g) (γ := γ) (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0
      ∃ d' : Fin (P.S_shot 0) → ℝ,
        ∑ q : Fin (P.S_shot 0), probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
          let μ := signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1)
          (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt 0 (P.shotCoord 0 q) : ℝ)) ≤
        C_noise0 * (u 0) ^ 2 * W) :
    let s := rotStep r γ
    let T := g * s
    let P := parallelProbeProtocol (r := r) (g := g) (γ := γ) (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0
    let b : Fin M → ℝ := fun i => (tests i).testMean ω
    let R_rep := repTestsR (N := N) tests
    let σ_step : ∀ j : Fin (T + 1), (Fin j.val → Fin M → ℝ) → MState d := fun j y_past =>
      if j.val = 0 then ω
      else
        let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
        replayState (feedbackFieldOp tests (u j) γ (pathPred (rotp r g γ) y_ext j)) R_rep (u j / Real.sqrt (N : ℝ)) ω
    let mBar : DepPrefix P.StepOut (T + 1) → Fin M → ℝ := fun h i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        P.piWeight j * (tests i).testMean (σ_step j (P.yPastOf h j))
    let β₀ : Fin M → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
      9 * ((g : ℝ) / (r : ℝ)) * (totalVar tests ω - v + γ * W) + 32 * vecNormSq β₀ ∧
    probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - b i)) ≤
      20 * ((g : ℝ) / (r : ℝ)) * (totalVar tests ω - v + γ * W) + 68 * vecNormSq β₀ ∧
    (∀ (i : Fin M) {θ : ℝ}, 0 ≤ θ →
      probEvent P.stepLaw (fun h => θ ≤ |P.hHat u_star h i - P.hBar h i|) ≤
        2 * Real.exp (-(B : ℝ) * (s : ℝ) * u_star ^ 2 * θ ^ 2 / (4 * subgaussianMGFConst))) := by
  intro s T P b R_rep σ_step mBar β₀
  have _ := hCnoise0
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hv_le : v ≤ totalVar tests ω := hv_min ω
  have hW_ge_Vω : totalVar tests ω ≤ W := by
    have hnn : 0 ≤ vecNormSq b / (N : ℝ) := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN_pos.le
    linarith
  have hW_nn : 0 ≤ W := le_trans (totalVar_nonneg tests ω) hW_ge_Vω
  have hv_le_W : v ≤ W := le_trans hv_le hW_ge_Vω
  have hR_rep_norm : ∀ p : Fin (M * N), ‖(R_rep p).mat‖ ≤ 1 / 2 := fun p => hR_norm (finProdFinEquiv.symm p).1
  have hu_star_le_quarter : u_star ≤ 1 / 4 := by
    have h1 : γ / (9216 * (r : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      nlinarith
    have hsq : u_star ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by linarith
    have hu_pos0 : 0 ≤ u_star := le_trans (hu_pos 0).le (hu_le 0)
    nlinarith [sq_nonneg (u_star - 1 / 4)]
  -- Helper: centered & uncentered second-moment bounds on any `σ : MState d`
  have hcentered_sum : ∀ σ : MState d,
      ∑ i : Fin M, σ.exp_val (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2) ≤
        totalVar tests σ + vecNormSq (fun i => (tests i).testMean σ - b i) := by
    intro σ
    unfold totalVar vecNormSq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : ((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2 =
        (tests i).R ^ 2 - (2 * b i) • (tests i).R + (b i ^ 2) • (1 : HermitianMat d ℂ) := by
      ext x y
      simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_add, HermitianMat.mat_sub,
        HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hsq, σ.exp_val_add, σ.exp_val_sub, σ.exp_val_smul, σ.exp_val_smul, σ.exp_val_one]
    have hDR := σ.exp_val_le_exp_val (tests i).test_D_ge_R_sq
    unfold QuantumTest.testVar QuantumTest.testMean
    nlinarith
  have huncentered_sum : ∀ σ : MState d,
      (∑ i : Fin M, σ.exp_val ((tests i).R ^ 2)) / (N : ℝ) ≤
        2 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i))) := by
    intro σ
    have h1 : ∑ i : Fin M, σ.exp_val ((tests i).R ^ 2) ≤
        totalVar tests σ + 2 * vecNormSq b + 2 * vecNormSq (fun i => (tests i).testMean σ - b i) := by
      unfold totalVar vecNormSq
      have hterm : ∀ i : Fin M, σ.exp_val ((tests i).R ^ 2) ≤
          (tests i).testVar σ + 2 * (b i) ^ 2 + 2 * ((tests i).testMean σ - b i) ^ 2 := fun i => by
        have hDR := σ.exp_val_le_exp_val (tests i).test_D_ge_R_sq
        unfold QuantumTest.testVar QuantumTest.testMean
        nlinarith [sq_nonneg (σ.exp_val (tests i).R - 2 * b i)]
      calc ∑ i : Fin M, σ.exp_val ((tests i).R ^ 2)
          ≤ ∑ i : Fin M, ((tests i).testVar σ + 2 * (b i) ^ 2 + 2 * ((tests i).testMean σ - b i) ^ 2) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hVσ_ge : v ≤ totalVar tests σ := hv_min σ
    have h1div := div_le_div_of_nonneg_right h1 hN_pos.le
    have hV_div : totalVar tests σ / (N : ℝ) ≤ totalVar tests σ :=
      div_le_self (totalVar_nonneg tests σ) hN1
    have hf_div : vecNormSq (fun i => (tests i).testMean σ - b i) / (N : ℝ) ≤
        vecNormSq (fun i => (tests i).testMean σ - b i) :=
      div_le_self (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN1
    have hv_le' : v ≤ totalVar tests ω := hv_min ω
    have hb_div : vecNormSq b / (N : ℝ) ≤ W - v := by linarith [hW_ge, hv_le']
    have hlin : (totalVar tests σ + 2 * vecNormSq b + 2 * vecNormSq (fun i => (tests i).testMean σ - b i)) / (N : ℝ) =
        totalVar tests σ / (N : ℝ) + 2 * (vecNormSq b / (N : ℝ)) +
          2 * (vecNormSq (fun i => (tests i).testMean σ - b i) / (N : ℝ)) := by ring
    linarith [totalVar_nonneg tests σ]
  -- Step-`j > 0` permutation helper connecting `P.shotLaw j` with `(probeYPOVM (M * N) d).measure`!
  have hshot_perm : ∀ (j : Fin (T + 1)), 0 < j.val →
      ∃ perm : Fin (P.S_shot j.val) ≃ Fin (M * N),
        (∀ q : Fin (P.S_shot j.val), (finProdFinEquiv.symm (perm q)).1 = P.shotCoord j.val q) ∧
        ∀ (y_past : Fin j.val → Fin M → ℝ),
          let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
          let F_j := feedbackFieldOp tests (u j) γ (pathPred (rotp r g γ) y_ext j)
          P.shotLaw j y_past =
            probMap (fun y : QubitVec (M * N) => fun q => boolToQubit.symm (y (perm q)))
              ((probeYPOVM (M * N) d).measure (weakMeasState F_j R_rep (u j / Real.sqrt (N : ℝ)) ω 1)) := by
    intro j hj
    have hjne : j.val ≠ 0 := hj.ne'
    let eShot : (Σ _i : Fin M, Fin N) ≃ Fin (P.S_shot j.val) :=
      Fintype.equivFinOfCardEq (by
        change Fintype.card (Σ _i : Fin M, Fin N) = ∑ _i : Fin M, (if j.val = 0 then N0 _i else N)
        simp [hjne, Fintype.card_sigma, Fintype.card_fin])
    let perm : Fin (P.S_shot j.val) ≃ Fin (M * N) :=
      eShot.symm.trans ((Equiv.sigmaEquivProd (Fin M) (Fin N)).trans finProdFinEquiv)
    refine ⟨perm, ?_, fun y_past => by
      dsimp only [P, parallelProbeProtocol]
      simp only [hjne, ↓reduceDIte]; rfl⟩
    intro q
    dsimp only [perm, FeedbackProtocol.shotCoord]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaEquivProd_apply]
    -- Show `((P.shotEquiv j.val).symm q).1 = (eShot.symm q).1`!
    -- Both `P.shotEquiv j.val` and `eShot` are `Fintype.equivFinOfCardEq` on `Σ i : Fin M, Fin (if j.val = 0 then N0 i else N)` vs `Σ i : Fin M, Fin N`!
    have heq_type : (fun i : Fin M => P.N_cnt j.val i) = (fun _ : Fin M => N) := funext fun i => by
      dsimp only [P, parallelProbeProtocol]; simp [hjne]
    have h1 : ∀ (f : Fin M → ℕ) (hf : f = fun _ => N) (q' : Fin (∑ i : Fin M, f i)),
        ((Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin] :
          Fintype.card (Σ i : Fin M, Fin (f i)) = ∑ i : Fin M, f i)).symm q').1 =
        ((Fintype.equivFinOfCardEq (by simp [hf, Fintype.card_sigma, Fintype.card_fin] :
          Fintype.card (Σ _i : Fin M, Fin N) = ∑ i : Fin M, f i)).symm q').1 := by
      intro f hf; subst hf; intro q'; rfl
    exact (h1 (fun i => P.N_cnt j.val i) heq_type q).symm
  -- Build Option (i) `StepReplayOption` for every step `j' : Fin T` (`j = j' + 1`)!
  let d_rep : Fin T → Type := fun _ => QubitVec (M * N) × d
  let σ₀_joint : MState (QubitVec (M * N) × d) := (MState.pure (ketPlusAll (M * N))) ⊗ᴹ ω
  let T_op_joint : Fin M → HermitianMat (QubitVec (M * N) × d) ℂ :=
    fun i => (1 : HermitianMat (QubitVec (M * N)) ℂ) ⊗ₖ ((tests i).R - b i • (1 : HermitianMat d ℂ))
  let opts : ∀ j' : Fin T, StepReplayOption (j'.val + 1) M (u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) γ (d_rep j') :=
    fun j' =>
      let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
      let H₀_j := weakMeasH ((-16 * (u j) ^ 2 / γ) • ∑ i : Fin M, (tests i).D) R_rep (u j / Real.sqrt (N : ℝ))
      let α_j : (Fin M → ℝ) → ℝ := fun cHat =>
        (32 * (u j) ^ 2 / γ) * (∑ i : Fin M, cHat i * b i) - (16 * (u j) ^ 2 / γ) * (∑ i : Fin M, (cHat i) ^ 2)
      StepReplayOption.field σ₀_joint H₀_j T_op_joint α_j
  -- Key Hamiltonian identity: `H₀_j + ∑_i ((32 u_j² / γ) ĉ_i) T_op_joint i + α_j(ĉ) I = weakMeasH (F_j ĉ) R_rep (u_j / √N)`!
  have hH_field_eq : ∀ (j' : Fin T) (cHat : Fin M → ℝ),
      let j : Fin (T + 1) := ⟨j'.val + 1, by omega⟩
      let H₀_j := weakMeasH ((-16 * (u j) ^ 2 / γ) • ∑ i : Fin M, (tests i).D) R_rep (u j / Real.sqrt (N : ℝ))
      let α_j : ℝ := (32 * (u j) ^ 2 / γ) * (∑ i : Fin M, cHat i * b i) - (16 * (u j) ^ 2 / γ) * (∑ i : Fin M, (cHat i) ^ 2)
      H₀_j + (∑ i : Fin M, ((32 * (u j) ^ 2 / γ) * cHat i) • T_op_joint i) + α_j • (1 : HermitianMat (QubitVec (M * N) × d) ℂ) =
        weakMeasH (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) := by
    intro j' cHat j H₀_j α_j
    apply Subtype.ext
    change (H₀_j + (∑ i : Fin M, ((32 * (u j) ^ 2 / γ) * cHat i) • T_op_joint i) +
      α_j • (1 : HermitianMat (QubitVec (M * N) × d) ℂ)).mat =
      (weakMeasH (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ))).mat
    rw [HermitianMat.mat_add, HermitianMat.mat_add, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
      HermitianMat.mat_one, weakMeasH_eq_sum, weakMeasH_eq_sum]
    ext ⟨z₁, x⟩ ⟨z₂, y⟩
    simp only [T_op_joint, feedbackFieldOp, lossOp, HermitianMat.kronecker_mat,
      HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
      HermitianMat.mat_one, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul]
    by_cases hz : z₁ = z₂
    · subst hz
      simp only [↓reduceIte, one_mul, Prod.mk.injEq, true_and]
      have hsum_combine :
          ((-16 * (u j) ^ 2 / γ : ℝ) : ℂ) * (∑ i : Fin M, (tests i).D.mat x y) +
          ∑ i : Fin M, (((32 * (u j) ^ 2 / γ) * cHat i : ℝ) : ℂ) * ((tests i).R.mat x y - (b i : ℂ) * (if x = y then 1 else 0)) +
          (α_j : ℂ) * (if x = y then 1 else 0) =
          ((-16 * (u j) ^ 2 / γ : ℝ) : ℂ) * ∑ i : Fin M,
            ((tests i).D.mat x y - ((2 * cHat i : ℝ) : ℂ) * (tests i).R.mat x y + ((cHat i ^ 2 : ℝ) : ℂ) * (if x = y then 1 else 0)) := by
        dsimp only [α_j]
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
          Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linear_combination hsum_combine
    · simp [hz, probeZ_apply]
  have hevolve_eq : ∀ (j' : Fin T) (cHat : Fin M → ℝ) (t : ℝ),
      let j : Fin (T + 1) := ⟨j'.val + 1, by omega⟩
      let H₀_j := weakMeasH ((-16 * (u j) ^ 2 / γ) • ∑ i : Fin M, (tests i).D) R_rep (u j / Real.sqrt (N : ℝ))
      let α_j : ℝ := (32 * (u j) ^ 2 / γ) * (∑ i : Fin M, cHat i * b i) - (16 * (u j) ^ 2 / γ) * (∑ i : Fin M, (cHat i) ^ 2)
      evolveState (H₀_j + (∑ i : Fin M, ((32 * (u j) ^ 2 / γ) * cHat i) • T_op_joint i) + α_j • (1 : HermitianMat _ ℂ)) t σ₀_joint =
        weakMeasState (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω t := by
    intro j' cHat t j H₀_j α_j
    rw [hH_field_eq j' cHat]
    apply MState.ext_m
    rw [evolveState_mat, weakMeasState, mstateConj_m]
  -- Discharge `prop_feedback_rates_general`!
  exact prop_feedback_rates_general hg hgr hγ0 hγ1 P u u_star hu_le hu_last hu_pos (fun _ => le_rfl)
    hu_mono hu_step b (totalVar tests ω) v W hv_le hW_nn
    (max 12 C_noise0) (1 / 8) 1 0 subgaussianMGFConst Λ
    (le_trans (by norm_num) (le_max_left _ _)) (by norm_num) (by norm_num) le_rfl (Real.exp_pos 23)
    (by convert hu_star_sq using 2; ring)
    hΛ_ge hB
    (fun j y_past i => (tests i).testMean (σ_step j y_past))
    (fun y_past => by funext i; dsimp only [σ_step]; simp [b])
    (fun j y_past => totalVar tests (σ_step j y_past))
    (fun j _ y_past => hv_min _)
    -- (1) `hΔ_bound`: `Δ_j ≤ γ (W + e_j) / 8` from `lem_conservation_field`!
    (fun j hj y_past => by
      dsimp only [σ_step]; simp only [hj.ne', ↓reduceIte]
      set y_ext : Fin (T + 1) → Fin M → ℝ := fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
      set cHat := pathPred (rotp r g γ) y_ext j
      set F_j := feedbackFieldOp tests (u j) γ cHat
      set σ := replayState F_j R_rep (u j / Real.sqrt (N : ℝ)) ω
      have hfield := lem_conservation_field F_j R_rep (u j / Real.sqrt (N : ℝ)) ω
      have hF_exp : σ.exp_val F_j - ω.exp_val F_j = (-16 * (u j) ^ 2 / γ) * (lossVal tests σ cHat - lossVal tests ω cHat) := by
        simp only [F_j, feedbackFieldOp, lossVal, MState.exp_val_smul]; ring
      rw [hF_exp, abs_mul] at hfield
      have hcoef : |-16 * (u j) ^ 2 / γ| = 16 * (u j) ^ 2 / γ := by
        rw [show -16 * (u j) ^ 2 / γ = -(16 * (u j) ^ 2 / γ) by ring, abs_neg,
          abs_of_pos (by have := hu_pos j; positivity)]
      rw [hcoef] at hfield
      have hvar_sum : ∑ p : Fin (M * N), (σ.exp_val ((R_rep p) ^ 2) - (σ.exp_val (R_rep p)) ^ 2) ≤ (N : ℝ) * totalVar tests σ := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        unfold totalVar; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hinner : ∀ t : Fin N, σ.exp_val ((R_rep (finProdFinEquiv (i, t))) ^ 2) -
            (σ.exp_val (R_rep (finProdFinEquiv (i, t)))) ^ 2 ≤ (tests i).testVar σ := fun t => by
          dsimp only [R_rep, repTestsR]; rw [Equiv.symm_apply_apply]
          have hDR := σ.exp_val_le_exp_val (tests i).test_D_ge_R_sq
          unfold QuantumTest.testVar QuantumTest.testMean; linarith
        calc ∑ t : Fin N, (σ.exp_val ((R_rep (finProdFinEquiv (i, t))) ^ 2) -
                (σ.exp_val (R_rep (finProdFinEquiv (i, t)))) ^ 2)
            ≤ ∑ _t : Fin N, (tests i).testVar σ := Finset.sum_le_sum fun t _ => hinner t
          _ = (N : ℝ) * (tests i).testVar σ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hΔ_abs : |lossVal tests σ cHat - lossVal tests ω cHat| ≤ (γ / 16) * totalVar tests σ := by
        have h1 : (16 * (u j) ^ 2 / γ) * |lossVal tests σ cHat - lossVal tests ω cHat| ≤ (u j) ^ 2 * totalVar tests σ := by
          calc (16 * (u j) ^ 2 / γ) * |lossVal tests σ cHat - lossVal tests ω cHat|
              ≤ (u j / Real.sqrt (N : ℝ)) ^ 2 * ((N : ℝ) * totalVar tests σ) :=
                hfield.trans (mul_le_mul_of_nonneg_left hvar_sum (sq_nonneg _))
            _ = (u j) ^ 2 * totalVar tests σ := by
                rw [div_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ γ / (16 * (u j) ^ 2) by have := hu_pos j; positivity)
        have hL : γ / (16 * (u j) ^ 2) * (16 * (u j) ^ 2 / γ * |lossVal tests σ cHat - lossVal tests ω cHat|) =
            |lossVal tests σ cHat - lossVal tests ω cHat| := by have := hu_pos j; field_simp [this.ne', hγ0.ne']
        have hR : γ / (16 * (u j) ^ 2) * ((u j) ^ 2 * totalVar tests σ) = (γ / 16) * totalVar tests σ := by
          have := hu_pos j; field_simp [this.ne', hγ0.ne']
        linarith
      rw [loss_bias_variance, loss_bias_variance] at hΔ_abs
      have hΔ_le : (totalVar tests σ + ∑ i : Fin M, ((tests i).testMean σ - cHat i) ^ 2) -
          (totalVar tests ω + ∑ i : Fin M, (b i - cHat i) ^ 2) ≤ (γ / 16) * totalVar tests σ :=
        (le_abs_self _).trans hΔ_abs
      have hV_le_We : totalVar tests σ ≤ W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i)) := by
        have hfn : 0 ≤ vecNormSq (fun i => (tests i).testMean σ - b i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      nlinarith [totalVar_nonneg tests σ, hγ0])
    -- (2) `hβ_bound`: `E[‖β_j‖²] ≤ (1/8) u_j⁴ E_j` from `lem_conservation_readout_bias`!
    (fun j hj => by
      obtain ⟨perm, hperm_coord, hperm_law⟩ := hshot_perm j hj
      have hpt : ∀ h : DepPrefix P.StepOut (T + 1),
          vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - (tests i).testMean (σ_step j (P.yPastOf h j))) ≤
            (1 / 8 : ℝ) * (u j) ^ 4 * (W + (totalVar tests (σ_step j (P.yPastOf h j)) - v +
              vecNormSq (fun i => (tests i).testMean (σ_step j (P.yPastOf h j)) - b i))) := by
        intro h
        set y_past := P.yPastOf h j
        set y_ext : Fin (T + 1) → Fin M → ℝ := fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
        set F_j := feedbackFieldOp tests (u j) γ (pathPred (rotp r g γ) y_ext j)
        set σ := replayState F_j R_rep (u j / Real.sqrt (N : ℝ)) ω
        have hσ_eq : σ_step j y_past = σ := by dsimp only [σ_step]; simp [hj.ne', σ, F_j, y_ext]
        rw [hσ_eq]
        have hβ_i : ∀ i : Fin M, |P.hVal j y_past i - (tests i).testMean σ| ≤
            ((u j) ^ 2 / (2 * (N : ℝ))) * σ.exp_val ((tests i).R ^ 2) := by
          intro i
          have hNi : P.N_cnt j.val i = N := by dsimp only [P, parallelProbeProtocol]; simp [hj.ne']
          have hdi : P.d_mult j i = 1 := P.hd_mult_pos j hj i
          have hh_eq : P.hVal j y_past i = (1 / (N : ℝ)) * ∑ t : Fin N,
              probeYMean F_j R_rep (u j / Real.sqrt (N : ℝ)) ω (finProdFinEquiv (i, t)) /
                (2 * (u j / Real.sqrt (N : ℝ))) := by
            unfold FeedbackProtocol.hVal
            rw [hdi, hperm_law y_past, probExpect_map]
            have hsign : ∀ y : QubitVec (M * N),
                P.shotSignSum j.val (fun q => boolToQubit.symm (y (perm q))) i =
                (1 / Real.sqrt (N : ℝ)) * ∑ t : Fin N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t))) := fun y => by
              unfold FeedbackProtocol.shotSignSum; rw [hNi]; congr 1
              refine Finset.sum_bij (fun q _ => (finProdFinEquiv.symm (perm q)).2)
                (fun _ _ => Finset.mem_univ _)
                (fun q₁ hq₁ q₂ hq₂ heq => perm.injective (finProdFinEquiv.symm.injective
                  (Prod.ext ((hperm_coord q₁).trans ((Finset.mem_filter.mp hq₁).2.trans
                    ((Finset.mem_filter.mp hq₂).2.symm.trans (hperm_coord q₂).symm))) heq)))
                (fun t _ => ⟨perm.symm (finProdFinEquiv (i, t)),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    rw [← hperm_coord, perm.apply_symm_apply, Equiv.symm_apply_apply]⟩,
                  by simp [perm.apply_symm_apply, Equiv.symm_apply_apply]⟩)
                (fun q hq => by
                  rw [signVal_boolToQubit_symm]
                  have h1 : (finProdFinEquiv.symm (perm q)).1 = i := (hperm_coord q).trans (Finset.mem_filter.mp hq).2
                  have hp_eq : finProdFinEquiv (i, (finProdFinEquiv.symm (perm q)).2) = perm q := by
                    conv_rhs => rw [← finProdFinEquiv.apply_symm_apply (perm q)]
                    congr 1; exact Prod.ext h1.symm rfl
                  rw [hp_eq])
            simp_rw [hsign, probExpect_smul]
            have hsum_E : probExpect ((probeYPOVM (M * N) d).measure (weakMeasState F_j R_rep (u j / Real.sqrt (N : ℝ)) ω 1))
                  (fun y => ∑ t : Fin N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t)))) =
                ∑ t : Fin N, probeYMean F_j R_rep (u j / Real.sqrt (N : ℝ)) ω (finProdFinEquiv (i, t)) := by
              unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [probeYMean_eq_sum]
              refine Finset.sum_congr rfl fun y _ => by rw [probeYProb_eq_povm]; ring
            rw [hsum_E, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            have huj := (hu_pos j).ne'
            have hPu : P.u j = u j := rfl
            have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
            rw [hPu]; field_simp [huj, hsqrtN_pos.ne', hN_pos.ne']; rw [hsqN]; ring
          rw [hh_eq]
          have hm_avg : (tests i).testMean σ = (1 / (N : ℝ)) * ∑ _t : Fin N, (tests i).testMean σ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
          rw [hm_avg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
          have htri := Finset.abs_sum_le_sum_abs (fun t : Fin N =>
            probeYMean F_j R_rep (u j / Real.sqrt (N : ℝ)) ω (finProdFinEquiv (i, t)) /
              (2 * (u j / Real.sqrt (N : ℝ))) - (tests i).testMean σ) Finset.univ
          have hterm : ∀ t : Fin N,
              |probeYMean F_j R_rep (u j / Real.sqrt (N : ℝ)) ω (finProdFinEquiv (i, t)) /
                (2 * (u j / Real.sqrt (N : ℝ))) - (tests i).testMean σ| ≤
              ((u j) ^ 2 / (2 * (N : ℝ))) * σ.exp_val ((tests i).R ^ 2) := fun t => by
            have hbias := lem_conservation_readout_bias F_j R_rep (div_pos (hu_pos j) hsqrtN_pos) ω
              (finProdFinEquiv (i, t)) (hR_rep_norm _)
            dsimp only [R_rep, repTestsR] at hbias
            rw [Equiv.symm_apply_apply] at hbias
            have hsq : (u j / Real.sqrt (N : ℝ)) ^ 2 / 2 = (u j) ^ 2 / (2 * (N : ℝ)) := by
              rw [div_pow, Real.sq_sqrt hN_pos.le]; ring
            simpa only [hsq, QuantumTest.testMean] using hbias
          calc (1 / (N : ℝ)) * |∑ t : Fin N, _|
              ≤ (1 / (N : ℝ)) * ∑ t : Fin N, ((u j) ^ 2 / (2 * (N : ℝ))) * σ.exp_val ((tests i).R ^ 2) :=
                mul_le_mul_of_nonneg_left (htri.trans (Finset.sum_le_sum fun t _ => hterm t)) (by positivity)
            _ = ((u j) ^ 2 / (2 * (N : ℝ))) * σ.exp_val ((tests i).R ^ 2) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
        -- Square and sum `hβ_i` using `q_i ≤ 1/4` and `huncentered_sum`!
        unfold vecNormSq
        have hsq_i : ∀ i : Fin M, (P.hVal j y_past i - (tests i).testMean σ) ^ 2 ≤
            ((u j) ^ 4 / (16 * (N : ℝ))) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ)) := fun i => by
          have hqi := exp_val_sq_bounds σ (tests i).R
          have hqi_le : σ.exp_val ((tests i).R ^ 2) ≤ 1 / 4 := hqi.2.trans (by
            have := hR_norm i; nlinarith [norm_nonneg (tests i).R.mat])
          have h1 := sq_le_sq.mpr ((hβ_i i).trans (le_abs_self _))
          have h2 : (((u j) ^ 2 / (2 * (N : ℝ))) * σ.exp_val ((tests i).R ^ 2)) ^ 2 =
              ((u j) ^ 4 / (4 * (N : ℝ))) * (σ.exp_val ((tests i).R ^ 2) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ))) := by
            field_simp [hN_pos.ne']; ring
          have h3 : σ.exp_val ((tests i).R ^ 2) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ)) ≤
              (1 / 4 : ℝ) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hqi_le (div_nonneg hqi.1 hN_pos.le)
          have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (u j) ^ 4 / (4 * (N : ℝ)) by positivity)
          have h5 : ((u j) ^ 4 / (4 * (N : ℝ))) * ((1 / 4 : ℝ) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ))) =
              ((u j) ^ 4 / (16 * (N : ℝ))) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ)) := by ring
          linarith
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        calc ∑ i : Fin M, (P.hVal j y_past i - (tests i).testMean σ) ^ 2
            ≤ ∑ i : Fin M, ((u j) ^ 4 / (16 * (N : ℝ))) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ)) :=
              Finset.sum_le_sum fun i _ => hsq_i i
          _ = ((u j) ^ 4 / (16 * (N : ℝ))) * ((∑ i : Fin M, σ.exp_val ((tests i).R ^ 2)) / (N : ℝ)) := by
              rw [← Finset.mul_sum, Finset.sum_div]
          _ ≤ ((u j) ^ 4 / 16) * (2 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i)))) := by
              have hdiv16 : (u j) ^ 4 / (16 * (N : ℝ)) ≤ (u j) ^ 4 / 16 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]; nlinarith [pow_nonneg (hu_pos j).le 4]
              exact mul_le_mul hdiv16 (huncentered_sum σ)
                (div_nonneg (Finset.sum_nonneg fun i _ => (exp_val_sq_bounds σ (tests i).R).1) hN_pos.le) (by positivity)
          _ = (1 / 8 : ℝ) * (u j) ^ 4 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i))) := by ring
      calc probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - (tests i).testMean (σ_step j (P.yPastOf h j))))
          ≤ probExpect P.stepLaw (fun h => (1 / 8 : ℝ) * (u j) ^ 4 * (W + (totalVar tests (σ_step j (P.yPastOf h j)) - v +
              vecNormSq (fun i => (tests i).testMean (σ_step j (P.yPastOf h j)) - b i)))) :=
            probExpect_mono P.stepLaw hpt
        _ = (1 / 8 : ℝ) * (u j) ^ 4 * (W + probExpect P.stepLaw (fun h =>
              totalVar tests (σ_step j (P.yPastOf h j)) - v +
                vecNormSq (fun i => (tests i).testMean (σ_step j (P.yPastOf h j)) - b i))) := by
            rw [probExpect_smul, probExpect_add, probExpect_const])
    -- (3) `hnoise_cond`: step `0` from `hnoise0`, steps `k > 0` from `lem_conservation_cond_spin`!
    (fun k => by
      by_cases hk0 : k.val = 0
      · have hk : k = 0 := Fin.ext hk0
        subst hk; simp only [Fin.val_zero, ↓reduceIte]
        obtain ⟨d', hd'⟩ := hnoise0
        refine ⟨d', ?_⟩
        have hconst : ∀ h : DepPrefix P.StepOut (T + 1),
            P.yPastOf h 0 = fun j => Fin.elim0 j := fun _ => funext fun j => Fin.elim0 j
        simp_rw [hconst, probExpect_const]
        exact hd'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 12 C_noise0) (sq_nonneg _)) hW_nn)
      · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
        simp only [hk0, ↓reduceIte]
        obtain ⟨perm, hperm_coord, hperm_law⟩ := hshot_perm k hkpos
        refine ⟨fun q => Real.sin (2 * (u k / Real.sqrt (N : ℝ)) * b (P.shotCoord k.val q)), ?_⟩
        have hpt : ∀ h : DepPrefix P.StepOut (T + 1),
            let Q := P.shotLaw k (P.yPastOf h k)
            ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
              let μ := signFullMean Q q (fun r' => y r'.1)
              (μ - Real.sin (2 * (u k / Real.sqrt (N : ℝ)) * b (P.shotCoord k.val q))) ^ 2 +
                μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ)) ≤
            max 12 C_noise0 * (u k) ^ 2 * (W + (totalVar tests (σ_step k (P.yPastOf h k)) - v +
              vecNormSq (fun i => (tests i).testMean (σ_step k (P.yPastOf h k)) - b i))) := by
          intro h Q
          set y_past := P.yPastOf h k
          set y_ext : Fin (T + 1) → Fin M → ℝ := fun j i => if hj : j.val < k.val then y_past ⟨j.val, hj⟩ i else 0
          set F_k := feedbackFieldOp tests (u k) γ (pathPred (rotp r g γ) y_ext k)
          set σ := replayState F_k R_rep (u k / Real.sqrt (N : ℝ)) ω
          have hσ_eq : σ_step k y_past = σ := by dsimp only [σ_step]; simp [hk0, σ, F_k, y_ext]
          rw [hσ_eq]
          -- Relate `probExpect Q ((signFullMean Q q - c)^2)` to `lem_conservation_cond_spin` at `perm q`!
          have hcond_eq : ∀ (q : Fin (P.S_shot k.val)) (c : ℝ),
              probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2) =
              ∑ y_rest : {p : Fin (M * N) // p ≠ perm q} → Qubit,
                probeYOtherProb F_k R_rep (u k / Real.sqrt (N : ℝ)) ω (perm q) y_rest *
                  (probeYCondMean F_k R_rep (u k / Real.sqrt (N : ℝ)) ω (perm q) y_rest - c) ^ 2 := by
            intro q c
            dsimp only [Q]; rw [hperm_law y_past, probExpect_map]
            let Q_q := (probeYPOVM (M * N) d).measure (weakMeasState F_k R_rep (u k / Real.sqrt (N : ℝ)) ω 1)
            let p0_idx := perm q
            let eRest : {r' : Fin (P.S_shot k.val) // r' ≠ q} ≃ {p : Fin (M * N) // p ≠ p0_idx} :=
              { toFun := fun r' => ⟨perm r'.1, fun hc => r'.2 (perm.injective hc)⟩
                invFun := fun p => ⟨perm.symm p.1, fun hc => p.2 ((perm.apply_symm_apply p.1).symm.trans (congrArg perm hc))⟩
                left_inv := fun ⟨r', _⟩ => Subtype.ext (perm.symm_apply_apply r')
                right_inv := fun ⟨p, _⟩ => Subtype.ext (perm.apply_symm_apply p) }
            let eY : Qubit × ({p : Fin (M * N) // p ≠ p0_idx} → Qubit) ≃ QubitVec (M * N) :=
              { toFun := fun qr => insertBit p0_idx qr.1 qr.2
                invFun := fun y => (y p0_idx, fun p => y p.1)
                left_inv := fun ⟨b₀, yr⟩ => Prod.ext (by simp [insertBit]) (funext fun ⟨p, hp⟩ => by simp [insertBit, hp])
                right_inv := fun y => funext fun p => by
                  by_cases hp : p = p0_idx
                  · subst hp; simp [insertBit]
                  · simp [insertBit, hp] }
            -- Show `probMap` by bijection evaluates to `Q_q (y_mapped)`!
            let phi : QubitVec (M * N) ≃ (Fin (P.S_shot k.val) → Bool) :=
              { toFun := fun y q' => boolToQubit.symm (y (perm q'))
                invFun := fun s p => boolToQubit (s (perm.symm p))
                left_inv := fun y => funext fun p => by simp [perm.apply_symm_apply]
                right_inv := fun s => funext fun q' => by simp [perm.symm_apply_apply] }
            have hmap_val : ∀ s : Fin (P.S_shot k.val) → Bool,
                (probMap phi Q_q s : ℝ) = (Q_q (phi.symm s) : ℝ) := fun s => by
              rw [probMap_apply, Finset.sum_eq_single (phi.symm s)]
              · intro y hy hne; exfalso; apply hne; exact phi.injective ((Finset.mem_filter.mp hy).2.trans (phi.apply_symm_apply s).symm)
              · intro hnot; exfalso; apply hnot; simp
            have hsfm_eq : ∀ y_rest : {p : Fin (M * N) // p ≠ p0_idx} → Qubit,
                signFullMean (probMap phi Q_q) q (fun r' => phi (insertBit p0_idx 0 y_rest) r'.1) =
                  probeYCondMean F_k R_rep (u k / Real.sqrt (N : ℝ)) ω p0_idx y_rest ∧
                signFullMean (probMap phi Q_q) q (fun r' => phi (insertBit p0_idx 1 y_rest) r'.1) =
                  probeYCondMean F_k R_rep (u k / Real.sqrt (N : ℝ)) ω p0_idx y_rest := by
              intro y_rest
              have hinv_b : ∀ (b₀ : Qubit) (b_bool : Bool),
                  phi.symm (fun j => if h : j = q then b_bool else phi (insertBit p0_idx b₀ y_rest) j) =
                    insertBit p0_idx (boolToQubit b_bool) y_rest := fun b₀ b_bool => by
                funext p; dsimp only [phi, Equiv.coe_fn_symm_mk, insertBit]
                by_cases hp : p = p0_idx
                · subst hp; simp [p0_idx, perm.symm_apply_apply]
                · have hne : perm.symm p ≠ q := fun hc => hp ((perm.apply_symm_apply p).symm.trans (congrArg perm hc))
                  simp [hne, hp, perm.apply_symm_apply, insertBit]
              have h1 : ∀ b₀ : Qubit,
                  signFullMean (probMap phi Q_q) q (fun r' => phi (insertBit p0_idx b₀ y_rest) r'.1) =
                    probeYCondMean F_k R_rep (u k / Real.sqrt (N : ℝ)) ω p0_idx y_rest := fun b₀ => by
                unfold signFullMean probeYCondMean probeYOtherProb
                simp_rw [hmap_val, hinv_b, probeYProb_eq_povm]
                have hT : boolToQubit true = (0 : Qubit) := rfl
                have hF : boolToQubit false = (1 : Qubit) := rfl
                rw [hT, hF, add_comm]
              exact ⟨h1 0, h1 1⟩
            unfold probExpect
            rw [← Equiv.sum_comp eY, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun y_rest _ => ?_
            rw [Fin.sum_univ_two]
            have hsf := hsfm_eq y_rest
            change (Q_q (insertBit p0_idx 0 y_rest) : ℝ) * (signFullMean (probMap phi Q_q) q (fun r' => phi (insertBit p0_idx 0 y_rest) r'.1) - c) ^ 2 +
                (Q_q (insertBit p0_idx 1 y_rest) : ℝ) * (signFullMean (probMap phi Q_q) q (fun r' => phi (insertBit p0_idx 1 y_rest) r'.1) - c) ^ 2 = _
            rw [hsf.1, hsf.2, ← add_mul]
            unfold probeYOtherProb; simp_rw [probeYProb_eq_povm]; rfl
          -- Bound each slot `q` via `lem_conservation_cond_spin` at center `b` and center `0`!
          have hslot : ∀ q : Fin (P.S_shot k.val),
              probExpect Q (fun y =>
                let μ := signFullMean Q q (fun r' => y r'.1)
                (μ - Real.sin (2 * (u k / Real.sqrt (N : ℝ)) * b (P.shotCoord k.val q))) ^ 2 +
                  μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ)) ≤
              4 * ((u k) ^ 2 / (N : ℝ)) * σ.exp_val (((tests (P.shotCoord k.val q)).R - b (P.shotCoord k.val q) • 1) ^ 2) +
              4 * ((u k) ^ 2 / (N : ℝ) ^ 2) * σ.exp_val ((tests (P.shotCoord k.val q)).R ^ 2) := by
            intro q
            have hNq : P.N_cnt k.val (P.shotCoord k.val q) = N := by dsimp only [P, parallelProbeProtocol]; simp [hk0]
            rw [hNq, probExpect_add]
            have h1 := lem_conservation_cond_spin F_k R_rep (div_nonneg (hu_pos k).le hsqrtN_pos.le) ω
              (fun p => b (finProdFinEquiv.symm p).1) (perm q)
            have h2 := lem_conservation_cond_spin F_k R_rep (div_nonneg (hu_pos k).le hsqrtN_pos.le) ω
              (fun _ => (0 : ℝ)) (perm q)
            dsimp only [R_rep, repTestsR] at h1 h2
            rw [hperm_coord q] at h1 h2
            simp only [mul_zero, Real.sin_zero, sub_zero, zero_smul] at h2
            rw [hcond_eq q (Real.sin (2 * (u k / Real.sqrt (N : ℝ)) * b (P.shotCoord k.val q)))]
            have hdiv_rew : probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (N : ℝ)) =
                (N : ℝ)⁻¹ * probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - 0) ^ 2) := by
              rw [← probExpect_smul]; congr 1; funext y; ring
            rw [hdiv_rew, hcond_eq q 0]
            have hsqN : (u k / Real.sqrt (N : ℝ)) ^ 2 = (u k) ^ 2 / (N : ℝ) := by
              rw [div_pow, Real.sq_sqrt hN_pos.le]
            rw [hsqN] at h1 h2
            have h2' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hN_pos.le)
            have h2_simp : (N : ℝ)⁻¹ * (4 * ((u k) ^ 2 / (N : ℝ)) * σ.exp_val ((tests (P.shotCoord k.val q)).R ^ 2)) =
                4 * ((u k) ^ 2 / (N : ℝ) ^ 2) * σ.exp_val ((tests (P.shotCoord k.val q)).R ^ 2) := by ring
            have hsub0 : ∀ x : ℝ, (x - 0) ^ 2 = x ^ 2 := fun x => by ring
            simp_rw [hsub0] at h2' ⊢
            linarith
          -- Sum `hslot` over `q : Fin (P.S_shot k.val)` (each `i` appears `N` times!)
          have hsum_q : ∑ q : Fin (P.S_shot k.val),
                (4 * ((u k) ^ 2 / (N : ℝ)) * σ.exp_val (((tests (P.shotCoord k.val q)).R - b (P.shotCoord k.val q) • 1) ^ 2) +
                 4 * ((u k) ^ 2 / (N : ℝ) ^ 2) * σ.exp_val ((tests (P.shotCoord k.val q)).R ^ 2)) =
              4 * (u k) ^ 2 * (∑ i : Fin M, σ.exp_val (((tests i).R - b i • 1) ^ 2)) +
              4 * (u k) ^ 2 * ((∑ i : Fin M, σ.exp_val ((tests i).R ^ 2)) / (N : ℝ)) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := P.shotCoord k.val) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hcard : (Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i)).card = N := by
              rw [P.card_filter_shotCoord]; dsimp only [P, parallelProbeProtocol]; simp [hk0]
            have hcongr : ∀ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
                4 * ((u k) ^ 2 / (N : ℝ)) * σ.exp_val (((tests (P.shotCoord k.val q)).R - b (P.shotCoord k.val q) • 1) ^ 2) +
                  4 * ((u k) ^ 2 / (N : ℝ) ^ 2) * σ.exp_val ((tests (P.shotCoord k.val q)).R ^ 2) =
                4 * ((u k) ^ 2 / (N : ℝ)) * σ.exp_val (((tests i).R - b i • 1) ^ 2) +
                  4 * ((u k) ^ 2 / (N : ℝ) ^ 2) * σ.exp_val ((tests i).R ^ 2) := fun q hq => by
              rw [(Finset.mem_filter.mp hq).2]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
            field_simp [hN_pos.ne']
          have hE_nn' : 0 ≤ W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i)) := by
            have hfn : 0 ≤ vecNormSq (fun i => (tests i).testMean σ - b i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
            linarith [hW_nn, hv_min σ, hfn]
          have h12 : (12 : ℝ) ≤ max 12 C_noise0 := le_max_left _ _
          have hcent := hcentered_sum σ
          have huncent := huncentered_sum σ
          calc ∑ q : Fin (P.S_shot k.val), probExpect Q _
              ≤ 4 * (u k) ^ 2 * (∑ i : Fin M, σ.exp_val (((tests i).R - b i • 1) ^ 2)) +
                4 * (u k) ^ 2 * ((∑ i : Fin M, σ.exp_val ((tests i).R ^ 2)) / (N : ℝ)) :=
                (Finset.sum_le_sum fun q _ => hslot q).trans (le_of_eq hsum_q)
            _ ≤ 4 * (u k) ^ 2 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i))) +
                4 * (u k) ^ 2 * (2 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i)))) := by
                have h1 : totalVar tests σ + vecNormSq (fun i => (tests i).testMean σ - b i) ≤
                    W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i)) := by linarith
                gcongr; exact hcent.trans h1
            _ = 12 * (u k) ^ 2 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i))) := by ring
            _ ≤ max 12 C_noise0 * (u k) ^ 2 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i))) := by gcongr
        calc probExpect P.stepLaw (fun h => _)
            ≤ probExpect P.stepLaw (fun h => max 12 C_noise0 * (u k) ^ 2 * (W + (totalVar tests (σ_step k (P.yPastOf h k)) - v +
                vecNormSq (fun i => (tests i).testMean (σ_step k (P.yPastOf h k)) - b i)))) :=
              probExpect_mono P.stepLaw hpt
          _ = max 12 C_noise0 * (u k) ^ 2 * (W + probExpect P.stepLaw (fun h =>
                totalVar tests (σ_step k (P.yPastOf h k)) - v +
                  vecNormSq (fun i => (tests i).testMean (σ_step k (P.yPastOf h k)) - b i))) := by
              rw [probExpect_smul, probExpect_add, probExpect_const])
    -- (4) `hmesh`
    hmesh
    -- (5) `opts` (Option (i) field replays!)
    opts
    -- `hopt_mean`
    (fun j' y_past i => by
      let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
      let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
      let cHat := pathPred (rotp r g γ) y_ext j
      dsimp only [opts, StepReplayOption.avgExpVal, StepReplayOption.driftOp, σ_step]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hterm : ∀ t : ℝ,
          ((evolveState (weakMeasH ((-16 * (u j) ^ 2 / γ) • ∑ i' : Fin M, (tests i').D) R_rep (u j / Real.sqrt (N : ℝ)) +
            (∑ i' : Fin M, ((32 * (u j) ^ 2 / γ) * cHat i') • T_op_joint i') +
            ((32 * (u j) ^ 2 / γ) * (∑ i' : Fin M, cHat i' * b i') - (16 * (u j) ^ 2 / γ) * (∑ i' : Fin M, (cHat i') ^ 2)) •
              (1 : HermitianMat (QubitVec (M * N) × d) ℂ)) t σ₀_joint).m * (T_op_joint i).mat).trace.re =
          (reducedDataState (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω t).exp_val
            ((tests i).R - b i • 1) := fun t => by
        rw [hevolve_eq j' cHat t]
        exact weakMeasState_exp_val_data (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω t
          ((tests i).R - b i • 1)
      have hint_eq : ∫ t in (0 : ℝ)..1,
            ((evolveState (weakMeasH ((-16 * (u j) ^ 2 / γ) • ∑ i' : Fin M, (tests i').D) R_rep (u j / Real.sqrt (N : ℝ)) +
              (∑ i' : Fin M, ((32 * (u j) ^ 2 / γ) * cHat i') • T_op_joint i') +
              ((32 * (u j) ^ 2 / γ) * (∑ i' : Fin M, cHat i' * b i') - (16 * (u j) ^ 2 / γ) * (∑ i' : Fin M, (cHat i') ^ 2)) •
                (1 : HermitianMat (QubitVec (M * N) × d) ℂ)) t σ₀_joint).m * (T_op_joint i).mat).trace.re =
          (replayState (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω).exp_val
            ((tests i).R - b i • 1) := by
        rw [replayState_exp_val]
        exact intervalIntegral.integral_congr fun t _ => hterm t
      change ∫ t in (0 : ℝ)..1,
            ((evolveState (weakMeasH ((-16 * (u j) ^ 2 / γ) • ∑ i' : Fin M, (tests i').D) R_rep (u j / Real.sqrt (N : ℝ)) +
              (∑ i' : Fin M, ((32 * (u j) ^ 2 / γ) * cHat i') • T_op_joint i') +
              ((32 * (u j) ^ 2 / γ) * (∑ i' : Fin M, cHat i' * b i') - (16 * (u j) ^ 2 / γ) * (∑ i' : Fin M, (cHat i') ^ 2)) •
                (1 : HermitianMat (QubitVec (M * N) × d) ℂ)) t σ₀_joint).m * (T_op_joint i).mat).trace.re = _
      rw [hint_eq, MState.exp_val_sub, MState.exp_val_smul, MState.exp_val_one, mul_one]; rfl)
    -- `hopt_sq` (`C_T = 1`)
    (fun j' => by
      let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
      have hpt : ∀ h : DepPrefix P.StepOut (T + 1),
          ∑ i : Fin M, (opts j').avgExpVal (r := r) (g := g) (γ := γ) j (u j) (P.yPastOf h j)
            (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) ≤
          W + (totalVar tests (σ_step j (P.yPastOf h j)) - v +
            vecNormSq (fun i => (tests i).testMean (σ_step j (P.yPastOf h j)) - b i)) := by
        intro h
        let y_past := P.yPastOf h j
        let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
        let cHat := pathPred (rotp r g γ) y_ext j
        let σ := replayState (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω
        have hσ_eq : σ_step j y_past = σ := by dsimp only [σ_step]; simp [j, σ, cHat, y_ext]
        rw [hσ_eq]
        have hterm_i : ∀ i : Fin M,
            (opts j').avgExpVal (r := r) (g := g) (γ := γ) j (u j) y_past
              (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) =
              σ.exp_val (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2) := fun i => by
          dsimp only [opts, StepReplayOption.avgExpVal, StepReplayOption.driftOp]
          have hT2 : (T_op_joint i).mat * (T_op_joint i).mat =
              ((1 : HermitianMat (QubitVec (M * N)) ℂ) ⊗ₖ (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2)).mat := by
            dsimp only [T_op_joint]
            rw [HermitianMat.kronecker_mat, HermitianMat.kronecker_mat, HermitianMat.mat_one,
              ← Matrix.mul_kronecker_mul, Matrix.mul_one, HermitianMat.mat_pow, sq]
          have hpt_t : ∀ t : ℝ,
              ((evolveState (weakMeasH ((-16 * (u j) ^ 2 / γ) • ∑ i' : Fin M, (tests i').D) R_rep (u j / Real.sqrt (N : ℝ)) +
                (∑ i' : Fin M, ((32 * (u j) ^ 2 / γ) * cHat i') • T_op_joint i') +
                ((32 * (u j) ^ 2 / γ) * (∑ i' : Fin M, cHat i' * b i') - (16 * (u j) ^ 2 / γ) * (∑ i' : Fin M, (cHat i') ^ 2)) •
                  (1 : HermitianMat (QubitVec (M * N) × d) ℂ)) t σ₀_joint).m *
                ((T_op_joint i).mat * (T_op_joint i).mat)).trace.re =
              (reducedDataState (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω t).exp_val
                (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2) := fun t => by
            rw [hevolve_eq j' cHat t, hT2]
            exact weakMeasState_exp_val_data _ _ _ _ t _
          rw [show σ = replayState (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω from rfl,
            replayState_exp_val]
          exact intervalIntegral.integral_congr fun t _ => hpt_t t
        rw [Finset.sum_congr rfl fun i _ => hterm_i i]
        have hc := hcentered_sum σ
        linarith
      calc probExpect P.stepLaw (fun h => _)
          ≤ probExpect P.stepLaw (fun h => W + (totalVar tests (σ_step j (P.yPastOf h j)) - v +
              vecNormSq (fun i => (tests i).testMean (σ_step j (P.yPastOf h j)) - b i))) :=
            probExpect_mono P.stepLaw hpt
        _ = 1 * (W + probExpect P.stepLaw (fun h => totalVar tests (σ_step j (P.yPastOf h j)) - v +
              vecNormSq (fun i => (tests i).testMean (σ_step j (P.yPastOf h j)) - b i))) := by
            rw [one_mul, probExpect_add, probExpect_const])
    -- `hopt_hol` (vacuous since every `opts j'` is `.field`!)
    (fun j' _ _ _ _ _ h => by cases h)
    -- (6) `hsubg`: from `weakMeasState_n_spin_tail` + `mgf_of_subgaussian_tail`!
    (fun j hj hturn y_past i t => by
      obtain ⟨perm, hperm_coord, hperm_law⟩ := hshot_perm j hj
      have hu_eq : u j = u_star := hu_last j hj hturn
      rw [hperm_law y_past]
      refine mgf_of_subgaussian_tail _ (fun y => P.shotSignSum j.val y i) (fun x hx => ?_) t
      let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
      let F_j := feedbackFieldOp tests (u j) γ (pathPred (rotp r g γ) y_ext j)
      let Q_q := (probeYPOVM (M * N) d).measure (weakMeasState F_j R_rep (u j / Real.sqrt (N : ℝ)) ω 1)
      have hev : probEvent (probMap (fun y : QubitVec (M * N) => fun q => boolToQubit.symm (y (perm q))) Q_q)
            (fun y => x ≤ |P.shotSignSum j.val y i|) =
          probEvent Q_q (fun y => x ≤ |(∑ t' : Fin N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t')))) / Real.sqrt (N : ℝ)|) := by
        rw [probEvent_eq_expect, probEvent_eq_expect, probExpect_map]
        congr 1; funext y
        have hNi : P.N_cnt j.val i = N := by dsimp only [P, parallelProbeProtocol]; simp [hj.ne']
        have hsum : P.shotSignSum j.val (fun q => boolToQubit.symm (y (perm q))) i =
            (∑ t' : Fin N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t')))) / Real.sqrt (N : ℝ) := by
          unfold FeedbackProtocol.shotSignSum; rw [hNi, one_div, inv_mul_eq_div]; congr 1
          refine Finset.sum_bij (fun q _ => (finProdFinEquiv.symm (perm q)).2)
            (fun _ _ => Finset.mem_univ _)
            (fun q₁ hq₁ q₂ hq₂ heq => perm.injective (finProdFinEquiv.symm.injective
              (Prod.ext ((hperm_coord q₁).trans ((Finset.mem_filter.mp hq₁).2.trans
                ((Finset.mem_filter.mp hq₂).2.symm.trans (hperm_coord q₂).symm))) heq)))
            (fun t' _ => ⟨perm.symm (finProdFinEquiv (i, t')),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [← hperm_coord, perm.apply_symm_apply, Equiv.symm_apply_apply]⟩,
              by simp [perm.apply_symm_apply, Equiv.symm_apply_apply]⟩)
            (fun q hq => by
              rw [signVal_boolToQubit_symm]
              have h1 : (finProdFinEquiv.symm (perm q)).1 = i := (hperm_coord q).trans (Finset.mem_filter.mp hq).2
              have hp_eq : finProdFinEquiv (i, (finProdFinEquiv.symm (perm q)).2) = perm q := by
                conv_rhs => rw [← finProdFinEquiv.apply_symm_apply (perm q)]
                congr 1; exact Prod.ext h1.symm rfl
              rw [hp_eq])
        rw [hsum]
      rw [hev]
      have htail := weakMeasState_n_spin_tail hN F_j tests hR_norm (hu_pos j).le ω i hx
      refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      rw [hu_eq]; nlinarith [hu_star_le_quarter, hx])

end FeedbackRates

end WUP.FeedbackInfo
