import WUP.ADAPTGradients.UnifiedPropL2Core

/-!
# Unified Proposition L.2: Single Uncontrolled Oracle Model & Occupied-to-Virtual Lower Bounds
(`WUP.ADAPTGradients.UnifiedPropL2`)

Closes **Item 11** and **Item 21** of Proposition L.2 (`prop:gradient-cost`,
`app_extensions.tex:125–141, 389–464`) with **ZERO axioms**, **ZERO `sorry`s**, and **ZERO edits**
to the 77 certified baseline modules:

1. **Section 1 (`LowVarianceUncontrolledCompiler`):**
   - Exact **4-query uncontrolled** implementation of controlled Grover residual operator
     `liftCtrlMatrix cond (groverResidualOp U_H (U_prep |0⟩))` using ONLY ordinary `callU` and
     `callUAdj` via `(I ⊗ U) · ctrl(R₀) · (I ⊗ U†)` where the inactive branch cancels cleanly to `I`,
   - Exact uncontrolled single-run QPE circuit (`uncontrolledQpeSingleRunSteps`) preparing `qpeState`
     using `if m_bits = 0 then 0 else 1 + 4 * (2^m_bits - 1)` uncontrolled queries,
   - `compileTwoStageToUncontrolled`: compiles ANY `TwoStageGradProtocol n Out` with deterministic
     worst-case query cap `Q_det` into **ONE FIXED `UncontrolledStatePrepProgram n Out`** with
     `prog.queryCount ≤ 2 * Q_det` (`= 0` when `Q_det = 0`) and **EXACT** Born-rule output law
     equality (`probEvent (prog.runLaw U hU) = probEvent (P_prot.runLaw ... (U |0⟩))`)!

2. **Section 2 (`UnifiedUncontrolledPropL2UB` — Item 11):**
   - `prop_gradient_cost_unified_uncontrolled_ub`: for every admissible `H : FermionicObjective n`
     (`0 < H.lambdaH`), derives `U_H` internally from `H` (`fermionicObjective_lcu_block_encoding`)
     and constructs **ONE SINGLE `UncontrolledStatePrepProgram n (FullExcPool n → ℝ)`** BEFORE
     quantifying over `U_prep` across ALL variance regimes (`d ≤ ε/2` → `0` queries; `ε/2 < d` →
     worst-case `Õ(L min(d/ε, n√n))` uncontrolled queries; `≥ 2/3` simultaneous accuracy on every
     promised `U_prep`),
   - Explicit named checks for all four Item-11 boundary regimes:
     `prop_gradient_cost_check_boundary` (`d = ε / 2`),
     `prop_gradient_cost_check_above_boundary` (`d = ε / 2 + η`),
     `prop_gradient_cost_check_crossover` (`d / ε = n √n`), and
     `prop_gradient_cost_check_full_variance` (`d = H.lambdaH`).

3. **Section 3 (`OccupiedVirtualHardSubfamilyLB` — Item 21 & Unified Master L.2):**
   - `oneBodyZ0Objective n hn0 lamH : FermionicObjective n`: explicit 1-term one-body objective
     with `mat = lamH • Z₀`, `lambdaH = lamH`, `|ι| = 1`, `|supp ()| = 2`,
   - `OccVirtSingleIdx n`, `OccVirtDoubleIdx n`, `OccVirtPool n` with canonical injective embeddings
     `doubleIdxToOccVirt : DoubleIdx n ↪ OccVirtDoubleIdx n`,
     `occVirtDoubleToPool : OccVirtDoubleIdx n ↪ OccVirtPool n`,
     `occVirtPoolToFull : OccVirtPool n ↪ FullExcPool n`,
   - `prop_gradient_cost_query_lb_hard_subfamily` / `prop_gradient_cost_query_lb_occVirtDoubles` /
     `prop_gradient_cost_copy_lb_occVirtDoubles`: tight operational query (`Ω(L min(d/ε, n√n))`)
     and trial-copy (`L²/36`) lower bounds on `oneBodyZ0Objective` requiring success **ONLY on the
     occupied-to-virtual double coordinates** (never accessing any excluded coordinate!),
   - `prop_gradient_cost_ub_occVirtPool` (legitimate restriction of the unified upper bound),
   - `prop_gradient_cost_unified_complete` (unified Proposition L.2 combining Items 11 & 21),
   - `prop_gradient_cost_item21_acceptance_check` (instantiates both lower bounds with estimators
     returning ONLY `OccVirtDoubleIdx n → ℝ` + explicit witness of excluded coordinates never read).
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.FermionicPool WUP.BlockEncoding WUP.GeneralTomography
open UncontrolledAbstractStep
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Exact Uncontrolled Compilation of `TwoStageGradProtocol` (Low-Variance Branch) -/

section LowVarianceUncontrolledCompiler

open Classical

/-- Known `0`-query reflection `R₀ = I - 2 |0_{a_H}, 0_n⟩⟨0_{a_H}, 0_n|` on `QubitVec a_H × QubitVec n`. -/
def zeroStateRefl (a_H n : ℕ) :
    Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ :=
  1 - (2 : ℂ) • rankOneMat (stdBasisKet (QubitVec a_H × QubitVec n) 0).vec
      (stdBasisKet (QubitVec a_H × QubitVec n) 0).vec

lemma zeroStateRefl_herm (a_H n : ℕ) : (zeroStateRefl a_H n)ᴴ = zeroStateRefl a_H n := by
  ext p q
  simp only [zeroStateRefl, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, rankOneMat, Matrix.of_apply, stdBasisKet, smul_eq_mul]
  by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> by_cases hpq : p = q <;>
    simp [hp, hq, hpq, eq_comm]

lemma zeroStateRefl_unitary (a_H n : ℕ) :
    zeroStateRefl a_H n ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, zeroStateRefl_herm]
  ext p q
  simp only [zeroStateRefl, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    rankOneMat, Matrix.of_apply, stdBasisKet, smul_eq_mul]
  by_cases hp : p = 0
  · subst hp
    rw [Finset.sum_eq_single (0 : QubitVec a_H × QubitVec n)]
    · by_cases hq : (0 : QubitVec a_H × QubitVec n) = q
      · subst hq; norm_num
      · simp [hq, Ne.symm hq]
    · intro r _ hr; simp [Ne.symm hr, hr]
    · simp
  · rw [Finset.sum_eq_single p]
    · by_cases hq : p = q
      · subst hq; simp [hp]
      · simp [hp, hq]
    · intro r _ hr; simp [hp, Ne.symm hr]
    · simp

/-- Exact conjugation identity: `(I ⊗ U) · R₀ · (I ⊗ U†) = I - 2 |u⟩⟨u|` where `u = cleanStateVec (U |0⟩)`. -/
lemma conj_zeroStateRefl_eq_cleanRefl {a_H n : ℕ}
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
    let u := cleanStateVec (a := QubitVec a_H) ψ
    ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U_prep) * zeroStateRefl a_H n *
      ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U_prepᴴ) =
    1 - (2 : ℂ) • rankOneMat u u := by
  intro ψ u
  have hUUh : U_prep * U_prepᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hU; rwa [Matrix.star_eq_conjTranspose] at h
  have hψ_entry : ∀ x : QubitVec n, ψ.vec x = U_prep x 0 := fun x => by
    change (U_prep *ᵥ (stdBasisKet (QubitVec n) 0).vec) x = _
    simp only [Matrix.mulVec, dotProduct, stdBasisKet]
    rw [Finset.sum_eq_single (0 : QubitVec n)]
    · simp
    · intro q _ hq; simp [hq]
    · simp
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [zeroStateRefl, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : (((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U_prep) *
      ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U_prepᴴ)) (a₁, x₁) (a₂, x₂) =
      (1 : Matrix (QubitVec a_H × QubitVec n) _ ℂ) (a₁, x₁) (a₂, x₂) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hUUh, Matrix.one_kronecker_one]
  have h2 : (((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U_prep) *
      rankOneMat (stdBasisKet (QubitVec a_H × QubitVec n) 0).vec
        (stdBasisKet (QubitVec a_H × QubitVec n) 0).vec *
      ((1 : Matrix (QubitVec a_H) (QubitVec a_H) ℂ) ⊗ₖ U_prepᴴ)) (a₁, x₁) (a₂, x₂) =
      rankOneMat u u (a₁, x₁) (a₂, x₂) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, rankOneMat, Matrix.of_apply, stdBasisKet]
    rw [Finset.sum_eq_single (0 : QubitVec a_H)]
    · rw [Finset.sum_eq_single (0 : QubitVec n)]
      · simp only [Matrix.conjTranspose_apply, u, cleanStateVec, hψ_entry]
        rw [Finset.sum_eq_single (0 : QubitVec a_H)]
        · rw [Finset.sum_eq_single (0 : QubitVec n)]
          · by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0 <;>
              simp [ha1, ha2, eq_comm, Prod.zero_eq_mk]
          · intro x _ hx; have hne : ((0 : QubitVec a_H), x) ≠ 0 := fun h => hx (congrArg Prod.snd h)
            simp [hne]
          · simp
        · intro a _ ha; refine Finset.sum_eq_zero fun x _ => ?_
          have hne : (a, x) ≠ (0 : QubitVec a_H × QubitVec n) := fun h => ha (congrArg Prod.fst h)
          simp [hne]
        · simp
      · intro x _ hx
        have hne : ((0 : QubitVec a_H), x) ≠ 0 := fun h => hx (congrArg Prod.snd h)
        have h0 : (∑ a' : QubitVec a_H, ∑ x' : QubitVec n,
            (if a₁ = a' then (1 : ℂ) else 0) * U_prep x₁ x' *
              ((if (a', x') = 0 then 1 else 0) * star (if ((0 : QubitVec a_H), x) = 0 then 1 else 0))) = 0 :=
          Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun x' _ => by simp [hne]
        rw [h0, zero_mul]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : (a, x) ≠ (0 : QubitVec a_H × QubitVec n) := fun h => ha (congrArg Prod.fst h)
      have h0 : (∑ a' : QubitVec a_H, ∑ x' : QubitVec n,
          (if a₁ = a' then (1 : ℂ) else 0) * U_prep x₁ x' *
            ((if (a', x') = 0 then 1 else 0) * star (if (a, x) = 0 then 1 else 0))) = 0 :=
        Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun x' _ => by simp [hne]
      rw [h0, zero_mul]
    · simp
  rw [h1, h2]

/-- Known `0`-query reflection `1 - 2 • cleanBlockProj` on `QubitVec a_H × QubitVec n`. -/
def cleanBlockRefl (a_H n : ℕ) :
    Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ :=
  1 - (2 : ℂ) • cleanBlockProj (QubitVec a_H) (QubitVec n)

lemma cleanBlockRefl_unitary (a_H n : ℕ) :
    cleanBlockRefl a_H n ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ := by
  have hP_h : (cleanBlockProj (QubitVec a_H) (QubitVec n))ᴴ =
      cleanBlockProj (QubitVec a_H) (QubitVec n) := cleanBlockProj_herm
  have hP_sq : cleanBlockProj (QubitVec a_H) (QubitVec n) *
      cleanBlockProj (QubitVec a_H) (QubitVec n) = cleanBlockProj (QubitVec a_H) (QubitVec n) :=
    cleanBlockProj_sq
  have hHerm : (cleanBlockRefl a_H n)ᴴ = cleanBlockRefl a_H n := by
    unfold cleanBlockRefl
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hP_h]
    simp
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hHerm]
  unfold cleanBlockRefl
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, hP_sq]
  ext p q; simp; ring

/-- Exact algebraic factorization of `groverResidualOp U_H ψ` in terms of `I - 2 |u⟩⟨u|`. -/
lemma groverResidualOp_factor {a_H n : ℕ}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (ψ : Ket (QubitVec n)) :
    let u := cleanStateVec (a := QubitVec a_H) ψ
    let R_u := 1 - (2 : ℂ) • rankOneMat u u
    groverResidualOp U_H ψ =
      (-U_H) * R_u * (U_Hᴴ * cleanBlockRefl a_H n) * R_u := by
  intro u R_u
  have hUH_mul : U_H * U_Hᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hU_H; rwa [Matrix.star_eq_conjTranspose] at h
  have hres : 1 - (2 : ℂ) • residualProj (QubitVec a_H) (QubitVec n) ψ =
      cleanBlockRefl a_H n * R_u := by
    unfold cleanBlockRefl R_u
    exact groverResidualOp_refl_factor ψ
  have hrw : rankOneMat (U_H *ᵥ u) (U_H *ᵥ u) = U_H * rankOneMat u u * U_Hᴴ := by
    ext p q
    simp only [rankOneMat, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, Complex.star_def, map_sum, map_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have hw_refl : (2 : ℂ) • rankOneMat (U_H *ᵥ u) (U_H *ᵥ u) - 1 = (-U_H) * R_u * U_Hᴴ := by
    dsimp only [R_u]
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUH_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← hrw, neg_sub]
  dsimp only [groverResidualOp]
  rw [hres, hw_refl]
  simp only [Matrix.mul_assoc]

/-- **Exact 4-Query Uncontrolled Controlled-Grover Circuit (`uncontrolledCtrlGroverSteps`):**
    Implements `liftCtrlMatrix cond (groverResidualOp U_H (U_prep |0⟩))` using ONLY **4 ordinary
    uncontrolled queries** (`2 callU + 2 callUAdj`, ZERO controlled calls to `U_prep`)! -/
def uncontrolledCtrlGroverSteps {C : Type} [Fintype C] [DecidableEq C] {a_H n : ℕ}
    (cond : C → Bool)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ) :
    List (UncontrolledAbstractStep (C × QubitVec a_H) n) :=
  let hR0 := zeroStateRefl_unitary a_H n
  let hMid : U_Hᴴ * cleanBlockRefl a_H n ∈ Matrix.unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ (unitaryGroup_conjTranspose_mem hU_H) (cleanBlockRefl_unitary a_H n)
  let hNeg : -U_H ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact (Matrix.mem_unitaryGroup_iff).mp hU_H
  conjCtrlUSteps cond (zeroStateRefl a_H n) hR0 ++
  [ .localU (liftCtrlMatrix cond (U_Hᴴ * cleanBlockRefl a_H n)) (liftCtrlMatrix_unitary cond hMid) ] ++
  conjCtrlUSteps cond (zeroStateRefl a_H n) hR0 ++
  [ .localU (liftCtrlMatrix cond (-U_H)) (liftCtrlMatrix_unitary cond hNeg) ]

lemma uncontrolledCtrlGroverSteps_queryCount {C : Type} [Fintype C] [DecidableEq C] {a_H n : ℕ}
    (cond : C → Bool)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ) :
    queryCount (uncontrolledCtrlGroverSteps cond U_H hU_H) = 4 := rfl

theorem uncontrolledCtrlGroverSteps_evalUnitary {C : Type} [Fintype C] [DecidableEq C] {a_H n : ℕ}
    (cond : C → Bool)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    evalUnitary (uncontrolledCtrlGroverSteps cond U_H hU_H) U_prep =
      liftCtrlMatrix cond (groverResidualOp U_H (unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0))) := by
  unfold uncontrolledCtrlGroverSteps
  rw [evalUnitary_append, evalUnitary_append, evalUnitary_append,
    conjCtrlUSteps_evalUnitary cond (zeroStateRefl a_H n) (zeroStateRefl_unitary a_H n) hU,
    conj_zeroStateRefl_eq_cleanRefl U_prep hU]
  simp only [evalUnitary, Matrix.one_mul, toUnitary]
  rw [groverResidualOp_factor U_H hU_H]
  simp only [liftCtrlMatrix_mul, Matrix.mul_assoc]

/-- Standard QFT matrix on `Fin M`: `F_{x, y} = (1 / √M) * exp(2π i x y / M)`.
    Its column `0` is uniform `1 / √M` and its adjoint `Fᴴ` is the inverse QFT in `qpeState`. -/
def qftMat (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun x y =>
    (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (x.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)

lemma qftMat_unitary {M : ℕ} (hM : 0 < M) : qftMat M ∈ Matrix.unitaryGroup (Fin M) ℂ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qftMat, Matrix.of_apply, Matrix.one_apply]
  have hsq : (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) =
      (((M : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hMpos.le]
  have hterm : ∀ y : Fin M,
      ((((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
      star ((((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (x₂.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) =
      (((M : ℝ)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (((2 * Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ)) : ℝ) * Complex.I)) ^ y.val := by
    intro y
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg]
    calc ((((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
          (Complex.exp (-(((2 * Real.pi * (x₂.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I)) *
            (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ))
        = ((((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (((2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
              Complex.exp (-(((2 * Real.pi * (x₂.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I))) := by ring
      _ = (((M : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp ((((2 * Real.pi * (x₁.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) +
              (-(((2 * Real.pi * (x₂.val : ℝ) * (y.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I))) := by
          rw [hsq, ← Complex.exp_add]
      _ = (((M : ℝ)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (((2 * Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ)) : ℝ) * Complex.I)) ^ y.val := by
          rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases h : x₁ = x₂
  · subst h
    simp only [sub_self, mul_zero, zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ↓reduceIte]
    rw [Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hMne]
  · simp only [h, ↓reduceIte]
    set ζ : ℂ := Complex.exp (((2 * Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ)) : ℝ) * Complex.I)
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hre : (2 * Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hk
        simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using him
      have hdiv : ((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ) = (k : ℝ) := by
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        have hmul : (2 * Real.pi) * (((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ)) = (2 * Real.pi) * (k : ℝ) := by
          rw [← mul_div_assoc]
          linarith
        exact mul_left_cancel₀ hpi hmul
      have hlt : |((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ)| < 1 := by
        rw [abs_div, abs_of_pos hMpos, div_lt_one hMpos, abs_lt]
        have hx1 : (x₁.val : ℝ) < (M : ℝ) := by exact_mod_cast x₁.isLt
        have hx2 : (x₂.val : ℝ) < (M : ℝ) := by exact_mod_cast x₂.isLt
        have hx10 : (0 : ℝ) ≤ (x₁.val : ℝ) := Nat.cast_nonneg _
        have hx20 : (0 : ℝ) ≤ (x₂.val : ℝ) := Nat.cast_nonneg _
        exact ⟨by linarith, by linarith⟩
      have hk0 : k = 0 := by
        rw [hdiv] at hlt
        have habs : |(k : ℝ)| < 1 := hlt
        have hki : |k| < 1 := by exact_mod_cast habs
        have hbd := abs_lt.mp hki
        omega
      rw [hk0, Int.cast_zero, div_eq_zero_iff] at hdiv
      rcases hdiv with hsub | hm0
      · have hval : x₁.val = x₂.val := by exact_mod_cast sub_eq_zero.mp hsub
        exact h (Fin.ext hval)
      · linarith
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have heq : (M : ℂ) * ((((2 * Real.pi * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (M : ℝ)) : ℝ) * Complex.I)) =
          (((x₁.val : ℤ) - (x₂.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        have h1 : (M : ℂ) * (2 * (Real.pi : ℂ) * ((x₁.val : ℂ) - (x₂.val : ℂ)) / (M : ℂ)) =
            2 * (Real.pi : ℂ) * ((x₁.val : ℂ) - (x₂.val : ℂ)) := by
          rw [mul_div_assoc', mul_div_cancel_left₀ _ hMne]
        calc (M : ℂ) * (2 * (Real.pi : ℂ) * ((x₁.val : ℂ) - (x₂.val : ℂ)) / (M : ℂ) * Complex.I)
            = ((M : ℂ) * (2 * (Real.pi : ℂ) * ((x₁.val : ℂ) - (x₂.val : ℂ)) / (M : ℂ))) * Complex.I := by ring
          _ = (2 * (Real.pi : ℂ) * ((x₁.val : ℂ) - (x₂.val : ℂ))) * Complex.I := by rw [h1]
          _ = ((x₁.val : ℂ) - (x₂.val : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    have hsum0 : ∑ y : Fin M, ζ ^ y.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) M, geom_sum_eq hζ_ne, hζM, sub_self, zero_div]
    rw [hsum0, mul_zero]

/-- Binary-power controlled-Grover loop: applies `G^(x.val mod 2^b)` controlled on `x : Fin (2^m_bits)`
    using `4 * (2^b - 1)` uncontrolled queries! -/
def uncontrolledQpePowLoop {a_H n : ℕ} (m_bits : ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ) :
    ℕ → List (UncontrolledAbstractStep (Fin (2 ^ m_bits) × QubitVec a_H) n)
  | 0 => []
  | b + 1 =>
      uncontrolledQpePowLoop m_bits U_H hU_H b ++
      UncontrolledAbstractStep.repeatSteps (2 ^ b)
        (uncontrolledCtrlGroverSteps (fun x : Fin (2 ^ m_bits) => Nat.testBit x.val b) U_H hU_H)

lemma uncontrolledQpePowLoop_queryCount {a_H n : ℕ} (m_bits : ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ) (b : ℕ) :
    queryCount (uncontrolledQpePowLoop m_bits U_H hU_H b) = 4 * (2 ^ b - 1) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [uncontrolledQpePowLoop, queryCount_append, ih, UncontrolledAbstractStep.repeatSteps_queryCount,
      uncontrolledCtrlGroverSteps_queryCount]
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; omega
    omega

private lemma evalUnitary_qpePowLoop_entry {a_H n : ℕ} (m_bits : ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (b : ℕ) :
    let G := groverResidualOp U_H (unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0))
    ∀ (x₁ x₂ : Fin (2 ^ m_bits)) (a₁ a₂ : QubitVec a_H) (d₁ d₂ : QubitVec n),
      evalUnitary (uncontrolledQpePowLoop m_bits U_H hU_H b) U_prep ((x₁, a₁), d₁) ((x₂, a₂), d₂) =
        if x₁ = x₂ then (G ^ (x₁.val % 2 ^ b)) (a₁, d₁) (a₂, d₂) else 0 := by
  intro G
  induction b with
  | zero =>
    intro x₁ x₂ a₁ a₂ d₁ d₂
    simp only [uncontrolledQpePowLoop, evalUnitary, pow_zero, Nat.mod_one, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases hx : x₁ = x₂ <;> simp [hx]
  | succ b ih =>
    intro x₁ x₂ a₁ a₂ d₁ d₂
    rw [uncontrolledQpePowLoop, evalUnitary_append, UncontrolledAbstractStep.repeatSteps_evalUnitary,
      uncontrolledCtrlGroverSteps_evalUnitary _ U_H hU_H U_prep hU]
    have hpow_lift : ∀ r : ℕ,
        (liftCtrlMatrix (fun x : Fin (2 ^ m_bits) => Nat.testBit x.val b) G) ^ r =
        liftCtrlMatrix (fun x : Fin (2 ^ m_bits) => Nat.testBit x.val b) (G ^ r) := fun r => by
      induction r with
      | zero => simp [liftCtrlMatrix_one]
      | succ r ihr => rw [pow_succ, pow_succ, ihr, liftCtrlMatrix_mul]
    rw [hpow_lift (2 ^ b)]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₁]
    · by_cases hx : x₁ = x₂
      · subst hx
        simp only [↓reduceIte, liftCtrlMatrix, Matrix.of_apply]
        have hmod : x₁.val % 2 ^ (b + 1) =
            (if Nat.testBit x₁.val b then 2 ^ b else 0) + x₁.val % 2 ^ b := by
          have hbit : Nat.testBit x₁.val b = decide ((x₁.val / 2 ^ b) % 2 = 1) := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv := Nat.mod_pow_succ (x := x₁.val) (b := 2) (k := b)
          rw [hbit]
          rcases Nat.mod_two_eq_zero_or_one (x₁.val / 2 ^ b) with h0 | h1
          · simp [h0, hdiv]
          · simp [h1, hdiv]; omega
        rw [hmod, pow_add]
        cases htb : Nat.testBit x₁.val b
        · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, Matrix.one_mul]
          rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single d₁]
            · simpa using ih x₁ x₁ a₁ a₂ d₁ d₂
            · intro d _ hd; simp [Ne.symm hd]
            · simp
          · intro a _ ha; refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm ha]
          · simp
        · simp only [↓reduceIte]
          change ∑ a, ∑ d, (G ^ 2 ^ b) (a₁, d₁) (a, d) *
            evalUnitary (uncontrolledQpePowLoop m_bits U_H hU_H b) U_prep ((x₁, a), d) ((x₁, a₂), d₂) =
            (G ^ 2 ^ b * G ^ (x₁.val % 2 ^ b)) (a₁, d₁) (a₂, d₂)
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
          rw [ih x₁ x₁ a a₂ d d₂]; simp
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d _ => ?_
        rw [ih x₁ x₂ a a₂ d d₂]; simp [hx]
    · intro x _ hx; refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d _ => ?_
      simp [liftCtrlMatrix, Ne.symm hx]
    · simp

/-- **Exact Uncontrolled Single-Run QPE Circuit (`uncontrolledQpeSingleRunSteps`):**
    On `(Fin (2^m_bits) × QubitVec a_H) × QubitVec n`, prepares `qpeState G hG w hw (2^m_bits)`
    from `|0, 0, 0⟩` using `if m_bits = 0 then 0 else 1 + 4 * (2^m_bits - 1)` uncontrolled queries! -/
def uncontrolledQpeSingleRunSteps {a_H n : ℕ} (m_bits : ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ) :
    List (UncontrolledAbstractStep (Fin (2 ^ m_bits) × QubitVec a_H) n) :=
  if m_bits = 0 then []
  else
    let M := 2 ^ m_bits
    have hM : 0 < M := Nat.two_pow_pos m_bits
    let eQ : (Fin M × QubitVec a_H) × QubitVec n ≃ Fin M × (QubitVec a_H × QubitVec n) :=
      Equiv.prodAssoc _ _ _
    let F_fwd : Matrix ((Fin M × QubitVec a_H) × QubitVec n) _ ℂ :=
      reindexMat eQ.symm (qftMat M ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) _ ℂ))
    have hF_fwd : F_fwd ∈ Matrix.unitaryGroup _ ℂ := by
      refine reindexMat_unitary eQ.symm ?_
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have hq : qftMat M * (qftMat M)ᴴ = 1 := by
        have h := (Matrix.mem_unitaryGroup_iff).mp (qftMat_unitary hM)
        rwa [Matrix.star_eq_conjTranspose] at h
      rw [hq, Matrix.one_kronecker_one]
    let liftUH : Matrix ((Fin M × QubitVec a_H) × QubitVec n) _ ℂ :=
      liftCtrlMatrix (fun _ : Fin M => true) U_H
    have hLiftUH : liftUH ∈ Matrix.unitaryGroup _ ℂ :=
      liftCtrlMatrix_unitary (fun _ : Fin M => true) hU_H
    ([ .localU F_fwd hF_fwd, .callU, .localU liftUH hLiftUH ] :
      List (UncontrolledAbstractStep (Fin (2 ^ m_bits) × QubitVec a_H) n)) ++
    uncontrolledQpePowLoop m_bits U_H hU_H m_bits ++
    ([ .localU F_fwdᴴ (unitaryGroup_conjTranspose_mem hF_fwd) ] :
      List (UncontrolledAbstractStep (Fin (2 ^ m_bits) × QubitVec a_H) n))

lemma uncontrolledQpeSingleRunSteps_queryCount {a_H n : ℕ} (m_bits : ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ) :
    queryCount (uncontrolledQpeSingleRunSteps m_bits U_H hU_H) =
      if m_bits = 0 then 0 else 1 + 4 * (2 ^ m_bits - 1) := by
  unfold uncontrolledQpeSingleRunSteps
  split_ifs with hm
  · rfl
  · rw [queryCount_append, queryCount_append, uncontrolledQpePowLoop_queryCount]
    simp only [queryCount, List.filter, isQuery, List.length_cons, List.length_nil]
    omega

private lemma uncontrolledQpeSingleRunSteps_mid {a_H n : ℕ} (m_bits : ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (_hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
    let M := 2 ^ m_bits
    let w := U_H *ᵥ cleanStateVec (a := QubitVec a_H) ψ
    let F_fwd : Matrix ((Fin M × QubitVec a_H) × QubitVec n) _ ℂ :=
      reindexMat (Equiv.prodAssoc (Fin M) (QubitVec a_H) (QubitVec n)).symm
        (qftMat M ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) _ ℂ))
    ∀ (x : Fin M) (a' : QubitVec a_H) (d' : QubitVec n),
      (liftCtrlMatrix (fun _ : Fin M => true) U_H *ᵥ
        (((1 : Matrix (Fin M × QubitVec a_H) _ ℂ) ⊗ₖ U_prep) *ᵥ
          (F_fwd *ᵥ
            (ketTensor (stdBasisKet (Fin M × QubitVec a_H) 0) (stdBasisKet (QubitVec n) 0)).vec)))
        ((x, a'), d') = (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * w (a', d') := by
  intro ψ M w F_fwd x a' d'
  have hψ_entry : ∀ q : QubitVec n, ψ.vec q = U_prep q 0 := fun q => by
    change (U_prep *ᵥ (stdBasisKet (QubitVec n) 0).vec) q = _
    simp only [Matrix.mulVec, dotProduct, stdBasisKet]
    rw [Finset.sum_eq_single (0 : QubitVec n)]
    · simp
    · intro q' _ hq'; simp [hq']
    · simp
  have hw_entry : w (a', d') = ∑ q : QubitVec n, U_H (a', d') (0, q) * U_prep q 0 := by
    simp only [w, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cleanStateVec, hψ_entry]
    rw [Finset.sum_eq_single (0 : QubitVec a_H)]
    · simp
    · intro a₀ _ ha₀; refine Finset.sum_eq_zero fun q _ => by simp [ha₀]
    · simp
  let v0 := (ketTensor (stdBasisKet (Fin M × QubitVec a_H) 0) (stdBasisKet (QubitVec n) 0)).vec
  let v1 := F_fwd *ᵥ v0
  let v2 := ((1 : Matrix (Fin M × QubitVec a_H) _ ℂ) ⊗ₖ U_prep) *ᵥ v1
  have hstep1 : ∀ (y : Fin M) (a₀ : QubitVec a_H) (d₀ : QubitVec n),
      v1 ((y, a₀), d₀) =
      if a₀ = 0 ∧ d₀ = 0 then (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
    intro y a₀ d₀
    simp only [v1, F_fwd, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin M)]
    · rw [Finset.sum_eq_single (0 : QubitVec a_H)]
      · rw [Finset.sum_eq_single (0 : QubitVec n)]
        · simp [v0, reindexMat, qftMat, Matrix.kroneckerMap_apply, Matrix.one_apply, ketTensor,
            stdBasisKet]
        · intro q _ hq; simp [v0, ketTensor, stdBasisKet, hq]
        · simp
      · intro a₁ _ ha₁; refine Finset.sum_eq_zero fun q _ => by simp [v0, ketTensor, stdBasisKet, ha₁]
      · simp
    · intro y₁ _ hy₁
      refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun q _ => by
        simp [v0, ketTensor, stdBasisKet, hy₁]
    · simp
  have hstep2 : ∀ (y : Fin M) (a₀ : QubitVec a_H) (d₀ : QubitVec n),
      v2 ((y, a₀), d₀) =
      if a₀ = 0 then (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * U_prep d₀ 0 else 0 := by
    intro y a₀ d₀
    simp only [v2, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single (0 : QubitVec n)]
        · rw [hstep1]
          by_cases ha : a₀ = 0 <;> simp [ha, mul_comm]
        · intro d₁ _ hd₁; rw [hstep1]; simp [hd₁]
        · simp
      · intro a₁ _ ha₁; refine Finset.sum_eq_zero fun d₁ _ => by simp [Ne.symm ha₁]
      · simp
    · intro y₁ _ hy₁; refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun d₁ _ =>
        by simp [Ne.symm hy₁]
    · simp
  change (liftCtrlMatrix (fun _ : Fin M => true) U_H *ᵥ v2) ((x, a'), d') = _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single (0 : QubitVec a_H)]
    · rw [hw_entry, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hstep2]
      simp only [liftCtrlMatrix, Matrix.of_apply, ↓reduceIte]; ring
    · intro a₀ _ ha₀; refine Finset.sum_eq_zero fun q _ => by rw [hstep2]; simp [ha₀]
    · simp
  · intro y _ hy; refine Finset.sum_eq_zero fun a₀ _ => Finset.sum_eq_zero fun q _ =>
      by simp [liftCtrlMatrix, Ne.symm hy]
  · simp

private lemma uncontrolledQpeSingleRunSteps_vec_eq {a_H n : ℕ} {m_bits : ℕ} (hm : m_bits ≠ 0)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
    let M := 2 ^ m_bits
    let hM : 0 < M := Nat.two_pow_pos m_bits
    let G := groverResidualOp U_H ψ
    let hG := groverResidualOp_unitary hU_H ψ
    let w := U_H *ᵥ cleanStateVec (a := QubitVec a_H) ψ
    let hw : vecNormSq w = 1 := by
      rw [vecNormSq_unitary_mulVec hU_H]; exact cleanStateVec_normSq ψ
    let v_out := evalUnitary (uncontrolledQpeSingleRunSteps m_bits U_H hU_H) U_prep *ᵥ
      (ketTensor (stdBasisKet (Fin M × QubitVec a_H) 0) (stdBasisKet (QubitVec n) 0)).vec
    ∀ (p : Fin M) (a : QubitVec a_H) (d : QubitVec n),
      v_out ((p, a), d) = (qpeState G hG w hw M hM).vec (p, (a, d)) := by
  intro ψ M hM G hG w hw v_out p a d
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsq : (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) =
      (((M : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hMpos.le]
  let F_fwd : Matrix ((Fin M × QubitVec a_H) × QubitVec n) _ ℂ :=
    reindexMat (Equiv.prodAssoc (Fin M) (QubitVec a_H) (QubitVec n)).symm
      (qftMat M ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) _ ℂ))
  have hmid := uncontrolledQpeSingleRunSteps_mid m_bits U_H hU_H U_prep hU
  let v_mid := liftCtrlMatrix (fun _ : Fin M => true) U_H *ᵥ
    (((1 : Matrix (Fin M × QubitVec a_H) _ ℂ) ⊗ₖ U_prep) *ᵥ
      (F_fwd *ᵥ
        (ketTensor (stdBasisKet (Fin M × QubitVec a_H) 0) (stdBasisKet (QubitVec n) 0)).vec))
  let v_pow := evalUnitary (uncontrolledQpePowLoop m_bits U_H hU_H m_bits) U_prep *ᵥ v_mid
  have hpow_step : ∀ (x : Fin M) (a' : QubitVec a_H) (d' : QubitVec n),
      v_pow ((x, a'), d') =
        (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * ((G ^ x.val) *ᵥ w) (a', d') := by
    intro x a' d'
    simp only [v_pow, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · have hmod : x.val % 2 ^ m_bits = x.val := Nat.mod_eq_of_lt x.isLt
      have hbody : ∀ a₀ d₀,
          evalUnitary (uncontrolledQpePowLoop m_bits U_H hU_H m_bits) U_prep ((x, a'), d') ((x, a₀), d₀) *
            v_mid ((x, a₀), d₀) =
          (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * ((G ^ x.val) (a', d') (a₀, d₀) * w (a₀, d₀)) := by
        intro a₀ d₀
        rw [evalUnitary_qpePowLoop_entry m_bits U_H hU_H U_prep hU m_bits, hmod]
        simp only [↓reduceIte]
        dsimp only [v_mid]
        rw [hmid x a₀ d₀]; ring
      trans ∑ a₀ : QubitVec a_H, ∑ d₀ : QubitVec n,
          (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * ((G ^ x.val) (a', d') (a₀, d₀) * w (a₀, d₀))
      · exact Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun d₀ _ => hbody a₀ d₀
      · simp_rw [← Finset.mul_sum]
    · intro y _ hy
      refine Finset.sum_eq_zero fun a₀ _ => Finset.sum_eq_zero fun d₀ _ => ?_
      rw [evalUnitary_qpePowLoop_entry m_bits U_H hU_H U_prep hU m_bits]
      simp [Ne.symm hy]
    · simp
  have hv_expand : v_out ((p, a), d) = (F_fwdᴴ *ᵥ v_pow) ((p, a), d) := by
    dsimp only [v_out, v_pow, v_mid, uncontrolledQpeSingleRunSteps]
    simp only [hm, ↓reduceIte, evalUnitary_append, evalUnitary, Matrix.one_mul, toUnitary,
      ← Matrix.mulVec_mulVec]
    rfl
  rw [hv_expand]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [qpeState]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single d]
    · rw [hpow_step]
      simp only [F_fwd, Matrix.conjTranspose_apply, reindexMat, Matrix.of_apply,
        Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
        qftMat, star_mul, star_one, one_mul, Complex.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_I]
      have hexp :
          Complex.exp ((((2 * Real.pi * (x.val : ℝ) * (p.val : ℝ) / (M : ℝ)) : ℝ) : ℂ) * (-Complex.I)) =
          Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (p.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp]
      calc Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (p.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
            (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * ((G ^ x.val) *ᵥ w) (a, d))
          = ((((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ)) *
              (Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (p.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
                ((G ^ x.val) *ᵥ w) (a, d)) := by ring
        _ = (((M : ℝ)⁻¹ : ℝ) : ℂ) *
              (Complex.exp ((-(2 * Real.pi * (x.val : ℝ) * (p.val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) *
                ((G ^ x.val) *ᵥ w) (a, d)) := by rw [hsq]
    · intro d' _ hd'
      simp [F_fwd, Matrix.conjTranspose_apply, reindexMat, Matrix.kroneckerMap_apply,
        Matrix.one_apply, hd']
    · simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun d' _ => by
      simp [F_fwd, Matrix.conjTranspose_apply, reindexMat, Matrix.kroneckerMap_apply,
        Matrix.one_apply, ha']
  · simp

/-- Exact QPE output marginal identity: measuring the `Fin (2^m_bits)` register of
    `uncontrolledQpeSingleRunSteps m_bits U_H hU_H` applied to `|0, 0, 0⟩` yields the EXACT
    distribution `(qpePhasePOVM (2^m_bits) _).measure (MState.pure (qpeState G hG w hw (2^m_bits)))`! -/
theorem uncontrolledQpeSingleRunSteps_marginal {a_H n : ℕ} (m_bits : ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
    let M := 2 ^ m_bits
    let hM : 0 < M := Nat.two_pow_pos m_bits
    let G := groverResidualOp U_H ψ
    let hG := groverResidualOp_unitary hU_H ψ
    let w := U_H *ᵥ cleanStateVec (a := QubitVec a_H) ψ
    let hw : vecNormSq w = 1 := by
      rw [vecNormSq_unitary_mulVec hU_H]; exact cleanStateVec_normSq ψ
    let v_out := evalUnitary (uncontrolledQpeSingleRunSteps m_bits U_H hU_H) U_prep *ᵥ
      (ketTensor (stdBasisKet (Fin M × QubitVec a_H) 0) (stdBasisKet (QubitVec n) 0)).vec
    ∀ p : Fin M,
      (∑ a : QubitVec a_H, ∑ d : QubitVec n, ‖v_out ((p, a), d)‖ ^ 2) =
        ((qpePhasePOVM M (QubitVec a_H × QubitVec n)).measure
          (MState.pure (qpeState G hG w hw M hM)) p : ℝ) := by
  intro ψ M hM G hG w hw v_out p
  by_cases hm : m_bits = 0
  · subst hm
    have hp0 : p = 0 := Fin.ext (by have := p.isLt; dsimp only [M] at this; omega)
    subst hp0
    have hlhs : (∑ a : QubitVec a_H, ∑ d : QubitVec n, ‖v_out ((0, a), d)‖ ^ 2) = 1 := by
      have hv : ∀ a d, v_out ((0, a), d) = if a = 0 ∧ d = 0 then 1 else 0 := fun a d => by
        simp only [v_out, uncontrolledQpeSingleRunSteps, ↓reduceIte, evalUnitary, Matrix.one_mulVec,
          ketTensor, stdBasisKet]
        by_cases ha : a = 0 <;> by_cases hd : d = 0 <;> simp [ha, hd, Prod.mk_eq_zero]
      simp_rw [hv]
      rw [Finset.sum_eq_single (0 : QubitVec a_H)]
      · rw [Finset.sum_eq_single (0 : QubitVec n)]
        · simp
        · intro d _ hd; simp [hd]
        · simp
      · intro a _ ha; refine Finset.sum_eq_zero fun d _ => by simp [ha]
      · simp
    have hrhs : ((qpePhasePOVM (2 ^ 0) (QubitVec a_H × QubitVec n)).measure
        (MState.pure (qpeState G hG w hw (2 ^ 0) hM)) 0 : ℝ) = 1 := by
      have hnorm := ((qpePhasePOVM (2 ^ 0) (QubitVec a_H × QubitVec n)).measure
        (MState.pure (qpeState G hG w hw (2 ^ 0) hM))).normalized
      have hsum : (∑ x : Fin (2 ^ 0), ((qpePhasePOVM (2 ^ 0) (QubitVec a_H × QubitVec n)).measure
          (MState.pure (qpeState G hG w hw (2 ^ 0) hM)) x : ℝ)) =
          ((qpePhasePOVM (2 ^ 0) (QubitVec a_H × QubitVec n)).measure
            (MState.pure (qpeState G hG w hw (2 ^ 0) hM)) 0 : ℝ) := by
        rw [Finset.sum_eq_single (0 : Fin (2 ^ 0))]
        · intro x _ hx; exact absurd (Fin.ext (by have := x.isLt; omega)) hx
        · simp
      linarith
    rw [hlhs, hrhs]
  · have hvec_eq := uncontrolledQpeSingleRunSteps_vec_eq hm U_H hU_H U_prep hU
    have hlhs_eq : (∑ a : QubitVec a_H, ∑ d : QubitVec n, ‖v_out ((p, a), d)‖ ^ 2) =
        ∑ a : QubitVec a_H, ∑ d : QubitVec n, ‖(qpeState G hG w hw M hM).vec (p, (a, d))‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by
        dsimp only [v_out]; rw [hvec_eq p a d]
    rw [hlhs_eq]
    have hqpe_meas : ((qpePhasePOVM M (QubitVec a_H × QubitVec n)).measure
        (MState.pure (qpeState G hG w hw M hM)) p : ℝ) =
        ∑ q : QubitVec a_H × QubitVec n, ‖(qpeState G hG w hw M hM).vec (p, q)‖ ^ 2 := by
      change (⟪(qpePhasePOVM M (QubitVec a_H × QubitVec n)).mats p,
          (MState.pure (qpeState G hG w hw M hM)).M⟫ : ℝ) = _
      rw [real_inner_comm, ← MState.exp_val, pure_exp_val_eq_vecInner_re]
      have hqpe_mat : ((qpePhasePOVM M (QubitVec a_H × QubitVec n)).mats p).mat =
          Matrix.of fun a b => if a.1 = p ∧ b.1 = p ∧ a.2 = b.2 then 1 else 0 := rfl
      rw [hqpe_mat]
      simp only [vecInner, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      have hinner_split : ∀ (x : Fin M) (q : QubitVec a_H × QubitVec n),
          (∑ y : Fin M × (QubitVec a_H × QubitVec n),
            (if x = p ∧ y.1 = p ∧ q = y.2 then (1 : ℂ) else 0) *
              (qpeState G hG w hw M hM).vec y) =
          ∑ x' : Fin M, ∑ q' : QubitVec a_H × QubitVec n,
            (if x = p ∧ x' = p ∧ q = q' then (1 : ℂ) else 0) *
              (qpeState G hG w hw M hM).vec (x', q') := fun x q =>
        Fintype.sum_prod_type _
      simp_rw [hinner_split]
      have hsum : (∑ x : Fin M, ∑ q : QubitVec a_H × QubitVec n,
          star ((qpeState G hG w hw M hM).vec (x, q)) *
            ∑ x' : Fin M, ∑ q' : QubitVec a_H × QubitVec n,
              ((if x = p ∧ x' = p ∧ q = q' then (1 : ℂ) else 0) *
                (qpeState G hG w hw M hM).vec (x', q'))) =
          ∑ q : QubitVec a_H × QubitVec n,
            ((‖(qpeState G hG w hw M hM).vec (p, q)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single q]
            · simp only [and_self, ↓reduceIte, one_mul, mul_comm, Complex.star_def,
                Complex.mul_conj, Complex.normSq_eq_norm_sq]
            · intro q' _ hq'; simp [Ne.symm hq']
            · simp
          · intro x' _ hx'; refine Finset.sum_eq_zero fun q' _ => by simp [hx']
          · simp
        · intro x _ hx
          refine Finset.sum_eq_zero fun q _ => ?_
          have h0 : (∑ x' : Fin M, ∑ q' : QubitVec a_H × QubitVec n,
              ((if x = p ∧ x' = p ∧ q = q' then (1 : ℂ) else 0) *
                (qpeState G hG w hw M hM).vec (x', q'))) = 0 :=
            Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun q' _ => by
              simp only [hx, false_and, ↓reduceIte, zero_mul]
          rw [h0, mul_zero]
        · simp
      rw [hsum, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [hqpe_meas, Fintype.sum_prod_type]

/-- Known `0`-query permutation unitary swapping the last two `QubitVec n` registers of
    `((Rest × W_sub × QubitVec n) × QubitVec n)`. -/
def swapLastDataUnitary (Rest W_sub : Type) [DecidableEq Rest] [DecidableEq W_sub] (n : ℕ) :
    Matrix ((Rest × W_sub × QubitVec n) × QubitVec n)
           ((Rest × W_sub × QubitVec n) × QubitVec n) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.1.2.2 = q.2 ∧ p.2 = q.1.2.2 then 1 else 0

lemma swapLastDataUnitary_unitary (Rest W_sub : Type) [Fintype Rest] [DecidableEq Rest]
    [Fintype W_sub] [DecidableEq W_sub] (n : ℕ) :
    swapLastDataUnitary Rest W_sub n ∈
      Matrix.unitaryGroup ((Rest × W_sub × QubitVec n) × QubitVec n) ℂ := by
  have hHerm : (swapLastDataUnitary Rest W_sub n)ᴴ = swapLastDataUnitary Rest W_sub n := by
    ext ⟨⟨r₁, w₁, d₁⟩, l₁⟩ ⟨⟨r₂, w₂, d₂⟩, l₂⟩
    simp only [swapLastDataUnitary, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h1 : r₁ = r₂ <;> by_cases h2 : w₁ = w₂ <;> by_cases h3 : d₁ = l₂ <;>
      by_cases h4 : l₁ = d₂ <;> simp [h1, h2, h3, h4, eq_comm]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hHerm]
  ext ⟨⟨r₁, w₁, d₁⟩, l₁⟩ ⟨⟨r₂, w₂, d₂⟩, l₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, swapLastDataUnitary, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single r₁]
  · rw [Finset.sum_eq_single w₁]
    · rw [Finset.sum_eq_single l₁]
      · rw [Finset.sum_eq_single d₁]
        · by_cases h1 : r₁ = r₂ <;> by_cases h2 : w₁ = w₂ <;> by_cases h3 : d₁ = d₂ <;>
            by_cases h4 : l₁ = l₂ <;> simp [h1, h2, h3, h4]
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      · intro d _ hd; refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hd]
      · simp
    · intro w _ hw; refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun l _ =>
        by simp [Ne.symm hw]
    · simp
  · intro r _ hr; refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun d _ =>
      Finset.sum_eq_zero fun l _ => by simp [Ne.symm hr]
  · simp

/-- Execute any `steps : List (UncontrolledAbstractStep W_sub n)` on the `(W_sub, d_slot)` slot
    inside `(Rest × W_sub × QubitVec n) × QubitVec n` via `0`-query SWAP with the live data wire! -/
def runOnSwappedSlot {Rest W_sub : Type} [Fintype Rest] [DecidableEq Rest]
    [Fintype W_sub] [DecidableEq W_sub] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W_sub n)) :
    List (UncontrolledAbstractStep (Rest × W_sub × QubitVec n) n) :=
  let eA : (Rest × QubitVec n) × W_sub ≃ Rest × W_sub × QubitVec n :=
    { toFun := fun p => (p.1.1, p.2, p.1.2)
      invFun := fun q => ((q.1, q.2.2), q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let sw := swapLastDataUnitary Rest W_sub n
  let hsw := swapLastDataUnitary_unitary Rest W_sub n
  ([.localU sw hsw] : List (UncontrolledAbstractStep (Rest × W_sub × QubitVec n) n)) ++
    UncontrolledAbstractStep.equivSteps eA (liftIdSteps (C := Rest × QubitVec n) steps) ++
    ([.localU sw hsw] : List (UncontrolledAbstractStep (Rest × W_sub × QubitVec n) n))

lemma runOnSwappedSlot_queryCount {Rest W_sub : Type} [Fintype Rest] [DecidableEq Rest]
    [Fintype W_sub] [DecidableEq W_sub] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W_sub n)) :
    queryCount (runOnSwappedSlot (Rest := Rest) steps) = queryCount steps := by
  unfold runOnSwappedSlot
  rw [queryCount_append, queryCount_append, UncontrolledAbstractStep.equivSteps_queryCount, liftIdSteps_queryCount]
  have h0 : queryCount ([.localU (swapLastDataUnitary Rest W_sub n)
      (swapLastDataUnitary_unitary Rest W_sub n)] :
      List (UncontrolledAbstractStep (Rest × W_sub × QubitVec n) n)) = 0 := rfl
  rw [h0]; omega

lemma runOnSwappedSlot_evalUnitary {Rest W_sub : Type} [Fintype Rest] [DecidableEq Rest]
    [Fintype W_sub] [DecidableEq W_sub] {n : ℕ}
    (steps : List (UncontrolledAbstractStep W_sub n))
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (r₁ r₂ : Rest) (w₁ w₂ : W_sub) (d₁ d₂ l₁ l₂ : QubitVec n) :
    evalUnitary (runOnSwappedSlot (Rest := Rest) steps) U_prep
      ((r₁, w₁, d₁), l₁) ((r₂, w₂, d₂), l₂) =
    if r₁ = r₂ ∧ l₁ = l₂ then evalUnitary steps U_prep (w₁, d₁) (w₂, d₂) else 0 := by
  unfold runOnSwappedSlot
  rw [evalUnitary_append, evalUnitary_append, UncontrolledAbstractStep.equivSteps_evalUnitary,
    liftIdSteps_evalUnitary]
  simp only [evalUnitary, Matrix.one_mul, toUnitary]
  have hsw_l : ∀ (M : Matrix ((Rest × W_sub × QubitVec n) × QubitVec n)
        ((Rest × W_sub × QubitVec n) × QubitVec n) ℂ) r w d l q,
      (swapLastDataUnitary Rest W_sub n * M) ((r, w, d), l) q = M ((r, w, l), d) q := by
    intro M r w d l q
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single w]
      · rw [Finset.sum_eq_single l]
        · rw [Finset.sum_eq_single d]
          · simp [swapLastDataUnitary]
          · intro d' _ hd'; simp [swapLastDataUnitary, Ne.symm hd']
          · simp
        · intro l' _ hl'; refine Finset.sum_eq_zero fun d' _ => by simp [swapLastDataUnitary, Ne.symm hl']
        · simp
      · intro w' _ hw'; refine Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun d' _ =>
          by simp [swapLastDataUnitary, Ne.symm hw']
      · simp
    · intro r' _ hr'; refine Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun l' _ =>
        Finset.sum_eq_zero fun d' _ => by simp [swapLastDataUnitary, Ne.symm hr']
    · simp
  have hsw_r : ∀ (M : Matrix ((Rest × W_sub × QubitVec n) × QubitVec n)
        ((Rest × W_sub × QubitVec n) × QubitVec n) ℂ) p r w d l,
      (M * swapLastDataUnitary Rest W_sub n) p ((r, w, d), l) = M p ((r, w, l), d) := by
    intro M p r w d l
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single w]
      · rw [Finset.sum_eq_single l]
        · rw [Finset.sum_eq_single d]
          · simp [swapLastDataUnitary]
          · intro d' _ hd'; simp [swapLastDataUnitary, hd']
          · simp
        · intro l' _ hl'; refine Finset.sum_eq_zero fun d' _ => by simp [swapLastDataUnitary, hl']
        · simp
      · intro w' _ hw'; refine Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun d' _ =>
          by simp [swapLastDataUnitary, hw']
      · simp
    · intro r' _ hr'; refine Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun l' _ =>
        Finset.sum_eq_zero fun d' _ => by simp [swapLastDataUnitary, hr']
    · simp
  rw [hsw_l, hsw_r]
  simp only [reindexMat, liftCtrlMatrix, Matrix.of_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
  by_cases hr : r₁ = r₂ <;> by_cases hl : l₁ = l₂ <;> simp [hr, hl]

/-- Permutation unitary matrix of an involutive bijection `f : α → α`. -/
private def involPermMat {α : Type} [DecidableEq α] (f : α → α) : Matrix α α ℂ :=
  Matrix.of fun p q => if f p = q then 1 else 0

private lemma involPermMat_unitary {α : Type} [Fintype α] [DecidableEq α]
    (f : α → α) (hf : Function.Involutive f) :
    involPermMat f ∈ Matrix.unitaryGroup α ℂ := by
  have hHerm : (involPermMat f)ᴴ = involPermMat f := by
    ext p q
    simp only [involPermMat, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hiff : f q = p ↔ f p = q := ⟨fun h => by rw [← h, hf q], fun h => by rw [← h, hf p]⟩
    by_cases h : f p = q
    · simp [h, hiff.mpr h]
    · have h' : f q ≠ p := fun hc => h (hiff.mp hc)
      simp [h, h']
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hHerm]
  ext p q
  simp only [Matrix.mul_apply, involPermMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (f p)]
  · simp only [↓reduceIte, one_mul, hf p]
  · intro r _ hr; simp [Ne.symm hr]
  · simp

private lemma involPermMat_mulVec {α : Type} [Fintype α] [DecidableEq α]
    (f : α → α) (v : α → ℂ) (p : α) :
    (involPermMat f *ᵥ v) p = v (f p) := by
  simp only [Matrix.mulVec, dotProduct, involPermMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f p)]
  · simp
  · intro q _ hq; simp [Ne.symm hq]
  · simp

/-- Work register for Stage 2A: `(runs, copies, dummies, scratch)`. -/
private abbrev Stage2AWork (CalRuns : Type) (S_max a_H n : ℕ) : Type :=
  CalRuns × (Fin S_max → Qubit × QubitVec a_H × QubitVec n) × (Fin S_max → QubitVec n) × QubitVec a_H

private def stage2AIsInit {CalRuns : Type} (rOf N_max : CalRuns → ℕ) (step : ℕ) (runs : CalRuns) : Bool :=
  decide (step / (rOf runs + 1) < N_max runs ∧ step % (rOf runs + 1) = 0)

private def stage2AIsGrov {CalRuns : Type} (rOf N_max : CalRuns → ℕ) (step : ℕ) (runs : CalRuns) : Bool :=
  decide (step / (rOf runs + 1) < N_max runs ∧ 0 < step % (rOf runs + 1))

private def stage2ATargetSlot {CalRuns : Type} {S_max : ℕ} (rOf : CalRuns → ℕ)
    (step : Fin S_max) (runs : CalRuns) : Fin S_max :=
  if h : step.val / (rOf runs + 1) < S_max then ⟨step.val / (rOf runs + 1), h⟩ else step

/-- Generic `0`-query block-diagonal unitary applying `K` on `copies[targetSlot runs]` when
    `stage2AIsInit rOf N_max step.val runs = true`, and `I` otherwise! -/
private def stage2AInitSlotOp {CalRuns : Type} [DecidableEq CalRuns] {a_H n : ℕ} (S_max : ℕ)
    (rOf N_max : CalRuns → ℕ) (step : Fin S_max)
    (K : Matrix (Qubit × QubitVec a_H × QubitVec n) (Qubit × QubitVec a_H × QubitVec n) ℂ) :
    Matrix (Stage2AWork CalRuns S_max a_H n × QubitVec n)
           (Stage2AWork CalRuns S_max a_H n × QubitVec n) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 ∧ p.1.2.2 = q.1.2.2 ∧ p.2 = q.2 then
      if stage2AIsInit rOf N_max step.val p.1.1 then
        let c := stage2ATargetSlot rOf step p.1.1
        if ∀ c' ≠ c, p.1.2.1 c' = q.1.2.1 c' then K (p.1.2.1 c) (q.1.2.1 c) else 0
      else if p.1.2.1 = q.1.2.1 then 1 else 0
    else 0

private lemma stage2AInitSlotOp_unitary {CalRuns : Type} [Fintype CalRuns] [DecidableEq CalRuns]
    {a_H n : ℕ} (S_max : ℕ) (rOf N_max : CalRuns → ℕ) (step : Fin S_max)
    (K : Matrix (Qubit × QubitVec a_H × QubitVec n) (Qubit × QubitVec a_H × QubitVec n) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Qubit × QubitVec a_H × QubitVec n) ℂ) :
    stage2AInitSlotOp S_max rOf N_max step K ∈
      Matrix.unitaryGroup (Stage2AWork CalRuns S_max a_H n × QubitVec n) ℂ := by
  have hK1 : K * Kᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hK; rwa [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨⟨r₁, cp₁, dm₁, sc₁⟩, d₁⟩ ⟨⟨r₂, cp₂, dm₂, sc₂⟩, d₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single r₁]
  · by_cases hbase : r₁ = r₂ ∧ dm₁ = dm₂ ∧ sc₁ = sc₂ ∧ d₁ = d₂
    · rcases hbase with ⟨rfl, rfl, rfl, rfl⟩
      have hcollapse : ∀ cp : Fin S_max → Qubit × QubitVec a_H × QubitVec n,
          (∑ dm : Fin S_max → QubitVec n, ∑ sc : QubitVec a_H, ∑ d : QubitVec n,
            stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₁, dm₁, sc₁), d₁) ((r₁, cp, dm, sc), d) *
            star (stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₂, dm₁, sc₁), d₁) ((r₁, cp, dm, sc), d))) =
          stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₁, dm₁, sc₁), d₁) ((r₁, cp, dm₁, sc₁), d₁) *
          star (stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₂, dm₁, sc₁), d₁) ((r₁, cp, dm₁, sc₁), d₁)) := by
        intro cp
        rw [Finset.sum_eq_single dm₁]
        · rw [Finset.sum_eq_single sc₁]
          · rw [Finset.sum_eq_single d₁]
            · intro d _ hd; simp [stage2AInitSlotOp, Ne.symm hd]
            · simp
          · intro sc _ hsc; refine Finset.sum_eq_zero fun _ _ => by simp [stage2AInitSlotOp, Ne.symm hsc]
          · simp
        · intro dm _ hdm; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            by simp [stage2AInitSlotOp, Ne.symm hdm]
        · simp
      simp_rw [hcollapse]
      cases hi : stage2AIsInit rOf N_max step.val r₁
      · have hterm : ∀ cp,
            stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₁, dm₁, sc₁), d₁) ((r₁, cp, dm₁, sc₁), d₁) *
            star (stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₂, dm₁, sc₁), d₁) ((r₁, cp, dm₁, sc₁), d₁)) =
            (if cp₁ = cp then (1 : ℂ) else 0) * star (if cp₂ = cp then (1 : ℂ) else 0) := fun cp => by
          simp [stage2AInitSlotOp, hi]
        simp_rw [hterm]
        rw [Finset.sum_eq_single cp₁]
        · by_cases hcp : cp₁ = cp₂
          · subst hcp; simp
          · simp [hcp, Ne.symm hcp]
        · intro cp _ hcp; simp [Ne.symm hcp]
        · simp
      · let c := stage2ATargetSlot rOf step r₁
        by_cases hrest : ∀ c' ≠ c, cp₁ c' = cp₂ c'
        · let fUpd : Qubit × QubitVec a_H × QubitVec n → (Fin S_max → Qubit × QubitVec a_H × QubitVec n) :=
            fun q => Function.update cp₁ c q
          have hf_inj : Function.Injective fUpd := fun a b h => by
            have := congrFun h c; simpa [fUpd] using this
          have hsub : (∑ cp ∈ Finset.univ.image fUpd,
                stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₁, dm₁, sc₁), d₁) ((r₁, cp, dm₁, sc₁), d₁) *
                star (stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₂, dm₁, sc₁), d₁) ((r₁, cp, dm₁, sc₁), d₁))) =
              ∑ cp : Fin S_max → Qubit × QubitVec a_H × QubitVec n,
                stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₁, dm₁, sc₁), d₁) ((r₁, cp, dm₁, sc₁), d₁) *
                star (stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₂, dm₁, sc₁), d₁) ((r₁, cp, dm₁, sc₁), d₁)) := by
            refine Finset.sum_subset (Finset.subset_univ _) fun cp _ hcp => ?_
            by_cases hm : ∀ c' ≠ c, cp₁ c' = cp c'
            · exfalso; apply hcp
              refine Finset.mem_image.mpr ⟨cp c, Finset.mem_univ _, ?_⟩
              funext c'; by_cases hc : c' = c
              · subst hc; simp [fUpd]
              · simp [fUpd, Function.update_of_ne hc, hm c' hc]
            · simp [stage2AInitSlotOp, hi, c, hm]
          rw [← hsub, Finset.sum_image (fun a _ b _ h => hf_inj h)]
          have hterm : ∀ q : Qubit × QubitVec a_H × QubitVec n,
              stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₁, dm₁, sc₁), d₁) ((r₁, fUpd q, dm₁, sc₁), d₁) *
              star (stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₂, dm₁, sc₁), d₁) ((r₁, fUpd q, dm₁, sc₁), d₁)) =
              K (cp₁ c) q * Kᴴ q (cp₂ c) := fun q => by
            have h1 : ∀ c' ≠ c, cp₁ c' = fUpd q c' := fun c' hc' => by simp [fUpd, Function.update_of_ne hc']
            have h2 : ∀ c' ≠ c, cp₂ c' = fUpd q c' := fun c' hc' => by
              rw [← hrest c' hc']; exact h1 c' hc'
            have he1 : stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₁, dm₁, sc₁), d₁) ((r₁, fUpd q, dm₁, sc₁), d₁) =
                K (cp₁ c) q := by
              change (if r₁ = r₁ ∧ (dm₁, sc₁) = (dm₁, sc₁) ∧ d₁ = d₁ then
                if stage2AIsInit rOf N_max step.val r₁ = true then
                  if ∀ c' ≠ c, cp₁ c' = fUpd q c' then K (cp₁ c) (fUpd q c) else 0
                else _ else 0) = _
              rw [ite_eq_left_iff.mpr (fun h => (h ⟨rfl, rfl, rfl⟩).elim),
                hi, ite_eq_left_iff.mpr (fun h => (h rfl).elim),
                ite_eq_left_iff.mpr (fun h => (h h1).elim)]
              simp [fUpd]
            have he2 : stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₂, dm₁, sc₁), d₁) ((r₁, fUpd q, dm₁, sc₁), d₁) =
                K (cp₂ c) q := by
              change (if r₁ = r₁ ∧ (dm₁, sc₁) = (dm₁, sc₁) ∧ d₁ = d₁ then
                if stage2AIsInit rOf N_max step.val r₁ = true then
                  if ∀ c' ≠ c, cp₂ c' = fUpd q c' then K (cp₂ c) (fUpd q c) else 0
                else _ else 0) = _
              rw [ite_eq_left_iff.mpr (fun h => (h ⟨rfl, rfl, rfl⟩).elim),
                hi, ite_eq_left_iff.mpr (fun h => (h rfl).elim),
                ite_eq_left_iff.mpr (fun h => (h h2).elim)]
              simp [fUpd]
            rw [he1, he2]; rfl
          simp_rw [hterm]
          have hmul := congrFun₂ hK1 (cp₁ c) (cp₂ c)
          simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
          rw [hmul]
          by_cases hcq : cp₁ c = cp₂ c
          · have hcp_eq : cp₁ = cp₂ := funext fun c' => by
              by_cases hc : c' = c
              · subst hc; exact hcq
              · exact hrest c' hc
            simp [hcp_eq]
          · have hcp_ne : cp₁ ≠ cp₂ := fun h => hcq (congrFun h c)
            simp [hcq, hcp_ne]
        · have hcp_ne : cp₁ ≠ cp₂ := fun h => hrest (by subst h; exact fun _ _ => rfl)
          have hzero : (∑ cp : Fin S_max → Qubit × QubitVec a_H × QubitVec n,
                stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₁, dm₁, sc₁), d₁) ((r₁, cp, dm₁, sc₁), d₁) *
                star (stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₂, dm₁, sc₁), d₁) ((r₁, cp, dm₁, sc₁), d₁))) = 0 := by
            refine Finset.sum_eq_zero fun cp _ => ?_
            by_cases h1 : ∀ c' ≠ c, cp₁ c' = cp c'
            · have h2 : ¬ ∀ c' ≠ c, cp₂ c' = cp c' := fun h2 =>
                hrest fun c' hc' => (h1 c' hc').trans (h2 c' hc').symm
              simp [stage2AInitSlotOp, hi, c, h2]
            · simp [stage2AInitSlotOp, hi, c, h1]
          rw [hzero]; simp [hcp_ne]
    · have hzero : (∑ cp : Fin S_max → Qubit × QubitVec a_H × QubitVec n,
            ∑ dm : Fin S_max → QubitVec n, ∑ sc : QubitVec a_H, ∑ d : QubitVec n,
              stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₁, dm₁, sc₁), d₁) ((r₁, cp, dm, sc), d) *
              star (stage2AInitSlotOp S_max rOf N_max step K ((r₂, cp₂, dm₂, sc₂), d₂) ((r₁, cp, dm, sc), d))) = 0 := by
        refine Finset.sum_eq_zero fun cp _ => Finset.sum_eq_zero fun dm _ =>
          Finset.sum_eq_zero fun sc _ => Finset.sum_eq_zero fun d _ => ?_
        by_cases h1 : dm₁ = dm ∧ sc₁ = sc ∧ d₁ = d
        · rcases h1 with ⟨rfl, rfl, rfl⟩
          have h2 : ¬ (r₂ = r₁ ∧ (dm₂, sc₂) = (dm₁, sc₁) ∧ d₂ = d₁) := by
            intro ⟨hr, hds2, hd⟩; rcases Prod.mk.inj hds2 with ⟨hdm, hsc⟩
            exact hbase ⟨hr.symm, hdm.symm, hsc.symm, hd.symm⟩
          have h0 : stage2AInitSlotOp S_max rOf N_max step K ((r₂, cp₂, dm₂, sc₂), d₂) ((r₁, cp, dm₁, sc₁), d₁) = 0 := by
            dsimp only [stage2AInitSlotOp, Matrix.of_apply]
            exact ite_eq_right_iff.mpr fun h => (h2 h).elim
          rw [h0, star_zero, mul_zero]
        · have h1' : ¬ (r₁ = r₁ ∧ (dm₁, sc₁) = (dm, sc) ∧ d₁ = d) := by
            intro ⟨_, hds, hd⟩; rcases Prod.mk.inj hds with ⟨hdm, hsc⟩
            exact h1 ⟨hdm, hsc, hd⟩
          have h0 : stage2AInitSlotOp S_max rOf N_max step K ((r₁, cp₁, dm₁, sc₁), d₁) ((r₁, cp, dm, sc), d) = 0 := by
            dsimp only [stage2AInitSlotOp, Matrix.of_apply]
            exact ite_eq_right_iff.mpr fun h => (h1' h).elim
          rw [h0, zero_mul]
      rw [hzero]
      symm
      refine ite_eq_right_iff.mpr fun h => ?_
      exact (hbase ⟨h.1.1, h.1.2.2.1, h.1.2.2.2, h.2⟩).elim
  · intro r _ hr
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [stage2AInitSlotOp, Ne.symm hr]
  · simp

private lemma stage2AInitSlotOp_mulVec {CalRuns : Type} [Fintype CalRuns] [DecidableEq CalRuns]
    {a_H n : ℕ} (S_max : ℕ) (rOf N_max : CalRuns → ℕ) (step : Fin S_max)
    (K : Matrix (Qubit × QubitVec a_H × QubitVec n) (Qubit × QubitVec a_H × QubitVec n) ℂ)
    (v : Stage2AWork CalRuns S_max a_H n × QubitVec n → ℂ)
    (runs : CalRuns) (cp : Fin S_max → Qubit × QubitVec a_H × QubitVec n)
    (dm : Fin S_max → QubitVec n) (sc : QubitVec a_H) (d : QubitVec n) :
    (stage2AInitSlotOp S_max rOf N_max step K *ᵥ v) ((runs, cp, dm, sc), d) =
      if stage2AIsInit rOf N_max step.val runs then
        let c := stage2ATargetSlot rOf step runs
        ∑ q : Qubit × QubitVec a_H × QubitVec n,
          K (cp c) q * v ((runs, Function.update cp c q, dm, sc), d)
      else v ((runs, cp, dm, sc), d) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single runs]
  · have htail : ∀ cp₀,
        (∑ dm₀ : Fin S_max → QubitVec n, ∑ sc₀ : QubitVec a_H, ∑ d₀ : QubitVec n,
          stage2AInitSlotOp S_max rOf N_max step K ((runs, cp, dm, sc), d) ((runs, cp₀, dm₀, sc₀), d₀) *
            v ((runs, cp₀, dm₀, sc₀), d₀)) =
        stage2AInitSlotOp S_max rOf N_max step K ((runs, cp, dm, sc), d) ((runs, cp₀, dm, sc), d) *
          v ((runs, cp₀, dm, sc), d) := fun cp₀ => by
      rw [Finset.sum_eq_single dm]
      · rw [Finset.sum_eq_single sc]
        · rw [Finset.sum_eq_single d]
          · intro d₀ _ hd₀; simp [stage2AInitSlotOp, Ne.symm hd₀]
          · simp
        · intro sc₀ _ hsc₀; refine Finset.sum_eq_zero fun _ _ => by simp [stage2AInitSlotOp, Ne.symm hsc₀]
        · simp
      · intro dm₀ _ hdm₀; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          by simp [stage2AInitSlotOp, Ne.symm hdm₀]
      · simp
    simp_rw [htail]
    cases hi : stage2AIsInit rOf N_max step.val runs
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single cp]
      · simp [stage2AInitSlotOp, hi]
      · intro cp₀ _ hcp₀; simp [stage2AInitSlotOp, hi, Ne.symm hcp₀]
      · simp
    · simp only [↓reduceIte]
      let c := stage2ATargetSlot rOf step runs
      let fUpd : Qubit × QubitVec a_H × QubitVec n → (Fin S_max → Qubit × QubitVec a_H × QubitVec n) :=
        fun q => Function.update cp c q
      have hf_inj : Function.Injective fUpd := fun a b h => by
        have := congrFun h c; simpa [fUpd] using this
      have hsub : (∑ cp₀ ∈ Finset.univ.image fUpd,
            stage2AInitSlotOp S_max rOf N_max step K ((runs, cp, dm, sc), d) ((runs, cp₀, dm, sc), d) *
              v ((runs, cp₀, dm, sc), d)) =
          ∑ cp₀ : Fin S_max → Qubit × QubitVec a_H × QubitVec n,
            stage2AInitSlotOp S_max rOf N_max step K ((runs, cp, dm, sc), d) ((runs, cp₀, dm, sc), d) *
              v ((runs, cp₀, dm, sc), d) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun cp₀ _ hcp₀ => ?_
        by_cases hm : ∀ c' ≠ c, cp c' = cp₀ c'
        · exfalso; apply hcp₀
          refine Finset.mem_image.mpr ⟨cp₀ c, Finset.mem_univ _, ?_⟩
          funext c'; by_cases hc : c' = c
          · subst hc; simp [fUpd]
          · simp [fUpd, Function.update_of_ne hc, hm c' hc]
        · simp [stage2AInitSlotOp, hi, c, hm]
      have himg : (∑ cp₀ ∈ Finset.univ.image fUpd,
            stage2AInitSlotOp S_max rOf N_max step K ((runs, cp, dm, sc), d) ((runs, cp₀, dm, sc), d) *
              v ((runs, cp₀, dm, sc), d)) =
          ∑ q : Qubit × QubitVec a_H × QubitVec n,
            stage2AInitSlotOp S_max rOf N_max step K ((runs, cp, dm, sc), d) ((runs, fUpd q, dm, sc), d) *
              v ((runs, fUpd q, dm, sc), d) :=
        Finset.sum_image (fun a _ b _ h => hf_inj h)
      rw [← hsub, himg]
      have hsum_q : (∑ q : Qubit × QubitVec a_H × QubitVec n,
            stage2AInitSlotOp S_max rOf N_max step K ((runs, cp, dm, sc), d) ((runs, fUpd q, dm, sc), d) *
              v ((runs, fUpd q, dm, sc), d)) =
          ∑ q : Qubit × QubitVec a_H × QubitVec n,
            K (cp c) q * v ((runs, Function.update cp c q, dm, sc), d) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have h1 : ∀ c' ≠ c, cp c' = fUpd q c' := fun c' hc' => by simp [fUpd, Function.update_of_ne hc']
        have he : stage2AInitSlotOp S_max rOf N_max step K ((runs, cp, dm, sc), d) ((runs, fUpd q, dm, sc), d) =
            K (cp c) q := by
          change (if runs = runs ∧ (dm, sc) = (dm, sc) ∧ d = d then
            if stage2AIsInit rOf N_max step.val runs = true then
              if ∀ c' ≠ c, cp c' = fUpd q c' then K (cp c) (fUpd q c) else 0
            else _ else 0) = _
          rw [ite_eq_left_iff.mpr (fun h => (h ⟨rfl, rfl, rfl⟩).elim),
            hi, ite_eq_left_iff.mpr (fun h => (h rfl).elim),
            ite_eq_left_iff.mpr (fun h => (h h1).elim)]
          simp [fUpd]
        rw [he]
      rw [hsum_q]
      simp only [Fintype.sum_prod_type, c]
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [stage2AInitSlotOp, Ne.symm hr']
  · simp

private def stage2ASwapInitFun {CalRuns : Type} {a_H n : ℕ} {S_max : ℕ}
    (rOf N_max : CalRuns → ℕ) (step : Fin S_max) :
    Stage2AWork CalRuns S_max a_H n × QubitVec n → Stage2AWork CalRuns S_max a_H n × QubitVec n :=
  fun ⟨⟨runs, copies, dum, scr⟩, d⟩ =>
    if stage2AIsInit rOf N_max step.val runs then
      let c := stage2ATargetSlot rOf step runs
      let old := copies c
      ((runs, Function.update copies c (old.1, old.2.1, d), dum, scr), old.2.2)
    else
      ((runs, copies, Function.update dum step d, scr), dum step)

private lemma stage2ASwapInitFun_involutive {CalRuns : Type} {a_H n S_max : ℕ}
    (rOf N_max : CalRuns → ℕ) (step : Fin S_max) :
    Function.Involutive (stage2ASwapInitFun (a_H := a_H) (n := n) rOf N_max step) := by
  rintro ⟨⟨runs, copies, dum, scr⟩, d⟩
  cases hi : stage2AIsInit rOf N_max step.val runs
  · simp only [stage2ASwapInitFun, hi, Bool.false_eq_true, ↓reduceIte, Function.update_self]
    have hd : Function.update (Function.update dum step d) step (dum step) = dum := by
      funext s'; by_cases h : s' = step
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [hd]
  · simp only [stage2ASwapInitFun, hi, ↓reduceIte, Function.update_self]
    have hc : Function.update (Function.update copies (stage2ATargetSlot rOf step runs)
        ((copies (stage2ATargetSlot rOf step runs)).1, (copies (stage2ATargetSlot rOf step runs)).2.1, d))
        (stage2ATargetSlot rOf step runs) (copies (stage2ATargetSlot rOf step runs)) = copies := by
      funext c'; by_cases h : c' = stage2ATargetSlot rOf step runs
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [hc]

private def stage2ASwapGrovFun {CalRuns : Type} {a_H n S_max : ℕ}
    (rOf N_max : CalRuns → ℕ) (step : Fin S_max) :
    Stage2AWork CalRuns S_max a_H n × QubitVec n → Stage2AWork CalRuns S_max a_H n × QubitVec n :=
  fun ⟨⟨runs, copies, dum, scr⟩, d⟩ =>
    if stage2AIsGrov rOf N_max step.val runs then
      let c := stage2ATargetSlot rOf step runs
      let old := copies c
      ((runs, Function.update copies c (old.1, scr, d), dum, old.2.1), old.2.2)
    else
      ((runs, copies, dum, scr), d)

private lemma stage2ASwapGrovFun_involutive {CalRuns : Type} {a_H n S_max : ℕ}
    (rOf N_max : CalRuns → ℕ) (step : Fin S_max) :
    Function.Involutive (stage2ASwapGrovFun (a_H := a_H) (n := n) rOf N_max step) := by
  rintro ⟨⟨runs, copies, dum, scr⟩, d⟩
  cases hg : stage2AIsGrov rOf N_max step.val runs
  · simp [stage2ASwapGrovFun, hg]
  · simp only [stage2ASwapGrovFun, hg, ↓reduceIte, Function.update_self]
    have hc : Function.update (Function.update copies (stage2ATargetSlot rOf step runs)
        ((copies (stage2ATargetSlot rOf step runs)).1, scr, d))
        (stage2ATargetSlot rOf step runs) (copies (stage2ATargetSlot rOf step runs)) = copies := by
      funext c'; by_cases h : c' = stage2ATargetSlot rOf step runs
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [hc]

private lemma stage2A_K_flagH_unitary (a_H n : ℕ) :
    (hadamardQubit ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)) ∈
      Matrix.unitaryGroup (Qubit × QubitVec a_H × QubitVec n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hH := (Matrix.mem_unitaryGroup_iff).mp hadamardQubit_unitary
  rw [Matrix.star_eq_conjTranspose] at hH
  rw [hH, Matrix.one_kronecker_one]

private def stage2A_K_initUH {a_H n : ℕ}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ) :
    Matrix (Qubit × QubitVec a_H × QubitVec n) (Qubit × QubitVec a_H × QubitVec n) ℂ :=
  reindexMat (Equiv.prodAssoc Qubit (QubitVec a_H) (QubitVec n))
    (liftCtrlMatrix (fun b : Qubit => decide (b = 1)) U_H)

private lemma stage2A_K_initUH_unitary {a_H n : ℕ}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ) :
    stage2A_K_initUH U_H ∈ Matrix.unitaryGroup (Qubit × QubitVec a_H × QubitVec n) ℂ :=
  reindexMat_unitary _ (liftCtrlMatrix_unitary (fun b : Qubit => decide (b = 1)) hU_H)

/-- Exact single-tick uncontrolled Stage-2A step on `Stage2AWork CalRuns S_max a_H n`
    plus live data `QubitVec n` (EXACTLY 5 uncontrolled queries: `1 callU + 4 ctrl-Grover`). -/
private def stage2ATickSteps {CalRuns : Type} [Fintype CalRuns] [DecidableEq CalRuns]
    {a_H n : ℕ} (S_max : ℕ)
    (rOf N_max : CalRuns → ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (step : Fin S_max) :
    List (UncontrolledAbstractStep (Stage2AWork CalRuns S_max a_H n) n) :=
  let U_flagH := stage2AInitSlotOp S_max rOf N_max step
    (hadamardQubit ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ))
  let hU_flagH := stage2AInitSlotOp_unitary S_max rOf N_max step _ (stage2A_K_flagH_unitary a_H n)
  let U_swapInit := involPermMat (stage2ASwapInitFun (a_H := a_H) (n := n) rOf N_max step)
  let hU_swapInit := involPermMat_unitary _ (stage2ASwapInitFun_involutive rOf N_max step)
  let U_initUH := stage2AInitSlotOp S_max rOf N_max step (stage2A_K_initUH U_H)
  let hU_initUH := stage2AInitSlotOp_unitary S_max rOf N_max step _ (stage2A_K_initUH_unitary U_H hU_H)
  let U_swapGrov := involPermMat (stage2ASwapGrovFun (a_H := a_H) (n := n) rOf N_max step)
  let hU_swapGrov := involPermMat_unitary _ (stage2ASwapGrovFun_involutive rOf N_max step)
  let C_grov := CalRuns × (Fin S_max → Qubit × QubitVec a_H × QubitVec n) × (Fin S_max → QubitVec n)
  let eGrov : C_grov × QubitVec a_H ≃ Stage2AWork CalRuns S_max a_H n :=
    { toFun := fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)
      invFun := fun q => ((q.1, q.2.1, q.2.2.1), q.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let grovCond : C_grov → Bool := fun p =>
    stage2AIsGrov rOf N_max step.val p.1 && decide ((p.2.1 (stage2ATargetSlot rOf step p.1)).1 = 1)
  ([ .localU U_flagH hU_flagH,
     .localU U_swapInit hU_swapInit,
     .callU,
     .localU U_swapInit hU_swapInit,
     .localU U_initUH hU_initUH,
     .localU U_swapGrov hU_swapGrov ] : List (UncontrolledAbstractStep (Stage2AWork CalRuns S_max a_H n) n)) ++
  UncontrolledAbstractStep.equivSteps eGrov (uncontrolledCtrlGroverSteps grovCond U_H hU_H) ++
  ([ .localU U_swapGrov hU_swapGrov ] : List (UncontrolledAbstractStep (Stage2AWork CalRuns S_max a_H n) n))

private lemma stage2ATickSteps_queryCount {CalRuns : Type} [Fintype CalRuns] [DecidableEq CalRuns]
    {a_H n : ℕ} (S_max : ℕ) (rOf N_max : CalRuns → ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ) (step : Fin S_max) :
    queryCount (stage2ATickSteps S_max rOf N_max U_H hU_H step) = 5 := by
  unfold stage2ATickSteps
  rw [queryCount_append, queryCount_append, UncontrolledAbstractStep.equivSteps_queryCount,
    uncontrolledCtrlGroverSteps_queryCount]
  rfl

private def stage2ACopyKet {a_H n : ℕ}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (ψ : Ket (QubitVec n)) (r N t c : ℕ) :
    Qubit × QubitVec a_H × QubitVec n → ℂ :=
  if c < N ∧ c * (r + 1) < t then
    (residualFlagAmpKet U_H hU_H ψ (min r (t - 1 - c * (r + 1)))).vec
  else
    (stdBasisKet (Qubit × QubitVec a_H × QubitVec n) 0).vec

private def stage2ADumKet {n : ℕ} (ψ : Ket (QubitVec n)) (r N t s : ℕ) : QubitVec n → ℂ :=
  if s < t ∧ ¬ (s / (r + 1) < N ∧ s % (r + 1) = 0) then ψ.vec
  else (stdBasisKet (QubitVec n) 0).vec

private def stage2AStateAt {CalRuns : Type} {a_H n : ℕ} (S_max : ℕ) (rOf N_max : CalRuns → ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (ψ : Ket (QubitVec n)) (coeff : CalRuns → ℂ) (t : ℕ) :
    Stage2AWork CalRuns S_max a_H n × QubitVec n → ℂ :=
  fun ⟨⟨runs, cp, dm, scr⟩, d⟩ =>
    if scr = 0 ∧ d = 0 then
      coeff runs *
      (∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ (rOf runs) (N_max runs) t c.val (cp c)) *
      (∏ s : Fin S_max, stage2ADumKet ψ (rOf runs) (N_max runs) t s.val (dm s))
    else 0

private lemma stage2ATick_init_part {CalRuns : Type} [Fintype CalRuns] [DecidableEq CalRuns]
    {a_H n : ℕ} (S_max : ℕ) (rOf N_max : CalRuns → ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (step : Fin S_max) (coeff : CalRuns → ℂ) :
    let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
    let v0 := stage2AStateAt S_max rOf N_max U_H hU_H ψ coeff step.val
    let U_flagH := stage2AInitSlotOp S_max rOf N_max step
      (hadamardQubit ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ))
    let U_swapInit := involPermMat (stage2ASwapInitFun (a_H := a_H) (n := n) rOf N_max step)
    let U_initUH := stage2AInitSlotOp S_max rOf N_max step (stage2A_K_initUH U_H)
    let v5 := U_initUH *ᵥ (U_swapInit *ᵥ
      (((1 : Matrix (Stage2AWork CalRuns S_max a_H n) _ ℂ) ⊗ₖ U_prep) *ᵥ (U_swapInit *ᵥ (U_flagH *ᵥ v0))))
    ∀ (runs : CalRuns) (cp : Fin S_max → Qubit × QubitVec a_H × QubitVec n)
      (dm : Fin S_max → QubitVec n) (sc : QubitVec a_H) (d : QubitVec n),
      v5 ((runs, cp, dm, sc), d) =
        if stage2AIsInit rOf N_max step.val runs then
          stage2AStateAt S_max rOf N_max U_H hU_H ψ coeff (step.val + 1) ((runs, cp, dm, sc), d)
        else if sc = 0 ∧ d = 0 then
          coeff runs *
          (∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ (rOf runs) (N_max runs) step.val c.val (cp c)) *
          (∏ s : Fin S_max, stage2ADumKet ψ (rOf runs) (N_max runs) (step.val + 1) s.val (dm s))
        else 0 := by
  intro ψ v0 U_flagH U_swapInit U_initUH v5 runs cp dm sc d
  have hψ_entry : ∀ x : QubitVec n, ψ.vec x = U_prep x 0 := fun x => by
    change (U_prep *ᵥ (stdBasisKet (QubitVec n) 0).vec) x = _
    simp only [Matrix.mulVec, dotProduct, stdBasisKet]
    rw [Finset.sum_eq_single (0 : QubitVec n)]
    · simp
    · intro q _ hq; simp [hq]
    · simp
  set r := rOf runs
  set N := N_max runs
  set c_t := step.val / (r + 1)
  set j_t := step.val % (r + 1)
  have hdiv_mod : c_t * (r + 1) + j_t = step.val := by
    have := Nat.div_add_mod step.val (r + 1); dsimp only [c_t, j_t]; linarith
  have hc_lt_S : c_t < S_max := lt_of_le_of_lt (Nat.div_le_self _ _) step.isLt
  set cIdx : Fin S_max := ⟨c_t, hc_lt_S⟩
  have htar : stage2ATargetSlot rOf step runs = cIdx := by
    dsimp only [stage2ATargetSlot]
    split_ifs with h
    · rfl
    · exact absurd hc_lt_S h
  have hU_mv : ∀ (w₀ : Stage2AWork CalRuns S_max a_H n) (x₀ : QubitVec n)
      (v : Stage2AWork CalRuns S_max a_H n × QubitVec n → ℂ),
      (((1 : Matrix (Stage2AWork CalRuns S_max a_H n) _ ℂ) ⊗ₖ U_prep) *ᵥ v) (w₀, x₀) =
        ∑ x₁ : QubitVec n, U_prep x₀ x₁ * v (w₀, x₁) := fun w₀ x₀ v => by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single w₀]
    · simp [Matrix.kroneckerMap_apply]
    · intro w₁ _ hw₁
      refine Finset.sum_eq_zero fun x₁ _ => by
        simp [Matrix.kroneckerMap_apply, Ne.symm hw₁]
    · simp
  cases hi : stage2AIsInit rOf N_max step.val runs
  · have hni : ¬ (c_t < N ∧ j_t = 0) := by
      intro h; have : stage2AIsInit rOf N_max step.val runs = true := decide_eq_true h
      rw [hi] at this; exact Bool.false_ne_true this
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (U_initUH *ᵥ _) _ = _
    rw [stage2AInitSlotOp_mulVec, hi]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [involPermMat_mulVec]
    simp only [stage2ASwapInitFun, hi, Bool.false_eq_true, ↓reduceIte]
    rw [hU_mv]
    have hstep_term : ∀ x₁ : QubitVec n,
        U_prep (dm step) x₁ *
          (U_swapInit *ᵥ (U_flagH *ᵥ v0)) ((runs, cp, Function.update dm step d, sc), x₁) =
        U_prep (dm step) x₁ * v0 ((runs, cp, Function.update dm step x₁, sc), d) := fun x₁ => by
      rw [involPermMat_mulVec]
      simp only [stage2ASwapInitFun, hi, Bool.false_eq_true, ↓reduceIte, Function.update_self]
      rw [stage2AInitSlotOp_mulVec, hi]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hupd : Function.update (Function.update dm step d) step x₁ = Function.update dm step x₁ := by
        funext s'; by_cases h : s' = step
        · subst h; simp
        · simp [Function.update_of_ne h]
      rw [hupd]
    rw [Finset.sum_congr rfl fun x₁ _ => hstep_term x₁]
    by_cases hsd : sc = 0 ∧ d = 0
    · rcases hsd with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (0 : QubitVec n)]
      · simp only [v0, stage2AStateAt, and_self, ↓reduceIte]
        have hprod :
            U_prep (dm step) 0 *
              (∏ s : Fin S_max, stage2ADumKet ψ r N step.val s.val (Function.update dm step 0 s)) =
            ∏ s : Fin S_max, stage2ADumKet ψ r N (step.val + 1) s.val (dm s) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ step),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ step)]
          have her : (∏ s ∈ Finset.univ.erase step,
              stage2ADumKet ψ r N step.val s.val (Function.update dm step 0 s)) =
            ∏ s ∈ Finset.univ.erase step, stage2ADumKet ψ r N (step.val + 1) s.val (dm s) :=
            Finset.prod_congr rfl fun s hs => by
              have hne := Finset.ne_of_mem_erase hs
              rw [Function.update_of_ne hne]
              have hne_v : s.val ≠ step.val := fun h => hne (Fin.ext h)
              have hiff : s.val < step.val ↔ s.val < step.val + 1 := by omega
              simp [stage2ADumKet, hiff]
          rw [her, Function.update_self]
          have h0 : stage2ADumKet ψ r N step.val step.val 0 = 1 := by simp [stage2ADumKet, stdBasisKet]
          have h1 : stage2ADumKet ψ r N (step.val + 1) step.val (dm step) = U_prep (dm step) 0 := by
            simp only [stage2ADumKet, Nat.lt_succ_self, true_and, c_t, j_t, hni, not_false_eq_true,
              ↓reduceIte, hψ_entry]
          rw [h0, h1, one_mul]
        calc U_prep (dm step) 0 *
              (coeff runs * (∏ c, stage2ACopyKet U_H hU_H ψ r N step.val c.val (cp c)) *
                ∏ s, stage2ADumKet ψ r N step.val s.val (Function.update dm step 0 s))
            = coeff runs * (∏ c, stage2ACopyKet U_H hU_H ψ r N step.val c.val (cp c)) *
                (U_prep (dm step) 0 *
                  ∏ s, stage2ADumKet ψ r N step.val s.val (Function.update dm step 0 s)) := by ac_rfl
          _ = _ := by rw [hprod]
      · intro x₁ _ hx₁
        have h0 : (∏ s : Fin S_max, stage2ADumKet ψ r N step.val s.val (Function.update dm step x₁ s)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ step) (by simp [stage2ADumKet, Function.update_self, stdBasisKet, hx₁])
        simp only [v0, stage2AStateAt, and_self, ↓reduceIte]
        change U_prep (dm step) x₁ *
          (coeff runs * (∏ c, stage2ACopyKet U_H hU_H ψ r N step.val c.val (cp c)) *
            ∏ s, stage2ADumKet ψ r N step.val s.val (Function.update dm step x₁ s)) = 0
        rw [h0, mul_zero, mul_zero]
      · simp
    · simp only [hsd, ↓reduceIte]
      exact Finset.sum_eq_zero fun x₁ _ => by simp [v0, stage2AStateAt, hsd]
  · have his : c_t < N ∧ j_t = 0 := of_decide_eq_true hi
    have hnot_lt : ¬ (cIdx.val * (r + 1) < step.val) := by
      change ¬ (c_t * (r + 1) < step.val); omega
    have hdm_eq : (∏ s : Fin S_max, stage2ADumKet ψ r N step.val s.val (dm s)) =
        ∏ s : Fin S_max, stage2ADumKet ψ r N (step.val + 1) s.val (dm s) :=
      Finset.prod_congr rfl fun s _ => by
        dsimp only [stage2ADumKet]
        by_cases hs : s.val = step.val
        · rw [hs]; simp [c_t, j_t, his]
        · have hiff : s.val < step.val ↔ s.val < step.val + 1 := by omega
          simp [hiff]
    have her_eq : (∏ c ∈ Finset.univ.erase cIdx, stage2ACopyKet U_H hU_H ψ r N step.val c.val (cp c)) =
        ∏ c ∈ Finset.univ.erase cIdx, stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c) :=
      Finset.prod_congr rfl fun c hc => by
        have hne : c.val ≠ c_t := fun h => Finset.ne_of_mem_erase hc (Fin.ext h)
        dsimp only [stage2ACopyKet]
        by_cases hlt : c.val < N ∧ c.val * (r + 1) < step.val
        · have hlt' : c.val < N ∧ c.val * (r + 1) < step.val + 1 := ⟨hlt.1, by omega⟩
          have hc_lt : c.val + 1 ≤ c_t := by
            by_contra hge; push Not at hge
            have hlt_c : c_t + 1 ≤ c.val := by omega
            have hm := Nat.mul_le_mul_right (r + 1) hlt_c
            rw [Nat.succ_mul] at hm
            have hj_lt' : j_t < r + 1 := Nat.mod_lt step.val (Nat.succ_pos r)
            omega
          have hmul : (c.val + 1) * (r + 1) ≤ c_t * (r + 1) := Nat.mul_le_mul_right _ hc_lt
          rw [Nat.succ_mul] at hmul
          have hm1 : min r (step.val - 1 - c.val * (r + 1)) = r := Nat.min_eq_left (by omega)
          have hm2 : min r (step.val - c.val * (r + 1)) = r := Nat.min_eq_left (by omega)
          simp only [hlt, hlt', Nat.add_sub_cancel, hm1, hm2]
        · have hlt' : ¬ (c.val < N ∧ c.val * (r + 1) < step.val + 1) := by
            intro ⟨h1, h2⟩; apply hlt; refine ⟨h1, ?_⟩
            by_contra hge
            have heq : c.val * (r + 1) = step.val := by omega
            have : c.val = c_t := by
              have hdiv := Nat.mul_div_cancel c.val (Nat.succ_pos r)
              rw [← hdiv, heq]
            exact hne this
          simp only [hlt, hlt', ↓reduceIte]
    have hv4_at : ∀ q : Qubit × QubitVec a_H × QubitVec n,
        (U_swapInit *ᵥ (((1 : Matrix (Stage2AWork CalRuns S_max a_H n) _ ℂ) ⊗ₖ U_prep) *ᵥ
          (U_swapInit *ᵥ (U_flagH *ᵥ v0)))) ((runs, Function.update cp cIdx q, dm, sc), d) =
        if sc = 0 ∧ d = 0 then
          coeff runs *
          ((if q.2.1 = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.vec q.2.2 else 0) *
            ∏ c ∈ Finset.univ.erase cIdx, stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c)) *
          ∏ s : Fin S_max, stage2ADumKet ψ r N (step.val + 1) s.val (dm s)
        else 0 := by
      intro q
      rw [involPermMat_mulVec]
      simp only [stage2ASwapInitFun, hi, ↓reduceIte, htar, Function.update_self]
      rw [hU_mv]
      have hterm_x : ∀ x₁ : QubitVec n,
          U_prep q.2.2 x₁ *
            (U_swapInit *ᵥ (U_flagH *ᵥ v0))
              ((runs, Function.update (Function.update cp cIdx q) cIdx (q.1, q.2.1, d), dm, sc), x₁) =
          if sc = 0 ∧ d = 0 ∧ q.2.1 = 0 ∧ x₁ = 0 then
            U_prep q.2.2 0 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (coeff runs *
                (∏ c ∈ Finset.univ.erase cIdx, stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c)) *
                ∏ s : Fin S_max, stage2ADumKet ψ r N (step.val + 1) s.val (dm s)))
          else 0 := fun x₁ => by
        rw [involPermMat_mulVec]
        simp only [stage2ASwapInitFun, hi, ↓reduceIte, htar, Function.update_self]
        rw [stage2AInitSlotOp_mulVec, hi]; simp only [↓reduceIte, htar, Function.update_self]
        by_cases hsd : sc = 0 ∧ d = 0
        · rcases hsd with ⟨rfl, rfl⟩
          rw [Finset.sum_eq_single (0 : Qubit × QubitVec a_H × QubitVec n)]
          · have hupd_eq : Function.update (Function.update (Function.update (Function.update cp cIdx q)
                cIdx (q.1, q.2.1, 0)) cIdx (q.1, q.2.1, x₁)) cIdx 0 = Function.update cp cIdx 0 := by
              funext c'; by_cases hc : c' = cIdx
              · subst hc; simp
              · simp [Function.update_of_ne hc]
            rw [hupd_eq]
            have h0_fst : (0 : Qubit × QubitVec a_H × QubitVec n).1 = 0 := rfl
            have h0_snd : (0 : Qubit × QubitVec a_H × QubitVec n).2 = (0, 0) := rfl
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, h0_fst, h0_snd,
              hadamardQubit_col0, v0, stage2AStateAt, and_self, ↓reduceIte]
            rw [← Finset.mul_prod_erase Finset.univ
              (fun c : Fin S_max => stage2ACopyKet U_H hU_H ψ r N step.val c.val (Function.update cp cIdx 0 c))
              (Finset.mem_univ cIdx), Function.update_self]
            have hc0 : stage2ACopyKet U_H hU_H ψ r N step.val cIdx.val 0 = 1 := by
              simp [stage2ACopyKet, hnot_lt, stdBasisKet]
            have her0 : (∏ c ∈ Finset.univ.erase cIdx,
                stage2ACopyKet U_H hU_H ψ r N step.val c.val (Function.update cp cIdx 0 c)) =
              ∏ c ∈ Finset.univ.erase cIdx, stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c) := by
              rw [← her_eq]
              exact Finset.prod_congr rfl fun c hc => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
            rw [hc0, one_mul, her0, hdm_eq]
            by_cases hax : q.2.1 = 0 ∧ x₁ = 0
            · rcases hax with ⟨ha, rfl⟩
              simp only [ha, and_self, ↓reduceIte, mul_one]
            · have hne_p : (q.2.1, x₁) ≠ ((0 : QubitVec a_H), (0 : QubitVec n)) := by
                intro h; exact hax ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
              simp only [hne_p, hax, true_and, ↓reduceIte, mul_zero, zero_mul]
          · intro q₀ _ hq₀
            have h0 : v0 ((runs, Function.update (Function.update (Function.update (Function.update cp cIdx q)
                cIdx (q.1, q.2.1, 0)) cIdx (q.1, q.2.1, x₁)) cIdx q₀, dm, 0), 0) = 0 := by
              simp only [v0, stage2AStateAt, and_self, ↓reduceIte]
              have hp0 : (∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ r N step.val c.val
                  (Function.update (Function.update (Function.update (Function.update cp cIdx q)
                    cIdx (q.1, q.2.1, 0)) cIdx (q.1, q.2.1, x₁)) cIdx q₀ c)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ cIdx) (by
                  simp [Function.update_self, stage2ACopyKet, hnot_lt, stdBasisKet, hq₀])
              change coeff runs *
                (∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ r N step.val c.val
                  (Function.update (Function.update (Function.update (Function.update cp cIdx q)
                    cIdx (q.1, q.2.1, 0)) cIdx (q.1, q.2.1, x₁)) cIdx q₀ c)) *
                (∏ s : Fin S_max, stage2ADumKet ψ r N step.val s.val (dm s)) = 0
              rw [hp0, mul_zero, zero_mul]
            rw [h0, mul_zero]
          · simp
        · have h0 : (∑ q₀ : Qubit × QubitVec a_H × QubitVec n,
              (hadamardQubit ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) _ ℂ)) (q.1, q.2.1, x₁) q₀ *
              v0 ((runs, Function.update (Function.update (Function.update (Function.update cp cIdx q)
                cIdx (q.1, q.2.1, d)) cIdx (q.1, q.2.1, x₁)) cIdx q₀, dm, sc), d)) = 0 :=
            Finset.sum_eq_zero fun q₀ _ => by simp [v0, stage2AStateAt, hsd]
          have hcond : ¬ (sc = 0 ∧ d = 0 ∧ q.2.1 = 0 ∧ x₁ = 0) := fun h => hsd ⟨h.1, h.2.1⟩
          rw [h0, mul_zero]
          symm
          exact ite_eq_right_iff.mpr fun h => (hcond h).elim
      rw [Finset.sum_congr rfl fun x₁ _ => hterm_x x₁]
      rw [Finset.sum_eq_single (0 : QubitVec n)]
      · by_cases hsd : sc = 0 ∧ d = 0
        · rcases hsd with ⟨rfl, rfl⟩
          by_cases ha : q.2.1 = 0
          · simp only [ha, and_self, ↓reduceIte, hψ_entry]; ac_rfl
          · simp [ha]
        · simp only [hsd, ↓reduceIte]
          exact ite_eq_right_iff.mpr fun h => (hsd ⟨h.1, h.2.1⟩).elim
      · intro x₁ _ hx₁; simp [hx₁]
      · simp
    simp only [↓reduceIte]
    change (U_initUH *ᵥ _) _ = _
    rw [stage2AInitSlotOp_mulVec, hi]; simp only [↓reduceIte, htar]
    rw [Finset.sum_congr rfl fun q _ => by rw [hv4_at q]]
    by_cases hsd : sc = 0 ∧ d = 0
    · rcases hsd with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, stage2AStateAt]
      change (∑ q : Qubit × QubitVec a_H × QubitVec n,
          stage2A_K_initUH U_H (cp cIdx) q *
            (coeff runs * ((if q.2.1 = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.vec q.2.2 else 0) *
              ∏ c ∈ Finset.univ.erase cIdx, stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c)) *
              ∏ s, stage2ADumKet ψ r N (step.val + 1) s.val (dm s))) =
        coeff runs * (∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c)) *
          ∏ s, stage2ADumKet ψ r N (step.val + 1) s.val (dm s)
      rw [← Finset.mul_prod_erase Finset.univ
        (fun c : Fin S_max => stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c))
        (Finset.mem_univ cIdx)]
      have hsum_q : (∑ q : Qubit × QubitVec a_H × QubitVec n,
            stage2A_K_initUH U_H (cp cIdx) q *
              (if q.2.1 = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.vec q.2.2 else 0)) =
          stage2ACopyKet U_H hU_H ψ r N (step.val + 1) cIdx.val (cp cIdx) := by
        have hlt1 : cIdx.val < N ∧ cIdx.val * (r + 1) < step.val + 1 := by
          change c_t < N ∧ c_t * (r + 1) < step.val + 1; omega
        have hmin0 : min r (step.val - cIdx.val * (r + 1)) = 0 := by
          change min r (step.val - c_t * (r + 1)) = 0; omega
        simp only [stage2ACopyKet, hlt1, and_self, ↓reduceIte, Nat.add_sub_cancel, hmin0,
          residualFlagAmpKet, pow_zero, Matrix.one_mulVec]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (cp cIdx).1]
        · rcases Fin.cases (motive := fun q : Qubit => q = 0 ∨ q = 1) (Or.inl rfl)
              (fun i => Or.inr (Fin.eq_zero i ▸ rfl)) (cp cIdx).1 with h0 | h1
          · rw [Finset.sum_eq_single (cp cIdx).2]
            · simp [stage2A_K_initUH, reindexMat, liftCtrlMatrix, h0, cleanStateVec]
            · intro ad _ had
              simp only [stage2A_K_initUH, reindexMat, liftCtrlMatrix, Matrix.of_apply,
                Equiv.prodAssoc_symm_apply, h0, zero_ne_one, decide_false, Bool.false_eq_true,
                ↓reduceIte]
              have hne_ad : ¬ ((cp cIdx).2.1 = ad.1 ∧ (cp cIdx).2.2 = ad.2) := fun h =>
                had (Prod.ext h.1.symm h.2.symm)
              simp only [hne_ad, ↓reduceIte, zero_mul]
            · simp
          · simp only [stage2A_K_initUH, reindexMat, liftCtrlMatrix, Matrix.of_apply,
              Equiv.prodAssoc_symm_apply, h1, decide_true, ↓reduceIte, Matrix.mulVec, dotProduct,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun ad _ => ?_
            by_cases ha : ad.1 = 0
            · have had0 : ad = (0, ad.2) := Prod.ext ha rfl
              have hcp_eta : ((cp cIdx).2.1, (cp cIdx).2.2) = (cp cIdx).2 := rfl
              rw [had0]
              simp only [cleanStateVec, ↓reduceIte, hcp_eta]
              ac_rfl
            · simp [cleanStateVec, ha]
        · intro b _ hb
          refine Finset.sum_eq_zero fun ad _ => by
            simp [stage2A_K_initUH, reindexMat, liftCtrlMatrix, Ne.symm hb]
        · simp
      calc ∑ q : Qubit × QubitVec a_H × QubitVec n,
            stage2A_K_initUH U_H (cp cIdx) q *
              (coeff runs * ((if q.2.1 = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.vec q.2.2 else 0) *
                ∏ c ∈ Finset.univ.erase cIdx, stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c)) *
                ∏ s, stage2ADumKet ψ r N (step.val + 1) s.val (dm s))
          = coeff runs *
              ((∑ q : Qubit × QubitVec a_H × QubitVec n,
                  stage2A_K_initUH U_H (cp cIdx) q *
                    (if q.2.1 = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.vec q.2.2 else 0)) *
                ∏ c ∈ Finset.univ.erase cIdx, stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c)) *
              ∏ s, stage2ADumKet ψ r N (step.val + 1) s.val (dm s) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ac_rfl
        _ = _ := by rw [hsum_q]
    · simp only [hsd, ↓reduceIte, stage2AStateAt, mul_zero, Finset.sum_const_zero]

private lemma stage2ATickSteps_action {CalRuns : Type} [Fintype CalRuns] [DecidableEq CalRuns]
    {a_H n : ℕ} (S_max : ℕ) (rOf N_max : CalRuns → ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (step : Fin S_max) (coeff : CalRuns → ℂ) :
    let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
    evalUnitary (stage2ATickSteps S_max rOf N_max U_H hU_H step) U_prep *ᵥ
      stage2AStateAt S_max rOf N_max U_H hU_H ψ coeff step.val =
    stage2AStateAt S_max rOf N_max U_H hU_H ψ coeff (step.val + 1) := by
  intro ψ
  funext ⟨⟨runs, cp, dm, scr⟩, d⟩
  set r := rOf runs
  set N := N_max runs
  set c_t := step.val / (r + 1)
  set j_t := step.val % (r + 1)
  have hdiv_mod : c_t * (r + 1) + j_t = step.val := by
    have := Nat.div_add_mod step.val (r + 1); dsimp only [c_t, j_t]; linarith
  have hj_lt : j_t < r + 1 := Nat.mod_lt step.val (Nat.succ_pos r)
  have hc_lt_S : c_t < S_max := lt_of_le_of_lt (Nat.div_le_self _ _) step.isLt
  set cIdx : Fin S_max := ⟨c_t, hc_lt_S⟩
  have htar : stage2ATargetSlot rOf step runs = cIdx := by
    dsimp only [stage2ATargetSlot]
    split_ifs with h
    · rfl
    · exact absurd hc_lt_S h
  have hv5 := stage2ATick_init_part S_max rOf N_max U_H hU_H U_prep hU step coeff
  let U_flagH := stage2AInitSlotOp S_max rOf N_max step
    (hadamardQubit ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ))
  let U_swapInit := involPermMat (stage2ASwapInitFun (a_H := a_H) (n := n) rOf N_max step)
  let U_initUH := stage2AInitSlotOp S_max rOf N_max step (stage2A_K_initUH U_H)
  let U_swapGrov := involPermMat (stage2ASwapGrovFun (a_H := a_H) (n := n) rOf N_max step)
  let v5 := U_initUH *ᵥ (U_swapInit *ᵥ
    (((1 : Matrix (Stage2AWork CalRuns S_max a_H n) _ ℂ) ⊗ₖ U_prep) *ᵥ
      (U_swapInit *ᵥ (U_flagH *ᵥ stage2AStateAt S_max rOf N_max U_H hU_H ψ coeff step.val))))
  let C_grov := CalRuns × (Fin S_max → Qubit × QubitVec a_H × QubitVec n) × (Fin S_max → QubitVec n)
  let eGrov : C_grov × QubitVec a_H ≃ Stage2AWork CalRuns S_max a_H n :=
    { toFun := fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)
      invFun := fun q => ((q.1, q.2.1, q.2.2.1), q.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have heGrov_symm : ∀ r' cp' dm' sc', eGrov.symm (r', cp', dm', sc') = ((r', cp', dm'), sc') :=
    fun _ _ _ _ => rfl
  let grovCond : C_grov → Bool := fun p =>
    stage2AIsGrov rOf N_max step.val p.1 && decide ((p.2.1 (stage2ATargetSlot rOf step p.1)).1 = 1)
  have hexp :
      (evalUnitary (stage2ATickSteps S_max rOf N_max U_H hU_H step) U_prep *ᵥ
        stage2AStateAt S_max rOf N_max U_H hU_H ψ coeff step.val) ((runs, cp, dm, scr), d) =
      (U_swapGrov *ᵥ (reindexMat (eGrov.prodCongr (Equiv.refl (QubitVec n)))
          (liftCtrlMatrix grovCond (groverResidualOp U_H ψ)) *ᵥ
        (U_swapGrov *ᵥ v5))) ((runs, cp, dm, scr), d) := by
    dsimp only [stage2ATickSteps]
    rw [evalUnitary_append, evalUnitary_append, UncontrolledAbstractStep.equivSteps_evalUnitary,
      uncontrolledCtrlGroverSteps_evalUnitary _ U_H hU_H U_prep hU]
    simp only [evalUnitary, Matrix.one_mul, toUnitary, ← Matrix.mulVec_mulVec]
    rfl
  rw [hexp, involPermMat_mulVec]
  cases hg : stage2AIsGrov rOf N_max step.val runs
  · have hng : ¬ (c_t < N ∧ 0 < j_t) := by
      intro h; have : stage2AIsGrov rOf N_max step.val runs = true := decide_eq_true h
      rw [hg] at this; exact Bool.false_ne_true this
    simp only [stage2ASwapGrovFun, hg, Bool.false_eq_true, ↓reduceIte]
    rw [Matrix.mulVec, dotProduct]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single runs]
    · rw [Finset.sum_eq_single cp]
      · rw [Finset.sum_eq_single dm]
        · rw [Finset.sum_eq_single scr]
          · rw [Finset.sum_eq_single d]
            · simp only [reindexMat, liftCtrlMatrix, Matrix.of_apply, Equiv.prodCongr_symm,
                Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply,
                heGrov_symm, grovCond, hg, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                and_self, one_mul]
              rw [involPermMat_mulVec]
              simp only [stage2ASwapGrovFun, hg, Bool.false_eq_true, ↓reduceIte]
              dsimp only [v5, U_initUH, U_swapInit, U_flagH]
              rw [hv5 runs cp dm scr d]
              cases hi : stage2AIsInit rOf N_max step.val runs
              · have hni : ¬ (c_t < N ∧ j_t = 0) := by
                  intro h; have : stage2AIsInit rOf N_max step.val runs = true := decide_eq_true h
                  rw [hi] at this; exact Bool.false_ne_true this
                have hge : N ≤ c_t := by omega
                simp only [Bool.false_eq_true, ↓reduceIte, stage2AStateAt]
                by_cases hsd : scr = 0 ∧ d = 0
                · rcases hsd with ⟨rfl, rfl⟩
                  simp only [and_self, ↓reduceIte]
                  congr 2
                  refine Finset.prod_congr rfl fun c _ => ?_
                  dsimp only [stage2ACopyKet]
                  change (if c.val < N ∧ c.val * (r + 1) < step.val then
                      (residualFlagAmpKet U_H hU_H ψ (min r (step.val - 1 - c.val * (r + 1)))).vec
                    else (stdBasisKet (Qubit × QubitVec a_H × QubitVec n) 0).vec) (cp c) =
                    (if c.val < N ∧ c.val * (r + 1) < step.val + 1 then
                      (residualFlagAmpKet U_H hU_H ψ (min r (step.val + 1 - 1 - c.val * (r + 1)))).vec
                    else (stdBasisKet (Qubit × QubitVec a_H × QubitVec n) 0).vec) (cp c)
                  by_cases hcN : c.val < N
                  · have hclt : c.val + 1 ≤ c_t := by omega
                    have hmul : (c.val + 1) * (r + 1) ≤ c_t * (r + 1) := Nat.mul_le_mul_right _ hclt
                    rw [Nat.succ_mul] at hmul
                    have h1 : c.val < N ∧ c.val * (r + 1) < step.val := ⟨hcN, by omega⟩
                    have h2 : c.val < N ∧ c.val * (r + 1) < step.val + 1 := ⟨hcN, by omega⟩
                    have hm1 : min r (step.val - 1 - c.val * (r + 1)) = r := Nat.min_eq_left (by omega)
                    have hm2 : min r (step.val - c.val * (r + 1)) = r := Nat.min_eq_left (by omega)
                    simp only [h1, h2, Nat.add_sub_cancel, hm1, hm2]
                  · simp [hcN]
                · simp [hsd]
              · simp only [↓reduceIte]; rfl
            · intro d' _ hd'; simp [reindexMat, liftCtrlMatrix, heGrov_symm, grovCond, hg, Ne.symm hd']
            · simp
          · intro sc' _ hsc'; refine Finset.sum_eq_zero fun _ _ => by
              simp [reindexMat, liftCtrlMatrix, heGrov_symm, grovCond, hg, Ne.symm hsc']
          · simp
        · intro dm' _ hdm'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp only [reindexMat, liftCtrlMatrix, Matrix.of_apply, Equiv.prodCongr_symm,
              Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, heGrov_symm]
            have hne : (runs, cp, dm) ≠ (runs, cp, dm') := fun h => hdm' (congrArg (fun p => p.2.2) h).symm
            simp only [hne, ↓reduceIte, zero_mul]
        · simp
      · intro cp' _ hcp'; refine Finset.sum_eq_zero fun dm' _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
            simp only [reindexMat, liftCtrlMatrix, Matrix.of_apply, Equiv.prodCongr_symm,
              Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, heGrov_symm]
            have hne : (runs, cp, dm) ≠ (runs, cp', dm') := fun h => hcp' (congrArg (fun p => p.2.1) h).symm
            simp only [hne, ↓reduceIte, zero_mul]
      · simp
    · intro r' _ hr'; refine Finset.sum_eq_zero fun cp' _ => Finset.sum_eq_zero fun dm' _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp only [reindexMat, liftCtrlMatrix, Matrix.of_apply, Equiv.prodCongr_symm,
            Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, heGrov_symm]
          have hne : (runs, cp, dm) ≠ (r', cp', dm') := fun h => hr' (congrArg Prod.fst h).symm
          simp only [hne, ↓reduceIte, zero_mul]
    · simp
  · have hgt : c_t < N ∧ 0 < j_t := of_decide_eq_true hg
    have hni_b : stage2AIsInit rOf N_max step.val runs = false :=
      decide_eq_false (by dsimp only [c_t, j_t, r, N] at hgt; omega)
    simp only [stage2ASwapGrovFun, hg, ↓reduceIte, htar]
    rw [Matrix.mulVec, dotProduct]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single runs]
    · rw [Finset.sum_eq_single (Function.update cp cIdx ((cp cIdx).1, scr, d))]
      · rw [Finset.sum_eq_single dm]
        · have hterm_ad : ∀ (a₀ : QubitVec a_H) (d₀ : QubitVec n),
              reindexMat (eGrov.prodCongr (Equiv.refl (QubitVec n)))
                (liftCtrlMatrix grovCond (groverResidualOp U_H ψ))
                ((runs, Function.update cp cIdx ((cp cIdx).1, scr, d), dm, (cp cIdx).2.1), (cp cIdx).2.2)
                ((runs, Function.update cp cIdx ((cp cIdx).1, scr, d), dm, a₀), d₀) *
              (U_swapGrov *ᵥ v5)
                ((runs, Function.update cp cIdx ((cp cIdx).1, scr, d), dm, a₀), d₀) =
              (if (cp cIdx).1 = 1 then groverResidualOp U_H ψ (cp cIdx).2 (a₀, d₀)
                else if (cp cIdx).2.1 = a₀ ∧ (cp cIdx).2.2 = d₀ then 1 else 0) *
              v5 ((runs, Function.update cp cIdx ((cp cIdx).1, a₀, d₀), dm, scr), d) := by
            intro a₀ d₀
            rw [involPermMat_mulVec]
            simp only [stage2ASwapGrovFun, hg, ↓reduceIte, htar, Function.update_self]
            have hupd : Function.update (Function.update cp cIdx ((cp cIdx).1, scr, d)) cIdx
                ((cp cIdx).1, a₀, d₀) = Function.update cp cIdx ((cp cIdx).1, a₀, d₀) := by
              funext c'; by_cases hc : c' = cIdx
              · subst hc; simp
              · simp [Function.update_of_ne hc]
            rw [hupd]
            congr 1
            simp only [reindexMat, liftCtrlMatrix, Matrix.of_apply, Equiv.prodCongr_symm,
              Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply,
              heGrov_symm, grovCond, hg, htar, Function.update_self, Bool.true_and, ↓reduceIte]
            by_cases hf : (cp cIdx).1 = 1
            · simp [hf]
            · simp [hf]
          rw [Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun d₀ _ => hterm_ad a₀ d₀]
          have hv5_sub : ∀ (a₀ : QubitVec a_H) (d₀ : QubitVec n),
              v5 ((runs, Function.update cp cIdx ((cp cIdx).1, a₀, d₀), dm, scr), d) =
              if scr = 0 ∧ d = 0 then
                coeff runs *
                (∏ c, stage2ACopyKet U_H hU_H ψ r N step.val c.val
                  (Function.update cp cIdx ((cp cIdx).1, a₀, d₀) c)) *
                ∏ s, stage2ADumKet ψ r N (step.val + 1) s.val (dm s)
              else 0 := fun a₀ d₀ => by
            dsimp only [v5, U_initUH, U_swapInit, U_flagH]
            rw [hv5 runs (Function.update cp cIdx ((cp cIdx).1, a₀, d₀)) dm scr d, hni_b]
            simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          simp_rw [hv5_sub]
          by_cases hsd : scr = 0 ∧ d = 0
          · rcases hsd with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte, stage2AStateAt]
            have hstep_prev : cIdx.val < N ∧ cIdx.val * (r + 1) < step.val := by
              change c_t < N ∧ c_t * (r + 1) < step.val; omega
            have hstep_next : cIdx.val < N ∧ cIdx.val * (r + 1) < step.val + 1 := ⟨hstep_prev.1, by omega⟩
            have hmin_prev : min r (step.val - 1 - cIdx.val * (r + 1)) = j_t - 1 := by
              change min r (step.val - 1 - c_t * (r + 1)) = j_t - 1; omega
            have hmin_next : min r (step.val - cIdx.val * (r + 1)) = j_t := by
              change min r (step.val - c_t * (r + 1)) = j_t; omega
            have her_eq : ∀ (a₀ : QubitVec a_H) (d₀ : QubitVec n),
                (∏ c ∈ Finset.univ.erase cIdx, stage2ACopyKet U_H hU_H ψ r N step.val c.val
                  (Function.update cp cIdx ((cp cIdx).1, a₀, d₀) c)) =
                ∏ c ∈ Finset.univ.erase cIdx, stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c) :=
              fun a₀ d₀ => Finset.prod_congr rfl fun c hc => by
                have hne := Finset.ne_of_mem_erase hc
                have hne_v : c.val ≠ c_t := fun h => hne (Fin.ext h)
                rw [Function.update_of_ne hne]
                dsimp only [stage2ACopyKet]
                by_cases hlt : c.val < N ∧ c.val * (r + 1) < step.val
                · have hlt' : c.val < N ∧ c.val * (r + 1) < step.val + 1 := ⟨hlt.1, by omega⟩
                  have hc_lt : c.val + 1 ≤ c_t := by
                    by_contra hge; push Not at hge
                    have hlt_c : c_t + 1 ≤ c.val := by omega
                    have hm := Nat.mul_le_mul_right (r + 1) hlt_c
                    rw [Nat.succ_mul] at hm
                    omega
                  have hmul : (c.val + 1) * (r + 1) ≤ c_t * (r + 1) := Nat.mul_le_mul_right _ hc_lt
                  rw [Nat.succ_mul] at hmul
                  have hm1 : min r (step.val - 1 - c.val * (r + 1)) = r := Nat.min_eq_left (by omega)
                  have hm2 : min r (step.val - c.val * (r + 1)) = r := Nat.min_eq_left (by omega)
                  simp only [hlt, hlt', Nat.add_sub_cancel, hm1, hm2]
                · have hlt' : ¬ (c.val < N ∧ c.val * (r + 1) < step.val + 1) := by
                    intro ⟨h1, h2⟩; apply hlt; refine ⟨h1, ?_⟩
                    by_contra hge
                    have heq : c.val * (r + 1) = step.val := by omega
                    have hmod0 : step.val % (r + 1) = 0 := by rw [← heq]; exact Nat.mul_mod_left _ _
                    exact (Nat.ne_of_gt hgt.2) hmod0
                  simp only [hlt, hlt', ↓reduceIte]
            have hfact : ∀ (a₀ : QubitVec a_H) (d₀ : QubitVec n),
                (∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ r N step.val c.val
                  (Function.update cp cIdx ((cp cIdx).1, a₀, d₀) c)) =
                stage2ACopyKet U_H hU_H ψ r N step.val cIdx.val ((cp cIdx).1, a₀, d₀) *
                (∏ c ∈ Finset.univ.erase cIdx, stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c)) :=
              fun a₀ d₀ => by
                rw [← Finset.mul_prod_erase Finset.univ
                  (fun c : Fin S_max => stage2ACopyKet U_H hU_H ψ r N step.val c.val
                    (Function.update cp cIdx ((cp cIdx).1, a₀, d₀) c))
                  (Finset.mem_univ cIdx), Function.update_self, her_eq]
            simp_rw [hfact]
            change (∑ a₀ : QubitVec a_H, ∑ d₀ : QubitVec n,
                (if (cp cIdx).1 = 1 then groverResidualOp U_H ψ (cp cIdx).2 (a₀, d₀)
                  else if (cp cIdx).2.1 = a₀ ∧ (cp cIdx).2.2 = d₀ then 1 else 0) *
                (coeff runs * (stage2ACopyKet U_H hU_H ψ r N step.val cIdx.val ((cp cIdx).1, a₀, d₀) *
                  ∏ c ∈ Finset.univ.erase cIdx, stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c)) *
                  ∏ s, stage2ADumKet ψ r N (step.val + 1) s.val (dm s))) =
              coeff runs * (∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c)) *
                ∏ s, stage2ADumKet ψ r N (step.val + 1) s.val (dm s)
            rw [← Finset.mul_prod_erase Finset.univ
              (fun c : Fin S_max => stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c))
              (Finset.mem_univ cIdx)]
            rcases Fin.cases (motive := fun q : Qubit => q = 0 ∨ q = 1) (Or.inl rfl)
                (fun i => Or.inr (Fin.eq_zero i ▸ rfl)) (cp cIdx).1 with h0 | h1
            · simp only [h0, zero_ne_one, ↓reduceIte]
              rw [Finset.sum_eq_single (cp cIdx).2.1]
              · rw [Finset.sum_eq_single (cp cIdx).2.2]
                · simp only [and_self, ↓reduceIte, one_mul, stage2ACopyKet, hstep_prev, hstep_next,
                    Nat.add_sub_cancel, hmin_prev, hmin_next, residualFlagAmpKet, h0]
                · intro d₀ _ hd₀; simp [Ne.symm hd₀]
                · simp
              · intro a₀ _ ha₀; refine Finset.sum_eq_zero fun d₀ _ => by simp [Ne.symm ha₀]
              · simp
            · simp only [h1, ↓reduceIte]
              have hG_step :
                  (∑ a₀ : QubitVec a_H, ∑ d₀ : QubitVec n,
                    groverResidualOp U_H ψ (cp cIdx).2 (a₀, d₀) *
                    stage2ACopyKet U_H hU_H ψ r N step.val cIdx.val (1, a₀, d₀)) =
                  stage2ACopyKet U_H hU_H ψ r N (step.val + 1) cIdx.val (cp cIdx) := by
                simp only [stage2ACopyKet, hstep_prev, hstep_next, and_self, ↓reduceIte,
                  Nat.add_sub_cancel, hmin_prev, hmin_next, residualFlagAmpKet, h1, one_ne_zero]
                have hpow_succ : j_t = (j_t - 1) + 1 := by omega
                conv_rhs => rw [hpow_succ, pow_succ', ← Matrix.mulVec_mulVec]
                simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun d₀ _ => by ac_rfl
              calc ∑ a₀ : QubitVec a_H, ∑ d₀ : QubitVec n,
                    groverResidualOp U_H ψ (cp cIdx).2 (a₀, d₀) *
                      (coeff runs * (stage2ACopyKet U_H hU_H ψ r N step.val cIdx.val (1, a₀, d₀) *
                        ∏ c ∈ Finset.univ.erase cIdx,
                          stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c)) *
                        ∏ s, stage2ADumKet ψ r N (step.val + 1) s.val (dm s))
                  = coeff runs *
                      ((∑ a₀ : QubitVec a_H, ∑ d₀ : QubitVec n,
                          groverResidualOp U_H ψ (cp cIdx).2 (a₀, d₀) *
                            stage2ACopyKet U_H hU_H ψ r N step.val cIdx.val (1, a₀, d₀)) *
                        ∏ c ∈ Finset.univ.erase cIdx,
                          stage2ACopyKet U_H hU_H ψ r N (step.val + 1) c.val (cp c)) *
                      ∏ s, stage2ADumKet ψ r N (step.val + 1) s.val (dm s) := by
                    simp only [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun d₀ _ => by ac_rfl
                _ = _ := by rw [hG_step]
          · simp [hsd, stage2AStateAt]
        · intro dm' _ hdm'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp only [reindexMat, liftCtrlMatrix, Matrix.of_apply, Equiv.prodCongr_symm,
              Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, heGrov_symm]
            have hne : (runs, Function.update cp cIdx ((cp cIdx).1, scr, d), dm) ≠
                (runs, Function.update cp cIdx ((cp cIdx).1, scr, d), dm') :=
              fun h => hdm' (congrArg (fun p => p.2.2) h).symm
            simp only [hne, ↓reduceIte, zero_mul]
        · simp
      · intro cp' _ hcp'; refine Finset.sum_eq_zero fun dm' _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
            simp only [reindexMat, liftCtrlMatrix, Matrix.of_apply, Equiv.prodCongr_symm,
              Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, heGrov_symm]
            have hne : (runs, Function.update cp cIdx ((cp cIdx).1, scr, d), dm) ≠ (runs, cp', dm') :=
              fun h => hcp' (congrArg (fun p => p.2.1) h).symm
            simp only [hne, ↓reduceIte, zero_mul]
      · simp
    · intro r' _ hr'; refine Finset.sum_eq_zero fun cp' _ => Finset.sum_eq_zero fun dm' _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp only [reindexMat, liftCtrlMatrix, Matrix.of_apply, Equiv.prodCongr_symm,
            Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, heGrov_symm]
          have hne : (runs, Function.update cp cIdx ((cp cIdx).1, scr, d), dm) ≠ (r', cp', dm') :=
            fun h => hr' (congrArg Prod.fst h).symm
          simp only [hne, ↓reduceIte, zero_mul]
    · simp

/-- Prefix of the first `t ≤ S_max` Stage-2A ticks (`5 * t` uncontrolled queries). -/
private def stage2APrefixSteps {CalRuns : Type} [Fintype CalRuns] [DecidableEq CalRuns]
    {a_H n : ℕ} (S_max : ℕ) (rOf N_max : CalRuns → ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ) :
    (t : ℕ) → t ≤ S_max → List (UncontrolledAbstractStep (Stage2AWork CalRuns S_max a_H n) n)
  | 0, _ => []
  | t + 1, ht =>
      stage2APrefixSteps S_max rOf N_max U_H hU_H t (Nat.le_of_succ_le ht) ++
      stage2ATickSteps S_max rOf N_max U_H hU_H ⟨t, ht⟩

private lemma stage2APrefixSteps_queryCount {CalRuns : Type} [Fintype CalRuns] [DecidableEq CalRuns]
    {a_H n : ℕ} (S_max : ℕ) (rOf N_max : CalRuns → ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (t : ℕ) (ht : t ≤ S_max) :
    queryCount (stage2APrefixSteps S_max rOf N_max U_H hU_H t ht) = 5 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stage2APrefixSteps, queryCount_append, ih, stage2ATickSteps_queryCount]; omega

private lemma stage2APrefixSteps_action {CalRuns : Type} [Fintype CalRuns] [DecidableEq CalRuns]
    {a_H n : ℕ} (S_max : ℕ) (rOf N_max : CalRuns → ℕ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (t : ℕ) (ht : t ≤ S_max) (coeff : CalRuns → ℂ) :
    let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
    evalUnitary (stage2APrefixSteps S_max rOf N_max U_H hU_H t ht) U_prep *ᵥ
      stage2AStateAt S_max rOf N_max U_H hU_H ψ coeff 0 =
    stage2AStateAt S_max rOf N_max U_H hU_H ψ coeff t := by
  intro ψ
  induction t with
  | zero => simp [stage2APrefixSteps, evalUnitary]
  | succ t ih =>
    rw [stage2APrefixSteps, evalUnitary_append, ← Matrix.mulVec_mulVec, ih (Nat.le_of_succ_le ht)]
    exact stage2ATickSteps_action S_max rOf N_max U_H hU_H U_prep hU ⟨t, ht⟩ coeff

/-- Lift an `UncontrolledAbstractStep B n` to `A ⊕ B`, acting on `Sum.inr` and as `I` on `Sum.inl`. -/
private def liftInrStep {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {n : ℕ}
    (st : UncontrolledAbstractStep B n) : UncontrolledAbstractStep (A ⊕ B) n :=
  match st with
  | .callU => .callU
  | .callUAdj => .callUAdj
  | .localU U hU =>
      let M : Matrix ((A ⊕ B) × QubitVec n) ((A ⊕ B) × QubitVec n) ℂ :=
        Matrix.of fun p q =>
          match p.1, q.1 with
          | Sum.inl a, Sum.inl b => if a = b ∧ p.2 = q.2 then 1 else 0
          | Sum.inr a, Sum.inr b => U (a, p.2) (b, q.2)
          | _, _ => 0
      .localU M (by
        have hU1 : U * Uᴴ = 1 := by
          have h := (Matrix.mem_unitaryGroup_iff).mp hU; rwa [Matrix.star_eq_conjTranspose] at h
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        ext ⟨s₁, x₁⟩ ⟨s₂, x₂⟩
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
          Matrix.conjTranspose_apply, M, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
        cases s₁ <;> cases s₂
        · rename_i a b
          have h0 : (∑ b' : B, ∑ x : QubitVec n, (0 : ℂ) * star (0 : ℂ)) = 0 := by simp
          simp only [Sum.inl.injEq, h0, add_zero]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single x₁]
            · by_cases hab : a = b <;> by_cases hx : x₁ = x₂ <;> simp [hab, hx, eq_comm]
            · intro x _ hx; simp [Ne.symm hx]
            · simp
          · intro a' _ ha'; refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm ha']
          · simp
        · simp
        · simp
        · rename_i a b
          have h0 : (∑ a' : A, ∑ x : QubitVec n, (0 : ℂ) * star (0 : ℂ)) = 0 := by simp
          simp only [Sum.inr.injEq, h0, zero_add]
          have h := congrFun₂ hU1 (a, x₁) (b, x₂)
          simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
            Matrix.one_apply, Prod.mk.injEq] using h)

private lemma liftInrStep_queryCount {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {n : ℕ} (l : List (UncontrolledAbstractStep B n)) :
    queryCount (l.map (liftInrStep (A := A))) = queryCount l := by
  unfold queryCount; rw [List.filter_map, List.length_map]; congr 1
  refine List.filter_congr fun s _ => by cases s <;> rfl

private lemma liftInrStep_evalUnitary {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {n : ℕ} (l : List (UncontrolledAbstractStep B n))
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) :
    (∀ (p₁ p₂ : B) (x₁ x₂ : QubitVec n),
      evalUnitary (l.map (liftInrStep (A := A))) U_prep (Sum.inr p₁, x₁) (Sum.inr p₂, x₂) =
        evalUnitary l U_prep (p₁, x₁) (p₂, x₂)) ∧
    (∀ (a : A) (p₂ : B) (x₁ x₂ : QubitVec n),
      evalUnitary (l.map (liftInrStep (A := A))) U_prep (Sum.inl a, x₁) (Sum.inr p₂, x₂) = 0) ∧
    (∀ (p₁ : B) (b : A) (x₁ x₂ : QubitVec n),
      evalUnitary (l.map (liftInrStep (A := A))) U_prep (Sum.inr p₁, x₁) (Sum.inl b, x₂) = 0) := by
  induction l with
  | nil =>
    refine ⟨fun _ _ _ _ => by simp [evalUnitary, Matrix.one_apply],
      fun _ _ _ _ => by simp [evalUnitary], fun _ _ _ _ => by simp [evalUnitary]⟩
  | cons s rest ih =>
    have hs_rr : ∀ (p₁ p₂ : B) (x₁ x₂ : QubitVec n),
        (liftInrStep (A := A) s).toUnitary U_prep (Sum.inr p₁, x₁) (Sum.inr p₂, x₂) =
          s.toUnitary U_prep (p₁, x₁) (p₂, x₂) := fun p₁ p₂ x₁ x₂ => by
      cases s <;> simp [liftInrStep, toUnitary, Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hs_lr : ∀ (a : A) (p₂ : B) (x₁ x₂ : QubitVec n),
        (liftInrStep (A := A) s).toUnitary U_prep (Sum.inl a, x₁) (Sum.inr p₂, x₂) = 0 := fun a p₂ x₁ x₂ => by
      cases s <;> simp [liftInrStep, toUnitary, Matrix.kroneckerMap_apply]
    have hs_rl : ∀ (p₁ : B) (b : A) (x₁ x₂ : QubitVec n),
        (liftInrStep (A := A) s).toUnitary U_prep (Sum.inr p₁, x₁) (Sum.inl b, x₂) = 0 := fun p₁ b x₁ x₂ => by
      cases s <;> simp [liftInrStep, toUnitary, Matrix.kroneckerMap_apply]
    refine ⟨fun p₁ p₂ x₁ x₂ => ?_, fun a p₂ x₁ x₂ => ?_, fun p₁ b x₁ x₂ => ?_⟩
    · change (evalUnitary (rest.map (liftInrStep (A := A))) U_prep *
        (liftInrStep (A := A) s).toUnitary U_prep) (Sum.inr p₁, x₁) (Sum.inr p₂, x₂) = _
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
      have h0 : (∑ b : A, ∑ x : QubitVec n,
          evalUnitary (rest.map (liftInrStep (A := A))) U_prep (Sum.inr p₁, x₁) (Sum.inl b, x) *
            (liftInrStep (A := A) s).toUnitary U_prep (Sum.inl b, x) (Sum.inr p₂, x₂)) = 0 :=
        Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ => by rw [ih.2.2, zero_mul]
      rw [h0, zero_add]
      change _ = (evalUnitary rest U_prep * s.toUnitary U_prep) (p₁, x₁) (p₂, x₂)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => by rw [ih.1, hs_rr]
    · change (evalUnitary (rest.map (liftInrStep (A := A))) U_prep *
        (liftInrStep (A := A) s).toUnitary U_prep) (Sum.inl a, x₁) (Sum.inr p₂, x₂) = 0
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
      have h1 : (∑ b : A, ∑ x : QubitVec n,
          evalUnitary (rest.map (liftInrStep (A := A))) U_prep (Sum.inl a, x₁) (Sum.inl b, x) *
            (liftInrStep (A := A) s).toUnitary U_prep (Sum.inl b, x) (Sum.inr p₂, x₂)) = 0 :=
        Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ => by rw [hs_lr, mul_zero]
      have h2 : (∑ p : B, ∑ x : QubitVec n,
          evalUnitary (rest.map (liftInrStep (A := A))) U_prep (Sum.inl a, x₁) (Sum.inr p, x) *
            (liftInrStep (A := A) s).toUnitary U_prep (Sum.inr p, x) (Sum.inr p₂, x₂)) = 0 :=
        Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun x _ => by rw [ih.2.1, zero_mul]
      rw [h1, h2, add_zero]
    · change (evalUnitary (rest.map (liftInrStep (A := A))) U_prep *
        (liftInrStep (A := A) s).toUnitary U_prep) (Sum.inr p₁, x₁) (Sum.inl b, x₂) = 0
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
      have h1 : (∑ b' : A, ∑ x : QubitVec n,
          evalUnitary (rest.map (liftInrStep (A := A))) U_prep (Sum.inr p₁, x₁) (Sum.inl b', x) *
            (liftInrStep (A := A) s).toUnitary U_prep (Sum.inl b', x) (Sum.inl b, x₂)) = 0 :=
        Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun x _ => by rw [ih.2.2, zero_mul]
      have h2 : (∑ p : B, ∑ x : QubitVec n,
          evalUnitary (rest.map (liftInrStep (A := A))) U_prep (Sum.inr p₁, x₁) (Sum.inr p, x) *
            (liftInrStep (A := A) s).toUnitary U_prep (Sum.inr p, x) (Sum.inl b, x₂)) = 0 :=
        Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun x _ => by rw [hs_rl, mul_zero]
      rw [h1, h2, add_zero]

/-- Clean `Zero` wrapper on `(Fin T_max × H_all) ⊕ H_all` starting at `Sum.inr 0`. -/
private abbrev StineRegOf (T_max S_max n : ℕ) : Type :=
  (Fin T_max × (Fin S_max → QubitVec (n + 1))) ⊕ (Fin S_max → QubitVec (n + 1))

/-- Pad a `POVM P.Transcript (Fin N_use → d)` into a uniform `POVM (Fin T_max) (Fin S_max → d)`
    via `emb : P.Transcript ↪ Fin T_max` (padding unused copies `S_max - N_use` with `I` and unused
    outcomes with `0`)! -/
private def padProtocolGlobalPOVM {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (N_use S_max T_max : ℕ)
    (hN : ∀ t : P.Transcript, AdaptiveBatchProtocol.transcriptCopies t ≤ N_use)
    (hNS : N_use ≤ S_max) (emb : P.Transcript ↪ Fin T_max) :
    POVM (Fin T_max) (Fin S_max → d) :=
  let Λ₀ := protocolToGlobalPOVM P N_use hN
  let eS : (Fin S_max → d) ≃ (Fin N_use → d) × (Fin (S_max - N_use) → d) :=
    (Equiv.arrowCongr (finCongr (by omega : S_max = N_use + (S_max - N_use))) (Equiv.refl d)).trans
      (splitCopyFunEquiv d N_use (S_max - N_use))
  { mats := fun idx =>
      match invEmb emb idx with
      | some t => kronHermReindex eS (Λ₀.mats t) 1
      | none => 0
    nonneg := fun idx => by
      cases h : invEmb emb idx with
      | none => exact le_refl 0
      | some t =>
        exact kronHermReindex_posSemidef eS (Λ₀.nonneg t)
          (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
    normalized := by
      apply HermitianMat.ext_iff.mpr
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      have hsub : (∑ idx : Fin T_max, (match invEmb emb idx with
            | some t => kronHermReindex eS (Λ₀.mats t) 1
            | none => (0 : HermitianMat (Fin S_max → d) ℂ)).mat) =
          ∑ idx ∈ Finset.univ.image emb, (match invEmb emb idx with
            | some t => kronHermReindex eS (Λ₀.mats t) 1
            | none => (0 : HermitianMat (Fin S_max → d) ℂ)).mat := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hidx => ?_
        have hnone : invEmb emb idx = none := by
          rw [invEmb_eq_none_iff]
          intro t ht; exact hidx (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
        rw [hnone]; rfl
      rw [hsub, Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
      have hterm : ∀ t : P.Transcript,
          (match invEmb emb (emb t) with
            | some u => kronHermReindex eS (Λ₀.mats u) 1
            | none => (0 : HermitianMat (Fin S_max → d) ℂ)).mat =
          reindexMat eS.symm ((Λ₀.mats t).mat ⊗ₖ (1 : Matrix (Fin (S_max - N_use) → d) _ ℂ)) := fun t => by
        rw [invEmb_apply_emb]; rfl
      simp_rw [hterm]
      have hΛ0 : (∑ t : P.Transcript, (Λ₀.mats t).mat) = 1 := by
        have h := congrArg HermitianMat.mat Λ₀.normalized
        rwa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at h
      ext f₁ f₂
      simp only [Matrix.sum_apply, reindexMat, Matrix.of_apply, Matrix.kroneckerMap_apply,
        Equiv.symm_symm, ← Finset.sum_mul, Matrix.one_apply]
      have h1 := congrFun₂ hΛ0 (eS f₁).1 (eS f₂).1
      simp only [Matrix.sum_apply, Matrix.one_apply] at h1
      rw [h1]
      by_cases hf : f₁ = f₂
      · subst hf; simp
      · have hne : eS f₁ ≠ eS f₂ := fun h => hf (eS.injective h)
        by_cases h1eq : (eS f₁).1 = (eS f₂).1
        · have h2ne : (eS f₁).2 ≠ (eS f₂).2 := fun h2 => hne (Prod.ext h1eq h2)
          simp [hf, h1eq, h2ne]
        · simp [hf, h1eq] }

/-- Exact measurement probability of `padProtocolGlobalPOVM` on `(ρ ⊗ᴹ^ N_use) ⊗ₖ σ_pad`
    (for ANY padding state `σ_pad` on the unused `S_max - N_use` copies):
    - at `emb t`: equals `P.transcriptLaw (iidSupply ρ) t`;
    - outside `range emb`: equals `0`! -/
private lemma padProtocolGlobalPOVM_measure {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (N_use S_max T_max : ℕ)
    (hN : ∀ t : P.Transcript, AdaptiveBatchProtocol.transcriptCopies t ≤ N_use)
    (hNS : N_use ≤ S_max) (emb : P.Transcript ↪ Fin T_max)
    (ρ : MState d) (σ_pad : MState (Fin (S_max - N_use) → d)) (ω : MState (Fin S_max → d))
    (hω : ∀ f₁ f₂ : Fin S_max → d,
      let eS : (Fin S_max → d) ≃ (Fin N_use → d) × (Fin (S_max - N_use) → d) :=
        (Equiv.arrowCongr (finCongr (by omega : S_max = N_use + (S_max - N_use))) (Equiv.refl d)).trans
          (splitCopyFunEquiv d N_use (S_max - N_use))
      ω.m f₁ f₂ = (ρ ⊗ᴹ^ N_use).m (eS f₁).1 (eS f₂).1 * σ_pad.m (eS f₁).2 (eS f₂).2) :
    (∀ t : P.Transcript,
      ((padProtocolGlobalPOVM P N_use S_max T_max hN hNS emb).measure ω (emb t) : ℝ) =
        (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ) t : ℝ)) ∧
    (∀ idx : Fin T_max, invEmb emb idx = none →
      ((padProtocolGlobalPOVM P N_use S_max T_max hN hNS emb).measure ω idx : ℝ) = 0) := by
  let Λ₀ := protocolToGlobalPOVM P N_use hN
  let eS : (Fin S_max → d) ≃ (Fin N_use → d) × (Fin (S_max - N_use) → d) :=
    (Equiv.arrowCongr (finCongr (by omega : S_max = N_use + (S_max - N_use))) (Equiv.refl d)).trans
      (splitCopyFunEquiv d N_use (S_max - N_use))
  refine ⟨fun t => ?_, fun idx hnone => ?_⟩
  · rw [← protocolToGlobalPOVM_measure_eq P N_use hN ρ t]
    have hlhs : ((padProtocolGlobalPOVM P N_use S_max T_max hN hNS emb).measure ω (emb t) : ℝ) =
        Complex.re (((padProtocolGlobalPOVM P N_use S_max T_max hN hNS emb).mats (emb t)).mat * ω.m).trace :=
      (HermitianMat.inner_eq_re_trace _ ω.M).symm
    have hrhs : (Λ₀.measure (ρ ⊗ᴹ^ N_use) t : ℝ) =
        Complex.re ((Λ₀.mats t).mat * (ρ ⊗ᴹ^ N_use).m).trace :=
      (HermitianMat.inner_eq_re_trace _ (ρ ⊗ᴹ^ N_use).M).symm
    rw [hlhs, hrhs]
    congr 1
    have hmat : ((padProtocolGlobalPOVM P N_use S_max T_max hN hNS emb).mats (emb t)).mat =
        reindexMat eS.symm ((Λ₀.mats t).mat ⊗ₖ (1 : Matrix (Fin (S_max - N_use) → d) _ ℂ)) := by
      simp only [padProtocolGlobalPOVM, invEmb_apply_emb]; rfl
    rw [hmat]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hent : ∀ f₁ f₂ : Fin S_max → d,
        reindexMat eS.symm ((Λ₀.mats t).mat ⊗ₖ (1 : Matrix (Fin (S_max - N_use) → d) _ ℂ)) f₁ f₂ *
          ω.m f₂ f₁ =
        ((Λ₀.mats t).mat (eS f₁).1 (eS f₂).1 * (ρ ⊗ᴹ^ N_use).m (eS f₂).1 (eS f₁).1) *
        ((1 : Matrix (Fin (S_max - N_use) → d) _ ℂ) (eS f₁).2 (eS f₂).2 * σ_pad.m (eS f₂).2 (eS f₁).2) := by
      intro f₁ f₂
      rw [hω f₂ f₁]
      simp only [reindexMat, Matrix.of_apply, Matrix.kroneckerMap_apply, Equiv.symm_symm]
      ring
    simp_rw [hent]
    rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
    have hinner : ∀ (a₁ : Fin N_use → d) (b₁ : Fin (S_max - N_use) → d),
        (∑ f₂ : Fin S_max → d,
          ((Λ₀.mats t).mat (eS (eS.symm (a₁, b₁))).1 (eS f₂).1 *
              (ρ ⊗ᴹ^ N_use).m (eS f₂).1 (eS (eS.symm (a₁, b₁))).1) *
          ((1 : Matrix (Fin (S_max - N_use) → d) (Fin (S_max - N_use) → d) ℂ)
              (eS (eS.symm (a₁, b₁))).2 (eS f₂).2 *
              σ_pad.m (eS f₂).2 (eS (eS.symm (a₁, b₁))).2)) =
        ∑ a₂ : Fin N_use → d, ∑ b₂ : Fin (S_max - N_use) → d,
          ((Λ₀.mats t).mat a₁ a₂ * (ρ ⊗ᴹ^ N_use).m a₂ a₁) *
          ((1 : Matrix (Fin (S_max - N_use) → d) (Fin (S_max - N_use) → d) ℂ) b₁ b₂ * σ_pad.m b₂ b₁) := by
      intro a₁ b₁
      rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp_rw [hinner]
    have hfac :
        (∑ a₁ : Fin N_use → d, ∑ b₁ : Fin (S_max - N_use) → d,
          ∑ a₂ : Fin N_use → d, ∑ b₂ : Fin (S_max - N_use) → d,
            ((Λ₀.mats t).mat a₁ a₂ * (ρ ⊗ᴹ^ N_use).m a₂ a₁) *
            ((1 : Matrix (Fin (S_max - N_use) → d) (Fin (S_max - N_use) → d) ℂ) b₁ b₂ * σ_pad.m b₂ b₁)) =
        (∑ a₁ : Fin N_use → d, ∑ a₂ : Fin N_use → d, (Λ₀.mats t).mat a₁ a₂ * (ρ ⊗ᴹ^ N_use).m a₂ a₁) *
        (∑ b₁ : Fin (S_max - N_use) → d, ∑ b₂ : Fin (S_max - N_use) → d,
          (1 : Matrix (Fin (S_max - N_use) → d) (Fin (S_max - N_use) → d) ℂ) b₁ b₂ * σ_pad.m b₂ b₁) := by
      trans ∑ a₁ : Fin N_use → d, ∑ b₁ : Fin (S_max - N_use) → d,
          (∑ a₂ : Fin N_use → d, (Λ₀.mats t).mat a₁ a₂ * (ρ ⊗ᴹ^ N_use).m a₂ a₁) *
          (∑ b₂ : Fin (S_max - N_use) → d,
            (1 : Matrix (Fin (S_max - N_use) → d) (Fin (S_max - N_use) → d) ℂ) b₁ b₂ * σ_pad.m b₂ b₁)
      · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
          (Finset.sum_mul_sum _ _ _ _).symm
      · exact (Finset.sum_mul_sum _ _ _ _).symm
    rw [hfac]
    have htr1 : (∑ b₁ : Fin (S_max - N_use) → d, ∑ b₂ : Fin (S_max - N_use) → d,
        (1 : Matrix (Fin (S_max - N_use) → d) (Fin (S_max - N_use) → d) ℂ) b₁ b₂ * σ_pad.m b₂ b₁) = 1 := by
      have h : ((1 : Matrix (Fin (S_max - N_use) → d) (Fin (S_max - N_use) → d) ℂ) * σ_pad.m).trace = 1 := by
        rw [Matrix.one_mul]; simp
      simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using h
    rw [htr1, mul_one]
  · have hlhs : ((padProtocolGlobalPOVM P N_use S_max T_max hN hNS emb).measure ω idx : ℝ) =
        Complex.re (((padProtocolGlobalPOVM P N_use S_max T_max hN hNS emb).mats idx).mat * ω.m).trace :=
      (HermitianMat.inner_eq_re_trace _ ω.M).symm
    have h0 : ((padProtocolGlobalPOVM P N_use S_max T_max hN hNS emb).mats idx).mat = 0 := by
      simp only [padProtocolGlobalPOVM, hnone]; rfl
    rw [hlhs, h0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]

/-- Exact purification identity for `ampSuffixState` with trivial suffix `(finDirac0, fun _ => 1)`:
    tracing out `QubitVec a_H` from `residualFlagAmpKet U_H hU_H ψ r` (reindexed via `qubitProdEquiv n`)
    produces the EXACT density matrix `ampSuffixState U_H hU_H finDirac0 (fun _ => 1) hV_id r ψ`! -/
private lemma ampSuffixState_trivial_purification {a_H n : ℕ}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (r : ℕ) (ψ : Ket (QubitVec n)) :
    let hV_id : ∀ _ : Fin 1, (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      fun _ => Submonoid.one_mem _
    let ρ_r := ampSuffixState U_H hU_H finDirac0 (fun _ => 1) hV_id r ψ
    ∀ x₁ x₂ : QubitVec (n + 1),
      ρ_r.m x₁ x₂ =
        ∑ a : QubitVec a_H,
          (residualFlagAmpKet U_H hU_H ψ r).vec (((qubitProdEquiv n).symm x₁).1, a, ((qubitProdEquiv n).symm x₁).2) *
          star ((residualFlagAmpKet U_H hU_H ψ r).vec (((qubitProdEquiv n).symm x₂).1, a, ((qubitProdEquiv n).symm x₂).2)) := by
  intro hV_id ρ_r x₁ x₂
  -- `ampSuffixState` with `finDirac0` and `V_suf = 1` simplifies directly to `liftFlagState (partialTraceAncilla (MState.pure Φ_r))`!
  change (liftFlagState (mixMState finDirac0 (fun _ =>
      unitaryConjState ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (1 : Matrix (QubitVec n) _ ℂ)ᴴ) _
        (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hU_H ψ r)))))).m x₁ x₂ = _
  have hm_lift : ∀ σ : MState (Qubit × QubitVec n),
      (liftFlagState σ).m x₁ x₂ = σ.m ((qubitProdEquiv n).symm x₁) ((qubitProdEquiv n).symm x₂) := by
    intro σ
    rfl
  rw [hm_lift]
  have hmix : ∀ f : Fin 1 → MState (Qubit × QubitVec n),
      (mixMState finDirac0 f).m ((qubitProdEquiv n).symm x₁) ((qubitProdEquiv n).symm x₂) =
      (f 0).m ((qubitProdEquiv n).symm x₁) ((qubitProdEquiv n).symm x₂) := by
    intro f
    simp only [mixMState, MState.m, HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul,
      finDirac0, Fin.sum_univ_one]
    change (1 : ℂ) * _ = _
    rw [one_mul]
  rw [hmix]
  have h1 : ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)ᴴ) = 1 := by
    rw [Matrix.conjTranspose_one, Matrix.one_kronecker_one]
  have hconj : (unitaryConjState ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (1 : Matrix (QubitVec n) _ ℂ)ᴴ)
      (by rw [h1]; exact Submonoid.one_mem _)
      (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hU_H ψ r)))).m =
      (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hU_H ψ r))).m := by
    change ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)ᴴ) *
      (partialTraceAncilla (MState.pure (residualFlagAmpKet U_H hU_H ψ r))).m *
      ((1 : Matrix Qubit Qubit ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)ᴴ)ᴴ = _
    rw [h1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [hconj]
  rfl

/-- Clean top-level abbreviations for `compileTwoStageToUncontrolled` so `Fintype`, `DecidableEq`,
    and `Fintype.sum_prod_type` synthesize canonically with zero instance diamonds. -/
private abbrev QpeSlotsT (K_cal M_grid a_H n : ℕ) : Type :=
  Fin K_cal → Fin M_grid × QubitVec a_H × QubitVec n

private abbrev QpeRestT (K_cal a_H n : ℕ) : Type :=
  Fin K_cal → QubitVec a_H × QubitVec n

private abbrev FullWork2S (K_cal M_grid S_max T_max a_H n : ℕ) : Type :=
  QpeSlotsT K_cal M_grid a_H n × (Fin S_max → QubitVec a_H) × (Fin S_max → QubitVec n) ×
    QubitVec a_H × StineRegOf T_max S_max n

private abbrev WInl2S (K_cal M_grid S_max T_max a_H n : ℕ) : Type :=
  QpeRestT K_cal a_H n × (Fin K_cal → Fin M_grid) × (Fin S_max → QubitVec a_H) ×
    (Fin S_max → QubitVec n) × QubitVec a_H × (Fin T_max × (Fin S_max → QubitVec (n + 1)))

private def liftStage2A {A B W : Type} [Fintype A] [DecidableEq A]
    {instFB : Fintype B} {instDB : DecidableEq B} [Fintype W] [DecidableEq W]
    {n : ℕ} (e : A ⊕ B ≃ W)
    (steps : List (UncontrolledAbstractStep B n)) :
    List (UncontrolledAbstractStep W n) :=
  @UncontrolledAbstractStep.equivSteps (A ⊕ B) W
    (@instFintypeSum A B _ instFB) (@instDecidableEqSum A B _ instDB) _ _ n e
    (steps.map (@liftInrStep A B _ _ instFB instDB n))

private lemma liftStage2A_queryCount {A B W : Type} [Fintype A] [DecidableEq A]
    {instFB : Fintype B} {instDB : DecidableEq B} [Fintype W] [DecidableEq W]
    {n : ℕ} (e : A ⊕ B ≃ W) (steps : List (UncontrolledAbstractStep B n)) :
    queryCount (liftStage2A e steps) = queryCount steps := by
  dsimp only [liftStage2A]
  rw [@UncontrolledAbstractStep.equivSteps_queryCount (A ⊕ B) W
        (@instFintypeSum A B _ instFB) (@instDecidableEqSum A B _ instDB) _ _ n e,
      @liftInrStep_queryCount A B _ _ instFB instDB n]

private lemma liftStage2A_evalUnitary_mulVec_inr {A B W : Type} [Fintype A] [DecidableEq A]
    {instFB : Fintype B} {instDB : DecidableEq B} [Fintype W] [DecidableEq W]
    {n : ℕ} (e : A ⊕ B ≃ W) (steps : List (UncontrolledAbstractStep B n))
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ) (v : W × QubitVec n → ℂ)
    (hv_inl : ∀ (a : A) (d : QubitVec n), v (e (Sum.inl a), d) = 0) :
    (∀ (a : A) (d : QubitVec n),
      (evalUnitary (liftStage2A e steps) U_prep *ᵥ v) (e (Sum.inl a), d) = 0) ∧
    (∀ (b : B) (d : QubitVec n),
      (evalUnitary (liftStage2A e steps) U_prep *ᵥ v) (e (Sum.inr b), d) =
        ∑ p : B, ∑ d' : QubitVec n,
          @evalUnitary B instFB instDB n steps U_prep (b, d) (p, d') * v (e (Sum.inr p), d')) := by
  have hli := @liftInrStep_evalUnitary A B _ _ instFB instDB n steps U_prep
  have heval : ∀ (w : W) (d : QubitVec n),
      (evalUnitary (liftStage2A e steps) U_prep *ᵥ v) (w, d) =
        ∑ p : B, ∑ d' : QubitVec n,
          @evalUnitary (A ⊕ B) (@instFintypeSum A B _ instFB) (@instDecidableEqSum A B _ instDB) n
            (steps.map (@liftInrStep A B _ _ instFB instDB n)) U_prep
            (e.symm w, d) (Sum.inr p, d') * v (e (Sum.inr p), d') := fun w d => by
    dsimp only [liftStage2A]
    rw [@UncontrolledAbstractStep.equivSteps_evalUnitary (A ⊕ B) W
          (@instFintypeSum A B _ instFB) (@instDecidableEqSum A B _ instDB) _ _ n e]
    simp only [Matrix.mulVec, dotProduct]
    have hcomp :
        (∑ x : W × QubitVec n,
          reindexMat (e.prodCongr (Equiv.refl (QubitVec n)))
            (@evalUnitary (A ⊕ B) (@instFintypeSum A B _ instFB) (@instDecidableEqSum A B _ instDB) n
              (steps.map (@liftInrStep A B _ _ instFB instDB n)) U_prep) (w, d) x * v x) =
        @Finset.sum ((A ⊕ B) × QubitVec n) ℂ _
          (@Finset.univ ((A ⊕ B) × QubitVec n) (@instFintypeProd (A ⊕ B) (QubitVec n) (@instFintypeSum A B _ instFB) _))
          (fun x => reindexMat (e.prodCongr (Equiv.refl (QubitVec n)))
            (@evalUnitary (A ⊕ B) (@instFintypeSum A B _ instFB) (@instDecidableEqSum A B _ instDB) n
              (steps.map (@liftInrStep A B _ _ instFB instDB n)) U_prep)
            (w, d) ((e.prodCongr (Equiv.refl (QubitVec n))) x) *
            v ((e.prodCongr (Equiv.refl (QubitVec n))) x)) :=
      (@Equiv.sum_comp ((A ⊕ B) × QubitVec n) (W × QubitVec n) ℂ
        (@instFintypeProd (A ⊕ B) (QubitVec n) (@instFintypeSum A B _ instFB) _) _ _
        (e.prodCongr (Equiv.refl (QubitVec n))) _).symm
    rw [hcomp]
    rw [@Fintype.sum_prod_type ℂ (A ⊕ B) (QubitVec n) (@instFintypeSum A B _ instFB) _ _,
        @Fintype.sum_sum_type A B ℂ _ instFB _]
    simp only [reindexMat, Matrix.of_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, Equiv.symm_apply_apply]
    have h0 : (∑ a : A, ∑ d' : QubitVec n,
        @evalUnitary (A ⊕ B) (@instFintypeSum A B _ instFB) (@instDecidableEqSum A B _ instDB) n
          (steps.map (@liftInrStep A B _ _ instFB instDB n)) U_prep
          (e.symm w, d) (Sum.inl a, d') * v (e (Sum.inl a), d')) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d' _ => by rw [hv_inl, mul_zero]
    rw [h0, zero_add]
  refine ⟨fun a d => ?_, fun b d => ?_⟩
  · rw [heval, Equiv.symm_apply_apply]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun d' _ => by rw [hli.2.1, zero_mul]
  · rw [heval, Equiv.symm_apply_apply]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d' _ => by rw [hli.1]

private def packCopies2S {S_max a_H n : ℕ}
    (ca : Fin S_max → QubitVec a_H) (hall : Fin S_max → QubitVec (n + 1)) :
    Fin S_max → Qubit × QubitVec a_H × QubitVec n := fun c =>
  let fd := (qubitProdEquiv n).symm (hall c)
  (fd.1, ca c, fd.2)

private def unpackAnc2S {S_max a_H n : ℕ}
    (cp : Fin S_max → Qubit × QubitVec a_H × QubitVec n) : Fin S_max → QubitVec a_H :=
  fun c => (cp c).2.1

private def unpackHall2S {S_max a_H n : ℕ}
    (cp : Fin S_max → Qubit × QubitVec a_H × QubitVec n) : Fin S_max → QubitVec (n + 1) :=
  fun c => qubitProdEquiv n ((cp c).1, (cp c).2.2)

private lemma packCopies2S_unpack {S_max a_H n : ℕ}
    (cp : Fin S_max → Qubit × QubitVec a_H × QubitVec n) :
    packCopies2S (unpackAnc2S cp) (unpackHall2S cp) = cp := by
  funext c; simp [packCopies2S, unpackAnc2S, unpackHall2S]

private lemma unpack_packCopies2S {S_max a_H n : ℕ}
    (ca : Fin S_max → QubitVec a_H) (hall : Fin S_max → QubitVec (n + 1)) :
    unpackAnc2S (packCopies2S ca hall) = ca ∧ unpackHall2S (packCopies2S ca hall) = hall := by
  constructor <;> (funext c; simp [packCopies2S, unpackAnc2S, unpackHall2S])

private def qpeSplitEquiv (K_cal M_grid a_H n : ℕ) :
    QpeSlotsT K_cal M_grid a_H n ≃ (Fin K_cal → Fin M_grid) × QpeRestT K_cal a_H n where
  toFun qs := (fun i => (qs i).1, fun i => (qs i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Per-calibration-outcome Born-rule marginal collapse for `compileTwoStageToUncontrolled`. -/
private lemma compileTwoStage_runs_marginal {a_H n : ℕ} {Out : Type}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (P_prot : TwoStageGradProtocol n Out)
    (S_max T_max : ℕ)
    (N_max : (Fin (2 * P_prot.k_med + 1) → Fin (2 ^ P_prot.m_bits)) → ℕ)
    (hN_cap : ∀ runs (t : (P_prot.protOf runs).Transcript),
      AdaptiveBatchProtocol.transcriptCopies t ≤ N_max runs)
    (hN_fit : ∀ runs, N_max runs * (P_prot.rOf runs + 1) ≤ S_max)
    (hN_le_S : ∀ runs, N_max runs ≤ S_max)
    (emb_runs : ∀ runs, (P_prot.protOf runs).Transcript ↪ Fin T_max)
    (defaultOut : Out)
    (E : Out → Prop) [DecidablePred E]
    (qpeVec : Fin (2 ^ P_prot.m_bits) × QubitVec a_H × QubitVec n → ℂ)
    (hqpe_marg : ∀ p : Fin (2 ^ P_prot.m_bits),
      (∑ a : QubitVec a_H, ∑ d : QubitVec n, ‖qpeVec (p, a, d)‖ ^ 2) =
        ((qpePhasePOVM (2 ^ P_prot.m_bits) (QubitVec a_H × QubitVec n)).measure
          (MState.pure (qpeState (groverResidualOp U_H (unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)))
            (groverResidualOp_unitary hU_H (unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)))
            (U_H *ᵥ cleanStateVec (a := QubitVec a_H) (unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)))
            (by rw [vecNormSq_unitary_mulVec hU_H]; exact cleanStateVec_normSq _)
            (2 ^ P_prot.m_bits) (Nat.two_pow_pos P_prot.m_bits))) p : ℝ))
    (vFinal : FullWork2S (2 * P_prot.k_med + 1) (2 ^ P_prot.m_bits) S_max T_max a_H n × QubitVec n → ℂ)
    (decodeW : FullWork2S (2 * P_prot.k_med + 1) (2 ^ P_prot.m_bits) S_max T_max a_H n × QubitVec n → Out)
    (hvFinal_eq : ∀ qs ca dm sc st d,
      let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
      let runs : Fin (2 * P_prot.k_med + 1) → Fin (2 ^ P_prot.m_bits) := fun i => (qs i).1
      let Λ_r := padProtocolGlobalPOVM (P_prot.protOf runs) (N_max runs) S_max T_max
        (hN_cap runs) (hN_le_S runs) (emb_runs runs)
      vFinal ((qs, ca, dm, sc, st), d) =
        if sc = 0 ∧ d = 0 then
          (∏ i : Fin (2 * P_prot.k_med + 1), qpeVec (qs i)) *
          (∏ s : Fin S_max, stage2ADumKet ψ (P_prot.rOf runs) (N_max runs) S_max s.val (dm s)) *
          ((halmosStinespringUnitary Λ_r *ᵥ
            (fun st' : StineRegOf T_max S_max n =>
              match st' with
              | Sum.inl _ => 0
              | Sum.inr hall =>
                  ∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ (P_prot.rOf runs) (N_max runs) S_max c.val
                    (packCopies2S ca hall c))) st)
        else 0)
    (hdecodeW_inl : ∀ runs qr ca dm sc idx hall d,
      decodeW (((qpeSplitEquiv (2 * P_prot.k_med + 1) (2 ^ P_prot.m_bits) a_H n).symm (runs, qr),
          ca, dm, sc, Sum.inl (idx, hall)), d) =
        match invEmb (emb_runs runs) idx with
        | some t => P_prot.output ⟨runs, t⟩
        | none => defaultOut)
    (hdecodeW_inr : ∀ runs qr ca dm sc hall d,
      decodeW (((qpeSplitEquiv (2 * P_prot.k_med + 1) (2 ^ P_prot.m_bits) a_H n).symm (runs, qr),
          ca, dm, sc, Sum.inr hall), d) = defaultOut)
    (runs : Fin (2 * P_prot.k_med + 1) → Fin (2 ^ P_prot.m_bits)) :
    let hV_id : ∀ _ : Fin 1, (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      fun _ => Submonoid.one_mem _
    let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
    (∑ qr : QpeRestT (2 * P_prot.k_med + 1) a_H n,
      ∑ ca : Fin S_max → QubitVec a_H, ∑ dm : Fin S_max → QubitVec n,
      ∑ sc : QubitVec a_H, ∑ st : StineRegOf T_max S_max n, ∑ d : QubitVec n,
        if E (decodeW (((qpeSplitEquiv (2 * P_prot.k_med + 1) (2 ^ P_prot.m_bits) a_H n).symm (runs, qr),
            ca, dm, sc, st), d)) then
          ‖vFinal (((qpeSplitEquiv (2 * P_prot.k_med + 1) (2 ^ P_prot.m_bits) a_H n).symm (runs, qr),
            ca, dm, sc, st), d)‖ ^ 2
        else 0) =
    (qpeCalDist U_H hU_H P_prot.m_bits P_prot.k_med ψ runs : ℝ) *
      ∑ t : (P_prot.protOf runs).Transcript,
        if E (P_prot.output ⟨runs, t⟩) then
          ((P_prot.protOf runs).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply
              (ampSuffixState U_H hU_H finDirac0 (fun _ => 1) hV_id (P_prot.rOf runs) ψ)) t : ℝ)
        else 0 := by
  intro hV_id ψ
  let K_cal := 2 * P_prot.k_med + 1
  let M_grid := 2 ^ P_prot.m_bits
  let H_all := Fin S_max → QubitVec (n + 1)
  let CopyAnc := Fin S_max → QubitVec a_H
  let Dummies := Fin S_max → QubitVec n
  let QpeRest := QpeRestT K_cal a_H n
  let StineReg := (Fin T_max × H_all) ⊕ H_all
  let r := P_prot.rOf runs
  let N := N_max runs
  let Λ_r : POVM (Fin T_max) H_all :=
    padProtocolGlobalPOVM (P_prot.protOf runs) N S_max T_max (hN_cap runs) (hN_le_S runs) (emb_runs runs)
  let ρ_r := ampSuffixState U_H hU_H finDirac0 (fun _ => 1) hV_id r ψ
  let Φ_runs_vec : CopyAnc × H_all → ℂ := fun p =>
    ∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ r N S_max c.val (packCopies2S p.1 p.2 c)
  have hcopy_eq : ∀ (c : Fin S_max) (q : Qubit × QubitVec a_H × QubitVec n),
      stage2ACopyKet U_H hU_H ψ r N S_max c.val q =
        if c.val < N then (residualFlagAmpKet U_H hU_H ψ r).vec q
        else (stdBasisKet (Qubit × QubitVec a_H × QubitVec n) 0).vec q := fun c q => by
    dsimp only [stage2ACopyKet]
    by_cases hc : c.val < N
    · have hfit_r : N * (r + 1) ≤ S_max := hN_fit runs
      have hlt : c.val * (r + 1) < S_max := by
        have h1 : (c.val + 1) * (r + 1) ≤ N * (r + 1) := Nat.mul_le_mul_right _ hc
        rw [Nat.succ_mul] at h1; omega
      have hge : r ≤ S_max - 1 - c.val * (r + 1) := by
        have h1 : (c.val + 1) * (r + 1) ≤ N * (r + 1) := Nat.mul_le_mul_right _ hc
        rw [Nat.succ_mul] at h1; omega
      have hmin : min r (S_max - 1 - c.val * (r + 1)) = r := Nat.min_eq_left hge
      simp [hc, hlt, hmin]
    · simp [hc]
  have hΦ_norm : ∑ p : CopyAnc × H_all, Complex.normSq (Φ_runs_vec p) = 1 := by
    let ePack : CopyAnc × H_all ≃ (Fin S_max → Qubit × QubitVec a_H × QubitVec n) :=
      { toFun := fun p => packCopies2S p.1 p.2
        invFun := fun cp => (unpackAnc2S cp, unpackHall2S cp)
        left_inv := fun ⟨ca, hall⟩ => Prod.ext (unpack_packCopies2S ca hall).1 (unpack_packCopies2S ca hall).2
        right_inv := packCopies2S_unpack }
    rw [← Equiv.sum_comp ePack.symm]
    have hterm : ∀ cp : Fin S_max → Qubit × QubitVec a_H × QubitVec n,
        Complex.normSq (Φ_runs_vec (ePack.symm cp)) =
          ∏ c : Fin S_max, Complex.normSq (stage2ACopyKet U_H hU_H ψ r N S_max c.val (cp c)) := by
      intro cp
      change Complex.normSq (∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ r N S_max c.val
        (packCopies2S (unpackAnc2S cp) (unpackHall2S cp) c)) = _
      rw [packCopies2S_unpack, map_prod]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (c : Fin S_max) (q : Qubit × QubitVec a_H × QubitVec n) =>
      Complex.normSq (stage2ACopyKet U_H hU_H ψ r N S_max c.val q))]
    refine Finset.prod_eq_one fun c _ => ?_
    simp_rw [hcopy_eq c]
    by_cases hc : c.val < N
    · simp only [hc, ↓reduceIte]
      simpa only [vecNormSq, Complex.normSq_eq_norm_sq] using vecNormSq_ket (residualFlagAmpKet U_H hU_H ψ r)
    · simp only [hc, ↓reduceIte]
      simpa only [vecNormSq, Complex.normSq_eq_norm_sq] using vecNormSq_ket (stdBasisKet (Qubit × QubitVec a_H × QubitVec n) 0)
  let Φ_runs : Ket (CopyAnc × H_all) :=
    ⟨Φ_runs_vec, by simpa only [Complex.normSq_eq_norm_sq] using hΦ_norm⟩
  let eS : H_all ≃ (Fin N → QubitVec (n + 1)) × (Fin (S_max - N) → QubitVec (n + 1)) :=
    (Equiv.arrowCongr (finCongr (by have := hN_le_S runs; omega : S_max = N + (S_max - N))) (Equiv.refl _)).trans
      (splitCopyFunEquiv (QubitVec (n + 1)) N (S_max - N))
  let σ_pad : MState (Fin (S_max - N) → QubitVec (n + 1)) :=
    MState.pure (stdBasisKet (Fin (S_max - N) → QubitVec (n + 1)) 0)
  let ω_runs : MState H_all := ((ρ_r ⊗ᴹ^ N).prod σ_pad).relabel eS
  have hω_split : ∀ f₁ f₂ : H_all,
      ω_runs.m f₁ f₂ = (ρ_r ⊗ᴹ^ N).m (eS f₁).1 (eS f₂).1 * σ_pad.m (eS f₁).2 (eS f₂).2 :=
    fun _ _ => rfl
  have hΦ_pur : ∀ f₁ f₂ : H_all,
      ω_runs.m f₁ f₂ = ∑ ca : CopyAnc, Φ_runs.vec (ca, f₁) * star (Φ_runs.vec (ca, f₂)) := by
    intro f₁ f₂
    rw [hω_split f₁ f₂]
    have hlhs_prod : (ρ_r ⊗ᴹ^ N).m (eS f₁).1 (eS f₂).1 * σ_pad.m (eS f₁).2 (eS f₂).2 =
        ∏ c : Fin S_max,
          if c.val < N then ρ_r.m (f₁ c) (f₂ c)
          else (if f₁ c = 0 ∧ f₂ c = 0 then (1 : ℂ) else 0) := by
      let eIdx : Fin N ⊕ Fin (S_max - N) ≃ Fin S_max :=
        finSumFinEquiv.trans (finCongr (by have := hN_le_S runs; omega : N + (S_max - N) = S_max))
      rw [← Equiv.prod_comp eIdx, Fintype.prod_sum_type]
      congr 1
      · change (∏ i : Fin N, ρ_r.m ((eS f₁).1 i) ((eS f₂).1 i)) = _
        refine Finset.prod_congr rfl fun i _ => ?_
        have hlt : (eIdx (Sum.inl i)).val < N := by simp [eIdx, finSumFinEquiv]
        simp only [hlt, ↓reduceIte]; rfl
      · have hσ : σ_pad.m (eS f₁).2 (eS f₂).2 =
            ∏ j : Fin (S_max - N), if (eS f₁).2 j = 0 ∧ (eS f₂).2 j = 0 then (1 : ℂ) else 0 := by
          change (if (eS f₁).2 = 0 then (1 : ℂ) else 0) * star (if (eS f₂).2 = 0 then (1 : ℂ) else 0) = _
          by_cases h1 : (eS f₁).2 = 0 <;> by_cases h2 : (eS f₂).2 = 0
          · simp [h1, h2]
          · have hex : ∃ j, (eS f₂).2 j ≠ 0 := by
              by_contra ha; push Not at ha; exact h2 (funext ha)
            rcases hex with ⟨j, hj⟩
            simp only [h1, h2, ↓reduceIte, star_zero, mul_zero]
            exact (Finset.prod_eq_zero (Finset.mem_univ j)
              (ite_eq_right_iff.mpr fun h => (hj h.2).elim)).symm
          · have hex : ∃ j, (eS f₁).2 j ≠ 0 := by
              by_contra ha; push Not at ha; exact h1 (funext ha)
            rcases hex with ⟨j, hj⟩
            simp only [h1, ↓reduceIte, zero_mul]
            exact (Finset.prod_eq_zero (Finset.mem_univ j)
              (ite_eq_right_iff.mpr fun h => (hj h.1).elim)).symm
          · have hex : ∃ j, (eS f₁).2 j ≠ 0 := by
              by_contra ha; push Not at ha; exact h1 (funext ha)
            rcases hex with ⟨j, hj⟩
            simp only [h1, ↓reduceIte, zero_mul]
            exact (Finset.prod_eq_zero (Finset.mem_univ j)
              (ite_eq_right_iff.mpr fun h => (hj h.1).elim)).symm
        rw [hσ]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hge : ¬ ((eIdx (Sum.inr j)).val < N) := by simp [eIdx, finSumFinEquiv]
        simp only [hge, ↓reduceIte]; rfl
    rw [hlhs_prod]
    have hrhs_prod' : (∑ ca : CopyAnc, Φ_runs.vec (ca, f₁) * star (Φ_runs.vec (ca, f₂))) =
        ∏ c : Fin S_max, ∑ a : QubitVec a_H,
          stage2ACopyKet U_H hU_H ψ r N S_max c.val
            (((qubitProdEquiv n).symm (f₁ c)).1, a, ((qubitProdEquiv n).symm (f₁ c)).2) *
          star (stage2ACopyKet U_H hU_H ψ r N S_max c.val
            (((qubitProdEquiv n).symm (f₂ c)).1, a, ((qubitProdEquiv n).symm (f₂ c)).2)) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ca _ => ?_
      change (∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ r N S_max c.val (packCopies2S ca f₁ c)) *
        star (∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ r N S_max c.val (packCopies2S ca f₂ c)) = _
      rw [Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
      rfl
    rw [hrhs_prod']
    refine Finset.prod_congr rfl fun c _ => ?_
    simp_rw [hcopy_eq c]
    by_cases hc : c.val < N
    · simp only [hc, ↓reduceIte]
      exact ampSuffixState_trivial_purification U_H hU_H r ψ (f₁ c) (f₂ c)
    · simp only [hc, ↓reduceIte]
      rw [Finset.sum_eq_single (0 : QubitVec a_H)]
      · have hq0 : ∀ x : QubitVec (n + 1),
            ((((qubitProdEquiv n).symm x).1, (0 : QubitVec a_H), ((qubitProdEquiv n).symm x).2) = 0) ↔
            x = 0 := fun x => by
          have hz : qubitProdEquiv n (0, 0) = 0 := by
            funext j; refine Fin.cases ?_ ?_ j <;> simp [qubitProdEquiv]
          constructor
          · intro h
            have h1 : ((qubitProdEquiv n).symm x).1 = 0 := congrArg Prod.fst h
            have h2 : ((qubitProdEquiv n).symm x).2 = 0 := congrArg (fun p => p.2.2) h
            have hp : (qubitProdEquiv n).symm x = (0, 0) := Prod.ext h1 h2
            rw [← (qubitProdEquiv n).apply_symm_apply x, hp, hz]
          · rintro rfl
            have hp : (qubitProdEquiv n).symm 0 = (0, 0) := (qubitProdEquiv n).injective (by simp [hz])
            simp [hp]
        simp only [stdBasisKet, hq0]
        by_cases h1 : f₁ c = 0 <;> by_cases h2 : f₂ c = 0 <;> simp [h1, h2]
      · intro a _ ha
        have hne : (((qubitProdEquiv n).symm (f₁ c)).1, a, ((qubitProdEquiv n).symm (f₁ c)).2) ≠ 0 :=
          fun h => ha (congrArg (fun p => p.2.1) h)
        simp [stdBasisKet, hne]
      · simp
  have hstine := halmosStinespring_marginal_prob Λ_r Φ_runs ω_runs hΦ_pur
  have hpad := padProtocolGlobalPOVM_measure (P_prot.protOf runs) N S_max T_max
    (hN_cap runs) (hN_le_S runs) (emb_runs runs) ρ_r σ_pad ω_runs hω_split
  have hqr_sum : (∑ qr : QpeRest, ‖∏ i : Fin K_cal, qpeVec (runs i, qr i)‖ ^ 2) =
      (qpeCalDist U_H hU_H P_prot.m_bits P_prot.k_med ψ runs : ℝ) := by
    have hterm : ∀ qr : QpeRest, ‖∏ i : Fin K_cal, qpeVec (runs i, qr i)‖ ^ 2 =
        ∏ i : Fin K_cal, ‖qpeVec (runs i, qr i)‖ ^ 2 := fun qr => by
      rw [norm_prod, ← Finset.prod_pow]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (i : Fin K_cal) (p : QubitVec a_H × QubitVec n) => ‖qpeVec (runs i, p)‖ ^ 2)]
    change (∏ i : Fin K_cal, ∑ p : QubitVec a_H × QubitVec n, ‖qpeVec (runs i, p)‖ ^ 2) =
      ∏ i : Fin K_cal, ((qpePhasePOVM M_grid (QubitVec a_H × QubitVec n)).measure _ (runs i) : ℝ)
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    exact hqpe_marg (runs i)
  have hdm_sum : (∑ dm : Dummies,
      ‖∏ s : Fin S_max, stage2ADumKet ψ r N S_max s.val (dm s)‖ ^ 2) = 1 := by
    have hterm : ∀ dm : Dummies, ‖∏ s : Fin S_max, stage2ADumKet ψ r N S_max s.val (dm s)‖ ^ 2 =
        ∏ s : Fin S_max, ‖stage2ADumKet ψ r N S_max s.val (dm s)‖ ^ 2 := fun dm => by
      rw [norm_prod, ← Finset.prod_pow]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (s : Fin S_max) (x : QubitVec n) => ‖stage2ADumKet ψ r N S_max s.val x‖ ^ 2)]
    refine Finset.prod_eq_one fun s _ => ?_
    dsimp only [stage2ADumKet]
    split_ifs
    · exact vecNormSq_ket ψ
    · exact vecNormSq_ket (stdBasisKet (QubitVec n) 0)
  have hsc_d : ∀ (qr : QpeRest) (ca : CopyAnc) (dm : Dummies),
      (∑ sc : QubitVec a_H, ∑ st : StineReg, ∑ d : QubitVec n,
        if E (decodeW (((qpeSplitEquiv K_cal M_grid a_H n).symm (runs, qr), ca, dm, sc, st), d)) then
          ‖vFinal (((qpeSplitEquiv K_cal M_grid a_H n).symm (runs, qr), ca, dm, sc, st), d)‖ ^ 2
        else 0) =
      ‖∏ i : Fin K_cal, qpeVec (runs i, qr i)‖ ^ 2 *
      ‖∏ s : Fin S_max, stage2ADumKet ψ r N S_max s.val (dm s)‖ ^ 2 *
      ∑ st : StineReg,
        if E (match st with
          | Sum.inl (idx, _) =>
              match invEmb (emb_runs runs) idx with
              | some t => P_prot.output ⟨runs, t⟩
              | none => defaultOut
          | Sum.inr _ => defaultOut) then
          ‖(halmosStinespringUnitary Λ_r *ᵥ
            (fun st' : StineReg => match st' with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (ca, hall))) st‖ ^ 2
        else 0 := by
    intro qr ca dm
    rw [Finset.sum_eq_single (0 : QubitVec a_H)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun st _ => ?_
      rw [Finset.sum_eq_single (0 : QubitVec n)]
      · have hvf : vFinal (((qpeSplitEquiv K_cal M_grid a_H n).symm (runs, qr), ca, dm, 0, st), 0) =
            (∏ i : Fin K_cal, qpeVec (runs i, qr i)) *
            (∏ s : Fin S_max, stage2ADumKet ψ r N S_max s.val (dm s)) *
            ((halmosStinespringUnitary Λ_r *ᵥ
              (fun st' : StineReg => match st' with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (ca, hall))) st) := by
          have h0 := hvFinal_eq ((qpeSplitEquiv K_cal M_grid a_H n).symm (runs, qr)) ca dm 0 st 0
          simp only [and_self, ↓reduceIte] at h0
          rw [h0]
          have hfun : (fun st' : StineRegOf T_max S_max n =>
                match st' with
                | Sum.inl _ => (0 : ℂ)
                | Sum.inr hall =>
                    ∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ r N S_max c.val (packCopies2S ca hall c)) =
              (fun st' : StineReg => match st' with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (ca, hall)) := by
            funext st'; cases st' <;> rfl
          exact congrArg (fun f =>
            (∏ i : Fin K_cal, qpeVec (runs i, qr i)) *
            (∏ s : Fin S_max, stage2ADumKet ψ r N S_max s.val (dm s)) *
            ((halmosStinespringUnitary Λ_r *ᵥ f) st)) hfun
        rw [hvf]
        cases st with
        | inl p =>
          rcases p with ⟨idx, hall⟩
          rw [hdecodeW_inl]
          by_cases hE : E (match invEmb (emb_runs runs) idx with
              | some t => P_prot.output ⟨runs, t⟩
              | none => defaultOut)
          · simp only [hE, ↓reduceIte, norm_mul, mul_pow]
          · simp only [hE, ↓reduceIte, mul_zero]
        | inr hall =>
          rw [hdecodeW_inr]
          by_cases hE : E defaultOut
          · simp only [hE, ↓reduceIte, norm_mul, mul_pow]
          · simp only [hE, ↓reduceIte, mul_zero]
      · intro d _ hd; rw [hvFinal_eq]; simp [hd]
      · simp
    · intro sc _ hsc; refine Finset.sum_eq_zero fun st _ => Finset.sum_eq_zero fun d _ => by
        rw [hvFinal_eq]; simp [hsc]
    · simp
  change (∑ qr : QpeRest, ∑ ca : CopyAnc, ∑ dm : Dummies,
      ∑ sc : QubitVec a_H, ∑ st : StineReg, ∑ d : QubitVec n,
        if E (decodeW (((qpeSplitEquiv K_cal M_grid a_H n).symm (runs, qr), ca, dm, sc, st), d)) then
          ‖vFinal (((qpeSplitEquiv K_cal M_grid a_H n).symm (runs, qr), ca, dm, sc, st), d)‖ ^ 2
        else 0) = _
  rw [Finset.sum_congr rfl fun qr _ => Finset.sum_congr rfl fun ca _ =>
    Finset.sum_congr rfl fun dm _ => hsc_d qr ca dm]
  have hfactor :
      (∑ qr : QpeRest, ∑ ca : CopyAnc, ∑ dm : Dummies,
        ‖∏ i : Fin K_cal, qpeVec (runs i, qr i)‖ ^ 2 *
        ‖∏ s : Fin S_max, stage2ADumKet ψ r N S_max s.val (dm s)‖ ^ 2 *
        ∑ st : StineReg,
          if E (match st with
            | Sum.inl (idx, _) =>
                match invEmb (emb_runs runs) idx with
                | some t => P_prot.output ⟨runs, t⟩
                | none => defaultOut
            | Sum.inr _ => defaultOut) then
            ‖(halmosStinespringUnitary Λ_r *ᵥ
              (fun st' : StineReg => match st' with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (ca, hall))) st‖ ^ 2
          else 0) =
      (∑ qr : QpeRest, ‖∏ i : Fin K_cal, qpeVec (runs i, qr i)‖ ^ 2) *
      (∑ dm : Dummies, ‖∏ s : Fin S_max, stage2ADumKet ψ r N S_max s.val (dm s)‖ ^ 2) *
      (∑ ca : CopyAnc, ∑ st : StineReg,
        if E (match st with
          | Sum.inl (idx, _) =>
              match invEmb (emb_runs runs) idx with
              | some t => P_prot.output ⟨runs, t⟩
              | none => defaultOut
          | Sum.inr _ => defaultOut) then
          ‖(halmosStinespringUnitary Λ_r *ᵥ
            (fun st' : StineReg => match st' with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (ca, hall))) st‖ ^ 2
        else 0) := by
    calc (∑ qr : QpeRest, ∑ ca : CopyAnc, ∑ dm : Dummies,
            ‖∏ i : Fin K_cal, qpeVec (runs i, qr i)‖ ^ 2 *
            ‖∏ s : Fin S_max, stage2ADumKet ψ r N S_max s.val (dm s)‖ ^ 2 *
            ∑ st : StineReg,
              if E (match st with
                | Sum.inl (idx, _) =>
                    match invEmb (emb_runs runs) idx with
                    | some t => P_prot.output ⟨runs, t⟩
                    | none => defaultOut
                | Sum.inr _ => defaultOut) then
                ‖(halmosStinespringUnitary Λ_r *ᵥ
                  (fun st' : StineReg => match st' with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (ca, hall))) st‖ ^ 2
              else 0)
        = (∑ qr : QpeRest, ‖∏ i : Fin K_cal, qpeVec (runs i, qr i)‖ ^ 2) *
          (∑ ca : CopyAnc, ∑ dm : Dummies,
            ‖∏ s : Fin S_max, stage2ADumKet ψ r N S_max s.val (dm s)‖ ^ 2 *
            ∑ st : StineReg,
              if E (match st with
                | Sum.inl (idx, _) =>
                    match invEmb (emb_runs runs) idx with
                    | some t => P_prot.output ⟨runs, t⟩
                    | none => defaultOut
                | Sum.inr _ => defaultOut) then
                ‖(halmosStinespringUnitary Λ_r *ᵥ
                  (fun st' : StineReg => match st' with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (ca, hall))) st‖ ^ 2
              else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun qr _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ca _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun dm _ => by ring
      _ = (∑ qr : QpeRest, ‖∏ i : Fin K_cal, qpeVec (runs i, qr i)‖ ^ 2) *
          ((∑ dm : Dummies, ‖∏ s : Fin S_max, stage2ADumKet ψ r N S_max s.val (dm s)‖ ^ 2) *
          (∑ ca : CopyAnc, ∑ st : StineReg,
            if E (match st with
              | Sum.inl (idx, _) =>
                  match invEmb (emb_runs runs) idx with
                  | some t => P_prot.output ⟨runs, t⟩
                  | none => defaultOut
              | Sum.inr _ => defaultOut) then
              ‖(halmosStinespringUnitary Λ_r *ᵥ
                (fun st' : StineReg => match st' with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (ca, hall))) st‖ ^ 2
            else 0)) := by
          congr 1
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun dm _ => ?_
          rw [Finset.mul_sum]
      _ = _ := by ring
  rw [hfactor, hqr_sum, hdm_sum, mul_one]
  congr 1
  have hstine_vec : ∀ (ca : CopyAnc) (st : StineReg),
      (halmosStinespringUnitary Λ_r *ᵥ
        (fun st' : StineReg => match st' with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (ca, hall))) st =
      (((1 : Matrix CopyAnc CopyAnc ℂ) ⊗ₖ halmosStinespringUnitary Λ_r) *ᵥ
        (fun p : CopyAnc × StineReg => match p.2 with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (p.1, hall)))
        (ca, st) := fun ca st => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single ca]
    · simp
    · intro ca' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · simp
  simp_rw [hstine_vec]
  change (∑ ca : CopyAnc, ∑ st : (Fin T_max × H_all) ⊕ H_all,
      if E (match st with
        | Sum.inl (idx, _) =>
            match invEmb (emb_runs runs) idx with
            | some t => P_prot.output ⟨runs, t⟩
            | none => defaultOut
        | Sum.inr _ => defaultOut) then
        ‖(((1 : Matrix CopyAnc CopyAnc ℂ) ⊗ₖ halmosStinespringUnitary Λ_r) *ᵥ
          (fun p : CopyAnc × ((Fin T_max × H_all) ⊕ H_all) =>
            match p.2 with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (p.1, hall))) (ca, st)‖ ^ 2
      else 0) = _
  simp_rw [Fintype.sum_sum_type]
  have hinr_zero : ∀ ca : CopyAnc,
      (∑ h : H_all, if E defaultOut then
        ‖(((1 : Matrix CopyAnc CopyAnc ℂ) ⊗ₖ halmosStinespringUnitary Λ_r) *ᵥ
          (fun p : CopyAnc × ((Fin T_max × H_all) ⊕ H_all) =>
            match p.2 with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (p.1, hall)))
          (ca, Sum.inr h)‖ ^ 2
      else 0) = 0 := fun ca =>
    Finset.sum_eq_zero fun h _ => by
      have hz : (((1 : Matrix CopyAnc CopyAnc ℂ) ⊗ₖ halmosStinespringUnitary Λ_r) *ᵥ
          (fun p : CopyAnc × ((Fin T_max × H_all) ⊕ H_all) =>
            match p.2 with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (p.1, hall)))
          (ca, Sum.inr h) = 0 := by
        convert hstine.2 ca h
        next p => cases p.2 <;> rfl
      rw [hz]; simp
  simp_rw [hinr_zero, add_zero, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hidx_term : ∀ idx : Fin T_max,
      (∑ ca : CopyAnc, ∑ h : H_all,
        if E (match invEmb (emb_runs runs) idx with
          | some t => P_prot.output ⟨runs, t⟩
          | none => defaultOut) then
          ‖(((1 : Matrix CopyAnc CopyAnc ℂ) ⊗ₖ halmosStinespringUnitary Λ_r) *ᵥ
            (fun p : CopyAnc × ((Fin T_max × H_all) ⊕ H_all) =>
              match p.2 with | Sum.inl _ => 0 | Sum.inr hall => Φ_runs.vec (p.1, hall)))
            (ca, Sum.inl (idx, h))‖ ^ 2
        else 0) =
      if E (match invEmb (emb_runs runs) idx with
        | some t => P_prot.output ⟨runs, t⟩
        | none => defaultOut) then
        (Λ_r.measure ω_runs idx : ℝ)
      else 0 := fun idx => by
    split_ifs
    · convert hstine.1 idx
      next p => cases p.2 <;> rfl
    · simp
  simp_rw [hidx_term]
  have hsub_emb :
      (∑ idx : Fin T_max, if E (match invEmb (emb_runs runs) idx with
        | some t => P_prot.output ⟨runs, t⟩
        | none => defaultOut) then (Λ_r.measure ω_runs idx : ℝ) else 0) =
      ∑ idx ∈ Finset.univ.image (emb_runs runs), if E (match invEmb (emb_runs runs) idx with
        | some t => P_prot.output ⟨runs, t⟩
        | none => defaultOut) then (Λ_r.measure ω_runs idx : ℝ) else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hidx => ?_
    have hnone : invEmb (emb_runs runs) idx = none := by
      rw [invEmb_eq_none_iff]
      intro t ht; exact hidx (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
    rw [hpad.2 idx hnone]; simp
  rw [hsub_emb, Finset.sum_image (fun _ _ _ _ h => (emb_runs runs).injective h)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [invEmb_apply_emb, hpad.1 t]

/-- **Exact Uncontrolled Compilation of ANY Deterministically-Capped `TwoStageGradProtocol`
    (`compileTwoStageToUncontrolled`, Core of Item 11):**
    Compiles ANY `P_prot : TwoStageGradProtocol n Out` (with known `U_H` and deterministic
    worst-case query cap `∀ τ, P_prot.totalQueries τ ≤ Q_det`, trivial suffix `(finDirac0, fun _ => 1)`)
    into **ONE FIXED `UncontrolledStatePrepProgram n Out`** using ONLY ordinary `U` and `U†` calls
    (ZERO controlled unknown calls!), satisfying:
    1. `prog.queryCount ≤ 2 * Q_det` (and `Q_det = 0 → prog.queryCount = 0`),
    2. **EXACT Born-rule output law equality:** for EVERY `U_prep ∈ unitaryGroup (QubitVec n) ℂ`
       and EVERY predicate `E : Out → Prop`,
       `probEvent (prog.runLaw U_prep hU) (fun z => E (prog.decode z)) =
        probEvent (P_prot.runLaw U_H hU_H finDirac0 (fun _ => 1) hV_id (U_prep |0⟩)) (fun τ => E (P_prot.output τ))`! -/
theorem compileTwoStageToUncontrolled {a_H n : ℕ} {Out : Type}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (P_prot : TwoStageGradProtocol n Out) (Q_det : ℕ)
    (hcap : ∀ τ : P_prot.Transcript, P_prot.totalQueries τ ≤ Q_det)
    (defaultOut : Out) :
    let hV_id : ∀ _ : Fin 1, (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      fun _ => Submonoid.one_mem _
    ∃ prog : UncontrolledStatePrepProgram n Out,
      prog.queryCount ≤ 2 * Q_det ∧
      (Q_det = 0 → prog.queryCount = 0) ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
        (E : Out → Prop) [DecidablePred E],
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        probEvent (prog.runLaw U_prep hU) (fun z => E (prog.decode z)) =
          probEvent (P_prot.runLaw U_H hU_H finDirac0 (fun _ => 1) hV_id ψ)
            (fun τ => E (P_prot.output τ)) := by
  intro hV_id
  -- Basic parameters and budget bounds.
  let K_cal := 2 * P_prot.k_med + 1
  let M_grid := 2 ^ P_prot.m_bits
  have hM_pos : 0 < M_grid := Nat.two_pow_pos P_prot.m_bits
  have hcal_le : P_prot.calQueries ≤ Q_det := by
    have hne : ∀ (runs : Fin K_cal → Fin M_grid), Nonempty (P_prot.protOf runs).Transcript := by
      intro runs
      have : ∀ {B : ℕ} (Q : AdaptiveBatchProtocol (QubitVec (n + 1)) Out B), Nonempty Q.Transcript := by
        intro B Q; induction Q with
        | halt _ => exact ⟨PUnit.unit⟩
        | step _ _ _ hm _ _ ih => exact ⟨⟨⟨0, hm⟩, Classical.choice (ih ⟨0, hm⟩)⟩⟩
      exact this (P_prot.protOf runs)
    let r0 : Fin K_cal → Fin M_grid := fun _ => ⟨0, hM_pos⟩
    obtain ⟨t0⟩ := hne r0
    have h := hcap ⟨r0, t0⟩
    unfold TwoStageGradProtocol.totalQueries at h
    omega
  let Q_rem := Q_det - P_prot.calQueries
  let S_max := Q_rem / 4
  let N_max : (Fin K_cal → Fin M_grid) → ℕ := fun runs => Q_rem / (4 * (2 * P_prot.rOf runs + 1))
  have hN_cap : ∀ (runs : Fin K_cal → Fin M_grid) (t : (P_prot.protOf runs).Transcript),
      AdaptiveBatchProtocol.transcriptCopies t ≤ N_max runs := fun runs t => by
    have h := hcap ⟨runs, t⟩
    dsimp only [TwoStageGradProtocol.totalQueries] at h
    have hrem : 4 * (2 * P_prot.rOf runs + 1) * AdaptiveBatchProtocol.transcriptCopies t ≤ Q_rem := by
      dsimp only [Q_rem]; omega
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [Nat.mul_comm]; exact hrem)
  have hN_fit : ∀ runs : Fin K_cal → Fin M_grid, N_max runs * (P_prot.rOf runs + 1) ≤ S_max := fun runs => by
    have h1 : N_max runs * (4 * (2 * P_prot.rOf runs + 1)) ≤ Q_rem := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le Q_rem (4 * (2 * P_prot.rOf runs + 1))
    have h2 : 4 * (N_max runs * (P_prot.rOf runs + 1)) ≤ N_max runs * (4 * (2 * P_prot.rOf runs + 1)) :=
      calc 4 * (N_max runs * (P_prot.rOf runs + 1))
          = N_max runs * (4 * (P_prot.rOf runs + 1)) := by ring
        _ ≤ N_max runs * (4 * (2 * P_prot.rOf runs + 1)) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
  have hN_le_S : ∀ runs : Fin K_cal → Fin M_grid, N_max runs ≤ S_max := fun runs =>
    le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (hN_fit runs)
  -- Uniform transcript output capacity `T_max` and injections `emb_runs`.
  let T_max : ℕ := max 1 (Finset.univ.sup (fun runs : Fin K_cal → Fin M_grid =>
    Fintype.card (P_prot.protOf runs).Transcript))
  have hT_pos : 0 < T_max := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hcard_le : ∀ runs : Fin K_cal → Fin M_grid, Fintype.card (P_prot.protOf runs).Transcript ≤ T_max :=
    fun runs => le_trans (Finset.le_sup
      (f := fun r : Fin K_cal → Fin M_grid => Fintype.card (P_prot.protOf r).Transcript)
      (Finset.mem_univ runs)) (le_max_right 1 _)
  let emb_runs : ∀ runs : Fin K_cal → Fin M_grid, (P_prot.protOf runs).Transcript ↪ Fin T_max := fun runs =>
    (Fintype.equivFin (P_prot.protOf runs).Transcript).toEmbedding.trans
      (Fin.castLEOrderEmb (hcard_le runs)).toEmbedding
  -- Uniform Stage-2B POVMs `Λ_runs` on `H_all := Fin S_max → QubitVec (n + 1)`.
  let Λ_runs : (Fin K_cal → Fin M_grid) → POVM (Fin T_max) (Fin S_max → QubitVec (n + 1)) := fun runs =>
    padProtocolGlobalPOVM (P_prot.protOf runs) (N_max runs) S_max T_max
      (hN_cap runs) (hN_le_S runs) (emb_runs runs)
  let _ : Zero (StineRegOf T_max S_max n) := ⟨Sum.inr 0⟩
  let _ : Zero (FullWork2S K_cal M_grid S_max T_max a_H n) := ⟨(0, 0, 0, 0, Sum.inr 0)⟩
  -- STAGE 1: Run `K_cal` independent uncontrolled QPE circuits on each slot `i : Fin K_cal`!
  let oneQpeSteps := uncontrolledQpeSingleRunSteps P_prot.m_bits U_H hU_H
  let stage1Rest (i : Fin K_cal) : Type :=
    ({j : Fin K_cal // j ≠ i} → Fin M_grid × QubitVec a_H × QubitVec n) ×
      (Fin S_max → QubitVec a_H) × (Fin S_max → QubitVec n) × QubitVec a_H × StineRegOf T_max S_max n
  let stage1Equiv (i : Fin K_cal) :
      stage1Rest i × (Fin M_grid × QubitVec a_H) × QubitVec n ≃ FullWork2S K_cal M_grid S_max T_max a_H n :=
    { toFun := fun ⟨⟨rest, ca, dm, sc, st⟩, ⟨p, a⟩, d⟩ =>
        ((splitSlotEquiv i).symm ((p, a, d), rest), ca, dm, sc, st)
      invFun := fun ⟨qs, ca, dm, sc, st⟩ =>
        let sp := splitSlotEquiv i qs
        ((sp.2, ca, dm, sc, st), (sp.1.1, sp.1.2.1), sp.1.2.2)
      left_inv := fun ⟨⟨rest, ca, dm, sc, st⟩, ⟨p, a⟩, d⟩ => by
        simp only [Equiv.apply_symm_apply]
      right_inv := fun ⟨qs, ca, dm, sc, st⟩ => by
        have : (splitSlotEquiv i).symm ((splitSlotEquiv i qs).1, (splitSlotEquiv i qs).2) = qs :=
          (splitSlotEquiv i).symm_apply_apply qs
        exact congrArg (fun x => (x, ca, dm, sc, st)) this }
  let stage1SlotSteps : Fin K_cal → List (UncontrolledAbstractStep (FullWork2S K_cal M_grid S_max T_max a_H n) n) :=
    fun i => UncontrolledAbstractStep.equivSteps (stage1Equiv i) (runOnSwappedSlot (Rest := stage1Rest i) oneQpeSteps)
  let stage1Prefix : (k : ℕ) → k ≤ K_cal →
      List (UncontrolledAbstractStep (FullWork2S K_cal M_grid S_max T_max a_H n) n) :=
    Nat.rec (fun _ => []) (fun k ih hk => ih (Nat.le_of_succ_le hk) ++ stage1SlotSteps ⟨k, hk⟩)
  let stage1Steps : List (UncontrolledAbstractStep (FullWork2S K_cal M_grid S_max T_max a_H n) n) :=
    stage1Prefix K_cal le_rfl
  have hq_stage1 : queryCount stage1Steps =
      K_cal * (if P_prot.m_bits = 0 then 0 else 1 + 4 * (M_grid - 1)) := by
    have hpref : ∀ (k : ℕ) (hk : k ≤ K_cal),
        queryCount (stage1Prefix k hk) =
          k * (if P_prot.m_bits = 0 then 0 else 1 + 4 * (M_grid - 1)) := by
      intro k; induction k with
      | zero => intro _; simp [stage1Prefix, queryCount]
      | succ k ih =>
        intro hk
        change queryCount (stage1Prefix k (Nat.le_of_succ_le hk) ++ stage1SlotSteps ⟨k, hk⟩) = _
        rw [queryCount_append, ih, UncontrolledAbstractStep.equivSteps_queryCount,
          runOnSwappedSlot_queryCount, uncontrolledQpeSingleRunSteps_queryCount]
        ring
    exact hpref K_cal le_rfl
  -- STAGE 2A: Transport `stage2APrefixSteps S_max ...` onto the `Sum.inr` sector of `StineRegOf`!
  let packCopies := @packCopies2S S_max a_H n
  let unpackAnc := @unpackAnc2S S_max a_H n
  let unpackHall := @unpackHall2S S_max a_H n
  let eQpeSplit := qpeSplitEquiv K_cal M_grid a_H n
  let e2AFull : WInl2S K_cal M_grid S_max T_max a_H n ⊕
      (QpeRestT K_cal a_H n × Stage2AWork (Fin K_cal → Fin M_grid) S_max a_H n) ≃
      FullWork2S K_cal M_grid S_max T_max a_H n :=
    { toFun := fun s =>
        match s with
        | Sum.inl ⟨qr, runs, ca, dm, sc, th⟩ => (eQpeSplit.symm (runs, qr), ca, dm, sc, Sum.inl th)
        | Sum.inr ⟨qr, runs, cp, dm, sc⟩ =>
            (eQpeSplit.symm (runs, qr), unpackAnc cp, dm, sc, Sum.inr (unpackHall cp))
      invFun := fun ⟨qs, ca, dm, sc, st⟩ =>
        let rqr := eQpeSplit qs
        match st with
        | Sum.inl th => Sum.inl (rqr.2, rqr.1, ca, dm, sc, th)
        | Sum.inr hall => Sum.inr (rqr.2, rqr.1, packCopies ca hall, dm, sc)
      left_inv := fun s => by
        cases s with
        | inl p => rcases p with ⟨qr, runs, ca, dm, sc, th⟩; rfl
        | inr p => rcases p with ⟨qr, runs, cp, dm, sc⟩; simp [packCopies, unpackAnc, unpackHall, packCopies2S_unpack]
      right_inv := fun ⟨qs, ca, dm, sc, st⟩ => by
        cases st with
        | inl th => rfl
        | inr hall =>
          rcases unpack_packCopies2S ca hall with ⟨h1, h2⟩
          simp [packCopies, unpackAnc, unpackHall, h1, h2] }
  let stage2ASteps : List (UncontrolledAbstractStep (FullWork2S K_cal M_grid S_max T_max a_H n) n) :=
    liftStage2A e2AFull
      (liftIdSteps (C := QpeRestT K_cal a_H n)
        (stage2APrefixSteps (CalRuns := Fin K_cal → Fin M_grid) S_max
          (fun r => P_prot.rOf r) N_max U_H hU_H S_max le_rfl))
  have hq_stage2A : queryCount stage2ASteps = 5 * S_max := by
    dsimp only [stage2ASteps]
    rw [liftStage2A_queryCount, liftIdSteps_queryCount, stage2APrefixSteps_queryCount]
  -- STAGE 2B: ONE `0`-query block-diagonal Halmos Stinespring unitary indexed by `runs`!
  let U_stage2B : Matrix (FullWork2S K_cal M_grid S_max T_max a_H n × QubitVec n)
      (FullWork2S K_cal M_grid S_max T_max a_H n × QubitVec n) ℂ :=
    Matrix.of fun p q =>
      if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.1.2.2.1 = q.1.2.2.1 ∧
          p.1.2.2.2.1 = q.1.2.2.2.1 ∧ p.2 = q.2 then
        halmosStinespringUnitary (Λ_runs (fun i => (p.1.1 i).1)) p.1.2.2.2.2 q.1.2.2.2.2
      else 0
  have hU_stage2B : U_stage2B ∈ Matrix.unitaryGroup (FullWork2S K_cal M_grid S_max T_max a_H n × QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨qs₁, ca₁, dm₁, sc₁, st₁⟩, d₁⟩ ⟨⟨qs₂, ca₂, dm₂, sc₂, st₂⟩, d₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, U_stage2B,
      Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single qs₁]
    · rw [Finset.sum_eq_single ca₁]
      · rw [Finset.sum_eq_single dm₁]
        · rw [Finset.sum_eq_single sc₁]
          · by_cases hbase : qs₁ = qs₂ ∧ ca₁ = ca₂ ∧ dm₁ = dm₂ ∧ sc₁ = sc₂ ∧ d₁ = d₂
            · rcases hbase with ⟨rfl, rfl, rfl, rfl, rfl⟩
              have hd_sum : ∀ st : StineRegOf T_max S_max n,
                  (∑ d : QubitVec n,
                    (if d₁ = d then halmosStinespringUnitary (Λ_runs fun i => (qs₁ i).1) st₁ st else 0) *
                    star (if d₁ = d then halmosStinespringUnitary (Λ_runs fun i => (qs₁ i).1) st₂ st else 0)) =
                  halmosStinespringUnitary (Λ_runs fun i => (qs₁ i).1) st₁ st *
                    (halmosStinespringUnitary (Λ_runs fun i => (qs₁ i).1))ᴴ st st₂ := fun st => by
                rw [Finset.sum_eq_single d₁]
                · simp [Matrix.conjTranspose_apply]
                · intro d _ hd; simp [Ne.symm hd]
                · simp
              simp only [true_and]
              simp_rw [hd_sum]
              have hU1 : halmosStinespringUnitary (Λ_runs fun i => (qs₁ i).1) *
                  (halmosStinespringUnitary (Λ_runs fun i => (qs₁ i).1))ᴴ = 1 := by
                have h := (Matrix.mem_unitaryGroup_iff).mp
                  (halmosStinespringUnitary_unitary (Λ_runs fun i => (qs₁ i).1))
                rwa [Matrix.star_eq_conjTranspose] at h
              have h1 := congrFun₂ hU1 st₁ st₂
              simp only [Matrix.mul_apply, Matrix.one_apply] at h1
              simpa only [and_true] using h1
            · have hneq : ¬ (qs₁ = qs₂ ∧ ca₁ = ca₂ ∧ dm₁ = dm₂ ∧ sc₁ = sc₂ ∧ st₁ = st₂ ∧ d₁ = d₂) :=
                fun h => hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
              simp only [true_and]
              have hrhs0 : (if (qs₁ = qs₂ ∧ ca₁ = ca₂ ∧ dm₁ = dm₂ ∧ sc₁ = sc₂ ∧ st₁ = st₂) ∧ d₁ = d₂
                  then (1 : ℂ) else 0) = 0 := by
                split_ifs with hc
                · exact absurd ⟨hc.1.1, hc.1.2.1, hc.1.2.2.1, hc.1.2.2.2.1, hc.1.2.2.2.2, hc.2⟩ hneq
                · rfl
              rw [hrhs0]
              refine Finset.sum_eq_zero fun st _ => Finset.sum_eq_zero fun d _ => ?_
              by_cases hd : d₁ = d
              · subst hd
                have h2 : ¬ (qs₂ = qs₁ ∧ ca₂ = ca₁ ∧ dm₂ = dm₁ ∧ sc₂ = sc₁ ∧ d₂ = d₁) :=
                  fun h => hbase ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩
                simp [h2]
              · simp [hd]
          · intro sc _ hsc; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              by simp [Ne.symm hsc]
          · simp
        · intro dm _ hdm; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hdm]
        · simp
      · intro ca _ hca; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hca]
      · simp
    · intro qs _ hqs; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hqs]
    · simp
  -- Assemble full uncontrolled circuit and classical decoder!
  let fullSteps : List (UncontrolledAbstractStep (FullWork2S K_cal M_grid S_max T_max a_H n) n) :=
    stage1Steps ++ stage2ASteps ++ [.localU U_stage2B hU_stage2B]
  let decodeW : FullWork2S K_cal M_grid S_max T_max a_H n × QubitVec n → Out := fun ⟨⟨qs, _, _, _, st⟩, _⟩ =>
    let runs : Fin K_cal → Fin M_grid := fun i => (qs i).1
    match st with
    | Sum.inl (idx, _) =>
        match invEmb (emb_runs runs) idx with
        | some t => P_prot.output ⟨runs, t⟩
        | none => defaultOut
    | Sum.inr _ => defaultOut
  let prog := compileUncontrolledAbstractProg fullSteps decodeW defaultOut
  -- Bound `prog.queryCount ≤ 2 * Q_det` (and `= 0` when `Q_det = 0`)!
  have hq_prog : prog.queryCount =
      K_cal * (if P_prot.m_bits = 0 then 0 else 1 + 4 * (M_grid - 1)) + 5 * S_max := by
    dsimp only [prog, fullSteps]
    rw [compileUncontrolledAbstractProg_queryCount, queryCount_append, queryCount_append,
      hq_stage1, hq_stage2A]
    have h0 : queryCount ([.localU U_stage2B hU_stage2B] :
        List (UncontrolledAbstractStep (FullWork2S K_cal M_grid S_max T_max a_H n) n)) = 0 := rfl
    rw [h0, add_zero]
  have hq_stage1_le : K_cal * (if P_prot.m_bits = 0 then 0 else 1 + 4 * (M_grid - 1)) ≤
      2 * P_prot.calQueries := by
    unfold TwoStageGradProtocol.calQueries
    by_cases hm : P_prot.m_bits = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have hge1 : 1 ≤ M_grid - 1 := by
        have h2 : 2 ≤ 2 ^ P_prot.m_bits := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.pos_of_ne_zero hm)
          simpa using this
        dsimp only [M_grid]; omega
      have h5 : 1 + 4 * (M_grid - 1) ≤ 8 * (M_grid - 1) := by omega
      calc K_cal * (1 + 4 * (M_grid - 1))
          ≤ K_cal * (8 * (M_grid - 1)) := Nat.mul_le_mul_left K_cal h5
        _ = 2 * (4 * (K_cal * (M_grid - 1))) := by ring
  have hq_stage2_le : 5 * S_max ≤ 2 * Q_rem := by
    have h4 : 4 * S_max ≤ Q_rem := Nat.mul_div_le Q_rem 4
    omega
  refine ⟨prog, by omega, fun h0 => by omega, ?_⟩
  -- Prove EXACT Born-rule output law equality!
  intro U_prep hU E _ ψ
  rw [compileUncontrolledAbstractProg_probEvent]
  -- Evaluate the state vector after Stage 1, Stage 2A, and Stage 2B!
  let v0 : FullWork2S K_cal M_grid S_max T_max a_H n × QubitVec n → ℂ :=
    (ketTensor (stdBasisKet (FullWork2S K_cal M_grid S_max T_max a_H n) 0)
      (stdBasisKet (QubitVec n) 0)).vec
  let vS1 := evalUnitary stage1Steps U_prep *ᵥ v0
  let vS2A := evalUnitary stage2ASteps U_prep *ᵥ vS1
  let vFinal := U_stage2B *ᵥ vS2A
  have hfull_mv : evalUnitary fullSteps U_prep *ᵥ v0 = vFinal := by
    dsimp only [fullSteps, vFinal, vS2A, vS1]
    rw [evalUnitary_append, evalUnitary_append]
    simp only [evalUnitary, Matrix.one_mul, toUnitary, ← Matrix.mulVec_mulVec]
  rw [hfull_mv]
  -- Step A: Exact product form of `vS1` after `K_cal` independent QPE slots!
  let qpeVec : Fin M_grid × QubitVec a_H × QubitVec n → ℂ := fun p =>
    (evalUnitary oneQpeSteps U_prep *ᵥ
      (ketTensor (stdBasisKet (Fin M_grid × QubitVec a_H) 0) (stdBasisKet (QubitVec n) 0)).vec)
      ((p.1, p.2.1), p.2.2)
  have hvS1_eq : ∀ (qs : QpeSlotsT K_cal M_grid a_H n) (ca : Fin S_max → QubitVec a_H)
      (dm : Fin S_max → QubitVec n) (sc : QubitVec a_H)
      (st : StineRegOf T_max S_max n) (d : QubitVec n),
      vS1 ((qs, ca, dm, sc, st), d) =
        if ca = 0 ∧ dm = 0 ∧ sc = 0 ∧ st = Sum.inr 0 ∧ d = 0 then
          ∏ i : Fin K_cal, qpeVec (qs i)
        else 0 := by
    have hpref : ∀ (k : ℕ) (hk : k ≤ K_cal) (qs : QpeSlotsT K_cal M_grid a_H n)
        (ca : Fin S_max → QubitVec a_H) (dm : Fin S_max → QubitVec n)
        (sc : QubitVec a_H) (st : StineRegOf T_max S_max n) (d : QubitVec n),
        (evalUnitary (stage1Prefix k hk) U_prep *ᵥ v0) ((qs, ca, dm, sc, st), d) =
          if ca = 0 ∧ dm = 0 ∧ sc = 0 ∧ st = Sum.inr 0 ∧ d = 0 then
            ∏ i : Fin K_cal,
              if i.val < k then qpeVec (qs i)
              else (if qs i = 0 then 1 else 0)
          else 0 := by
      intro k
      induction k with
      | zero =>
        intro _ qs ca dm sc st d
        simp only [stage1Prefix, evalUnitary, Matrix.one_mulVec, v0, ketTensor, stdBasisKet,
          Nat.not_lt_zero]
        have hz : (0 : FullWork2S K_cal M_grid S_max T_max a_H n) = (0, 0, 0, 0, Sum.inr 0) := rfl
        rw [hz]
        by_cases hrest : ca = 0 ∧ dm = 0 ∧ sc = 0 ∧ st = Sum.inr 0 ∧ d = 0
        · rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte, Prod.mk.injEq, mul_one]
          by_cases hqs : qs = 0
          · subst hqs; simp
          · simp only [hqs]
            have hex : ∃ i : Fin K_cal, qs i ≠ 0 := by
              by_contra hall; push Not at hall; exact hqs (funext hall)
            rcases hex with ⟨i, hi⟩
            exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
        · have hneq : ¬ ((qs, ca, dm, sc, st) = (0, 0, 0, 0, Sum.inr 0) ∧ d = 0) := by
            rintro ⟨h1, hd⟩
            rcases Prod.mk.inj h1 with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨hca, h3⟩
            rcases Prod.mk.inj h3 with ⟨hdm, h4⟩; rcases Prod.mk.inj h4 with ⟨hsc, hst⟩
            exact hrest ⟨hca, hdm, hsc, hst, hd⟩
          simp only [hrest, ↓reduceIte]
          by_cases h1 : (qs, ca, dm, sc, st) = (0, 0, 0, 0, Sum.inr 0)
          · have hd : d ≠ 0 := fun hd => hneq ⟨h1, hd⟩
            simp [h1, hd]
          · simp [h1]
      | succ k ih =>
        intro hk qs ca dm sc st d
        change (evalUnitary (stage1Prefix k (Nat.le_of_succ_le hk) ++ stage1SlotSteps ⟨k, hk⟩) U_prep *ᵥ v0)
          ((qs, ca, dm, sc, st), d) = _
        rw [evalUnitary_append, ← Matrix.mulVec_mulVec]
        set iK : Fin K_cal := ⟨k, hk⟩
        dsimp only [stage1SlotSteps]
        rw [UncontrolledAbstractStep.equivSteps_evalUnitary]
        rw [Matrix.mulVec, dotProduct]
        simp only [Fintype.sum_prod_type]
        let fSlot : Fin M_grid × QubitVec a_H × QubitVec n → QpeSlotsT K_cal M_grid a_H n := fun q =>
          Function.update qs iK q
        have hsub :
            (∑ qs' : QpeSlotsT K_cal M_grid a_H n, ∑ ca' : Fin S_max → QubitVec a_H,
              ∑ dm' : Fin S_max → QubitVec n, ∑ sc' : QubitVec a_H,
              ∑ st' : StineRegOf T_max S_max n, ∑ d' : QubitVec n,
                reindexMat ((stage1Equiv iK).prodCongr (Equiv.refl (QubitVec n)))
                  (evalUnitary (runOnSwappedSlot (Rest := stage1Rest iK) oneQpeSteps) U_prep)
                  ((qs, ca, dm, sc, st), d) ((qs', ca', dm', sc', st'), d') *
                (evalUnitary (stage1Prefix k (Nat.le_of_succ_le hk)) U_prep *ᵥ v0)
                  ((qs', ca', dm', sc', st'), d')) =
            ∑ q' : Fin M_grid × QubitVec a_H × QubitVec n,
              evalUnitary oneQpeSteps U_prep (((qs iK).1, (qs iK).2.1), (qs iK).2.2)
                ((q'.1, q'.2.1), q'.2.2) *
              (evalUnitary (stage1Prefix k (Nat.le_of_succ_le hk)) U_prep *ᵥ v0)
                ((fSlot q', ca, dm, sc, st), d) := by
          have h1 : ∀ qs' ca' dm' sc' st' d',
              reindexMat ((stage1Equiv iK).prodCongr (Equiv.refl (QubitVec n)))
                (evalUnitary (runOnSwappedSlot (Rest := stage1Rest iK) oneQpeSteps) U_prep)
                ((qs, ca, dm, sc, st), d) ((qs', ca', dm', sc', st'), d') =
              if (splitSlotEquiv iK qs).2 = (splitSlotEquiv iK qs').2 ∧
                  ca = ca' ∧ dm = dm' ∧ sc = sc' ∧ st = st' ∧ d = d' then
                evalUnitary oneQpeSteps U_prep (((qs iK).1, (qs iK).2.1), (qs iK).2.2)
                  (((qs' iK).1, (qs' iK).2.1), (qs' iK).2.2)
              else 0 := fun qs' ca' dm' sc' st' d' => by
            simp only [reindexMat, Matrix.of_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
              Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
            rw [runOnSwappedSlot_evalUnitary]
            simp only [stage1Equiv, Equiv.symm_mk, Equiv.coe_fn_mk, splitSlotEquiv]
            by_cases h : (fun j : {j : Fin K_cal // j ≠ iK} => qs j.1) =
                  (fun j : {j : Fin K_cal // j ≠ iK} => qs' j.1) ∧
                ca = ca' ∧ dm = dm' ∧ sc = sc' ∧ st = st' ∧ d = d'
            · simp [h]
            · simp only [h, ↓reduceIte]
              refine ite_eq_right_iff.mpr fun h1 => ?_
              exact (h ⟨congrArg Prod.fst h1.1, congrArg (fun p => p.2.1) h1.1,
                congrArg (fun p => p.2.2.1) h1.1, congrArg (fun p => p.2.2.2.1) h1.1,
                congrArg (fun p => p.2.2.2.2) h1.1, h1.2⟩).elim
          simp_rw [h1]
          have hinner_eq : ∀ qs' : QpeSlotsT K_cal M_grid a_H n,
              (∑ ca' : Fin S_max → QubitVec a_H, ∑ dm' : Fin S_max → QubitVec n, ∑ sc' : QubitVec a_H,
                ∑ st' : StineRegOf T_max S_max n, ∑ d' : QubitVec n,
                  (if (splitSlotEquiv iK qs).2 = (splitSlotEquiv iK qs').2 ∧
                      ca = ca' ∧ dm = dm' ∧ sc = sc' ∧ st = st' ∧ d = d' then
                    evalUnitary oneQpeSteps U_prep (((qs iK).1, (qs iK).2.1), (qs iK).2.2)
                      (((qs' iK).1, (qs' iK).2.1), (qs' iK).2.2)
                  else 0) *
                  (evalUnitary (stage1Prefix k (Nat.le_of_succ_le hk)) U_prep *ᵥ v0)
                    ((qs', ca', dm', sc', st'), d')) =
              if (splitSlotEquiv iK qs).2 = (splitSlotEquiv iK qs').2 then
                evalUnitary oneQpeSteps U_prep (((qs iK).1, (qs iK).2.1), (qs iK).2.2)
                  (((qs' iK).1, (qs' iK).2.1), (qs' iK).2.2) *
                (evalUnitary (stage1Prefix k (Nat.le_of_succ_le hk)) U_prep *ᵥ v0)
                  ((qs', ca, dm, sc, st), d)
              else 0 := fun qs' => by
            rw [Finset.sum_eq_single ca]
            · rw [Finset.sum_eq_single dm]
              · rw [Finset.sum_eq_single sc]
                · rw [Finset.sum_eq_single st]
                  · rw [Finset.sum_eq_single d]
                    · by_cases hsp : (splitSlotEquiv iK qs).2 = (splitSlotEquiv iK qs').2 <;>
                        simp [hsp]
                    · intro d' _ hd'; simp [Ne.symm hd']
                    · simp
                  · intro st' _ hst'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hst']
                  · simp
                · intro sc' _ hsc'; refine Finset.sum_eq_zero fun _ _ =>
                    Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hsc']
                · simp
              · intro dm' _ hdm'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hdm']
              · simp
            · intro ca' _ hca'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hca']
            · simp
          simp_rw [hinner_eq]
          have hsub0 : (∑ qs' ∈ Finset.univ.image fSlot,
                if (splitSlotEquiv iK qs).2 = (splitSlotEquiv iK qs').2 then
                  evalUnitary oneQpeSteps U_prep (((qs iK).1, (qs iK).2.1), (qs iK).2.2)
                    (((qs' iK).1, (qs' iK).2.1), (qs' iK).2.2) *
                  (evalUnitary (stage1Prefix k (Nat.le_of_succ_le hk)) U_prep *ᵥ v0)
                    ((qs', ca, dm, sc, st), d)
                else 0) =
              ∑ qs' : QpeSlotsT K_cal M_grid a_H n,
                if (splitSlotEquiv iK qs).2 = (splitSlotEquiv iK qs').2 then
                  evalUnitary oneQpeSteps U_prep (((qs iK).1, (qs iK).2.1), (qs iK).2.2)
                    (((qs' iK).1, (qs' iK).2.1), (qs' iK).2.2) *
                  (evalUnitary (stage1Prefix k (Nat.le_of_succ_le hk)) U_prep *ᵥ v0)
                    ((qs', ca, dm, sc, st), d)
                else 0 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun qs' _ hqs' => ?_
            by_cases hsp : (splitSlotEquiv iK qs).2 = (splitSlotEquiv iK qs').2
            · exfalso; apply hqs'
              refine Finset.mem_image.mpr ⟨qs' iK, Finset.mem_univ _, ?_⟩
              funext j
              by_cases hj : j = iK
              · subst hj; simp [fSlot]
              · simp only [fSlot, Function.update_of_ne hj]
                exact congrFun hsp ⟨j, hj⟩
            · simp [hsp]
          rw [← hsub0, Finset.sum_image (g := fSlot) (fun a₁ _ a₂ _ ha => by
            have := congrFun ha iK; simpa [fSlot] using this)]
          refine Finset.sum_congr rfl fun q' _ => ?_
          have hsp : (splitSlotEquiv iK qs).2 = (splitSlotEquiv iK (fSlot q')).2 := by
            funext ⟨j, hj⟩; simp [splitSlotEquiv, fSlot, Function.update_of_ne hj]
          simp [hsp, fSlot]
        rw [hsub]
        simp_rw [ih (Nat.le_of_succ_le hk)]
        by_cases hrest : ca = 0 ∧ dm = 0 ∧ sc = 0 ∧ st = Sum.inr 0 ∧ d = 0
        · rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single (0 : Fin M_grid × QubitVec a_H × QubitVec n)]
          · have hq0 : qpeVec (qs iK) =
                evalUnitary oneQpeSteps U_prep (((qs iK).1, (qs iK).2.1), (qs iK).2.2) ((0, 0), 0) := by
              dsimp only [qpeVec]
              simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single (0 : Fin M_grid)]
              · rw [Finset.sum_eq_single (0 : QubitVec a_H)]
                · rw [Finset.sum_eq_single (0 : QubitVec n)]
                  · simp [ketTensor, stdBasisKet]
                  · intro x _ hx; simp [ketTensor, stdBasisKet, hx]
                  · simp
                · intro a _ ha; refine Finset.sum_eq_zero fun x _ => by simp [ketTensor, stdBasisKet, ha]
                · simp
              · intro x _ hx; refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d' _ =>
                  by simp [ketTensor, stdBasisKet, hx]
              · simp
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ iK),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ iK)]
            have her : (∏ i ∈ Finset.univ.erase iK,
                if i.val < k then qpeVec (fSlot 0 i) else if fSlot 0 i = 0 then 1 else 0) =
              ∏ i ∈ Finset.univ.erase iK,
                if i.val < k + 1 then qpeVec (qs i) else if qs i = 0 then 1 else 0 :=
              Finset.prod_congr rfl fun i hi => by
                have hne := Finset.ne_of_mem_erase hi
                have hne_v : i.val ≠ k := fun h => hne (Fin.ext h)
                have hiff : i.val < k ↔ i.val < k + 1 := by omega
                simp [fSlot, Function.update_of_ne hne, hiff]
            have h0_t : (((0 : Fin M_grid × QubitVec a_H × QubitVec n).1,
                (0 : Fin M_grid × QubitVec a_H × QubitVec n).2.1),
                (0 : Fin M_grid × QubitVec a_H × QubitVec n).2.2) = ((0, 0), 0) := rfl
            rw [h0_t, her, ← hq0]
            simp only [fSlot, Function.update_self, iK, lt_irrefl, ↓reduceIte, Nat.lt_succ_self,
              one_mul]
          · intro q' _ hq'
            have h0 : (∏ i : Fin K_cal, if i.val < k then qpeVec (fSlot q' i)
                else if fSlot q' i = 0 then 1 else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ iK) (by simp [iK, fSlot, hq'])
            rw [h0, mul_zero]
          · simp
        · simp [hrest]
    intro qs ca dm sc st d
    have h := hpref K_cal le_rfl qs ca dm sc st d
    have hall : ∀ i : Fin K_cal, i.val < K_cal := fun i => i.isLt
    simpa only [hall, ↓reduceIte] using h
  -- Step B: Exact product form of `vS2A` after `S_max` Stage-2A ticks!
  have hvS2A_eq : ∀ (qs : QpeSlotsT K_cal M_grid a_H n) (ca : Fin S_max → QubitVec a_H)
      (dm : Fin S_max → QubitVec n) (sc : QubitVec a_H)
      (st : StineRegOf T_max S_max n) (d : QubitVec n),
      vS2A ((qs, ca, dm, sc, st), d) =
        match st with
        | Sum.inl _ => 0
        | Sum.inr hall =>
            if sc = 0 ∧ d = 0 then
              let runs : Fin K_cal → Fin M_grid := fun i => (qs i).1
              (∏ i : Fin K_cal, qpeVec (qs i)) *
              (∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ (P_prot.rOf runs) (N_max runs) S_max c.val
                (packCopies ca hall c)) *
              (∏ s : Fin S_max, stage2ADumKet ψ (P_prot.rOf runs) (N_max runs) S_max s.val (dm s))
            else 0 := by
    intro qs ca dm sc st d
    have hinl_zero : ∀ (a : WInl2S K_cal M_grid S_max T_max a_H n) (d' : QubitVec n),
        vS1 (e2AFull (Sum.inl a), d') = 0 := fun ⟨qr, runs, ca', dm', sc', th⟩ d' => by
      change vS1 ((eQpeSplit.symm (runs, qr), ca', dm', sc', Sum.inl th), d') = 0
      rw [hvS1_eq]; simp
    have hbridge := liftStage2A_evalUnitary_mulVec_inr e2AFull
      (liftIdSteps (C := QpeRestT K_cal a_H n)
        (stage2APrefixSteps (CalRuns := Fin K_cal → Fin M_grid) S_max
          (fun r => P_prot.rOf r) N_max U_H hU_H S_max le_rfl))
      U_prep vS1 hinl_zero
    cases st with
    | inl th =>
      have harg : (qs, ca, dm, sc, Sum.inl th) =
          e2AFull (Sum.inl ((eQpeSplit qs).2, (eQpeSplit qs).1, ca, dm, sc, th)) := rfl
      dsimp only [vS2A, stage2ASteps]
      rw [harg]
      exact hbridge.1 _ d
    | inr hall =>
      let qr := (eQpeSplit qs).2
      let runs := (eQpeSplit qs).1
      have harg : (qs, ca, dm, sc, Sum.inr hall) =
          e2AFull (Sum.inr (qr, runs, packCopies ca hall, dm, sc)) := by
        dsimp only [e2AFull, qr, runs, eQpeSplit, packCopies, unpackAnc, unpackHall]
        rcases unpack_packCopies2S ca hall with ⟨h1, h2⟩
        simp [h1, h2]
      dsimp only [vS2A, stage2ASteps]
      rw [harg, hbridge.2]
      simp_rw [liftIdSteps_evalUnitary]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single qr]
      · simp only [liftCtrlMatrix, Matrix.of_apply, ↓reduceIte]
        have hv1_match : ∀ (w2 : Stage2AWork (Fin K_cal → Fin M_grid) S_max a_H n) (d' : QubitVec n),
            vS1 (e2AFull (Sum.inr (qr, w2)), d') =
              stage2AStateAt S_max P_prot.rOf N_max U_H hU_H ψ
                (fun runs' => ∏ i : Fin K_cal, qpeVec (runs' i, qr i)) 0 (w2, d') := by
          rintro ⟨runs', cp', dm', sc'⟩ d'
          change vS1 ((eQpeSplit.symm (runs', qr), unpackAnc cp', dm', sc', Sum.inr (unpackHall cp')), d') = _
          rw [hvS1_eq]
          simp only [stage2AStateAt, Sum.inr.injEq]
          have hcp_zero : (unpackAnc cp' = 0 ∧ unpackHall cp' = 0) ↔ cp' = 0 := by
            constructor
            · rintro ⟨h1, h2⟩; funext c
              have ha := congrFun h1 c; have hh := congrFun h2 c
              have hfd : ((cp' c).1, (cp' c).2.2) = (0, 0) := by
                have hq0 : qubitProdEquiv n (0, 0) = 0 := by
                  funext j; refine Fin.cases ?_ ?_ j <;> simp [qubitProdEquiv]
                exact (qubitProdEquiv n).injective (hh.trans hq0.symm)
              rcases Prod.mk.inj hfd with ⟨hf0, hd0⟩
              exact Prod.ext hf0 (Prod.ext ha hd0)
            · rintro rfl; constructor
              · funext c; rfl
              · funext c; funext j; refine Fin.cases ?_ ?_ j <;> simp [unpackHall, unpackHall2S, qubitProdEquiv]
          have hprod_cp : (∏ c : Fin S_max,
                stage2ACopyKet U_H hU_H ψ (P_prot.rOf runs') (N_max runs') 0 c.val (cp' c)) =
              if cp' = 0 then 1 else 0 := by
            have h0 : ∀ c : Fin S_max,
                stage2ACopyKet U_H hU_H ψ (P_prot.rOf runs') (N_max runs') 0 c.val (cp' c) =
                if cp' c = 0 then 1 else 0 := fun c => by
              simp [stage2ACopyKet, stdBasisKet]
            simp_rw [h0]
            by_cases hcp : cp' = 0
            · subst hcp; simp
            · simp only [hcp, ↓reduceIte]
              have hex : ∃ c, cp' c ≠ 0 := by
                by_contra ha; push Not at ha; exact hcp (funext ha)
              rcases hex with ⟨c, hc⟩
              exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])
          have hprod_dm : (∏ s : Fin S_max,
                stage2ADumKet ψ (P_prot.rOf runs') (N_max runs') 0 s.val (dm' s)) =
              if dm' = 0 then 1 else 0 := by
            have h0 : ∀ s : Fin S_max,
                stage2ADumKet ψ (P_prot.rOf runs') (N_max runs') 0 s.val (dm' s) =
                if dm' s = 0 then 1 else 0 := fun s => by
              simp [stage2ADumKet, stdBasisKet]
            simp_rw [h0]
            by_cases hdm : dm' = 0
            · subst hdm; simp
            · simp only [hdm, ↓reduceIte]
              have hex : ∃ s, dm' s ≠ 0 := by
                by_contra ha; push Not at ha; exact hdm (funext ha)
              rcases hex with ⟨s, hs⟩
              exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
          rw [hprod_cp, hprod_dm]
          by_cases hsd : sc' = 0 ∧ d' = 0
          · rcases hsd with ⟨rfl, rfl⟩
            by_cases hcp : cp' = 0
            · subst hcp
              rcases hcp_zero.mpr rfl with ⟨hu1, hu2⟩
              by_cases hdm : dm' = 0
              · simp [hu1, hu2, hdm, eQpeSplit, qpeSplitEquiv]
              · simp [hu1, hu2, hdm]
            · have hcu : ¬ (unpackAnc cp' = 0 ∧ unpackHall cp' = 0) := fun h => hcp (hcp_zero.mp h)
              by_cases ha : unpackAnc cp' = 0
              · have hh : unpackHall cp' ≠ 0 := fun hh => hcu ⟨ha, hh⟩
                simp [hcp, ha, hh]
              · simp [hcp, ha]
          · have hnot : ¬ (unpackAnc cp' = 0 ∧ dm' = 0 ∧ sc' = 0 ∧ unpackHall cp' = 0 ∧ d' = 0) :=
              fun h => hsd ⟨h.2.2.1, h.2.2.2.2⟩
            simp [hsd, hnot]
        simp_rw [hv1_match]
        have happ := congrFun (stage2APrefixSteps_action (CalRuns := Fin K_cal → Fin M_grid)
            S_max (fun r => P_prot.rOf r) N_max U_H hU_H U_prep hU
            S_max le_rfl (fun runs' => ∏ i : Fin K_cal, qpeVec (runs' i, qr i)))
          ((runs, packCopies ca hall, dm, sc), d)
        simpa only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, stage2AStateAt, runs, qr,
          eQpeSplit, qpeSplitEquiv, Equiv.coe_fn_mk] using happ
      · intro qr' _ hqr'
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [liftCtrlMatrix, Ne.symm hqr']
      · simp
  -- Step C: Apply Stage 2B (`U_stage2B`) and evaluate the EXACT Born-rule event probability!
  have hvFinal_eq : ∀ (qs : QpeSlotsT K_cal M_grid a_H n) (ca : Fin S_max → QubitVec a_H)
      (dm : Fin S_max → QubitVec n) (sc : QubitVec a_H)
      (st : StineRegOf T_max S_max n) (d : QubitVec n),
      vFinal ((qs, ca, dm, sc, st), d) =
        if sc = 0 ∧ d = 0 then
          let runs : Fin K_cal → Fin M_grid := fun i => (qs i).1
          (∏ i : Fin K_cal, qpeVec (qs i)) *
          (∏ s : Fin S_max, stage2ADumKet ψ (P_prot.rOf runs) (N_max runs) S_max s.val (dm s)) *
          ((halmosStinespringUnitary (Λ_runs runs) *ᵥ
            (fun st' : StineRegOf T_max S_max n =>
              match st' with
              | Sum.inl _ => 0
              | Sum.inr hall =>
                  ∏ c : Fin S_max, stage2ACopyKet U_H hU_H ψ (P_prot.rOf runs) (N_max runs) S_max c.val
                    (packCopies ca hall c))) st)
        else 0 := by
    intro qs ca dm sc st d
    simp only [vFinal, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, U_stage2B, Matrix.of_apply]
    rw [Finset.sum_eq_single qs]
    · rw [Finset.sum_eq_single ca]
      · rw [Finset.sum_eq_single dm]
        · rw [Finset.sum_eq_single sc]
          · have hd_sum : ∀ st' : StineRegOf T_max S_max n,
                (∑ d' : QubitVec n,
                  (if qs = qs ∧ ca = ca ∧ dm = dm ∧ sc = sc ∧ d = d' then
                    halmosStinespringUnitary (Λ_runs fun i => (qs i).1) st st' else 0) *
                  vS2A ((qs, ca, dm, sc, st'), d')) =
                halmosStinespringUnitary (Λ_runs fun i => (qs i).1) st st' *
                  vS2A ((qs, ca, dm, sc, st'), d) := fun st' => by
              rw [Finset.sum_eq_single d]
              · simp
              · intro d' _ hd'; simp [Ne.symm hd']
              · simp
            rw [Finset.sum_congr rfl fun st' _ => by rw [hd_sum st', hvS2A_eq]]
            by_cases hsd : sc = 0 ∧ d = 0
            · rcases hsd with ⟨rfl, rfl⟩
              simp only [and_self, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun st' _ => ?_
              cases st' with
              | inl _ => simp
              | inr _ => simp; ac_rfl
            · simp only [hsd, ↓reduceIte]
              refine Finset.sum_eq_zero fun st' _ => by cases st' <;> simp
          · intro sc' _ hsc'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              by simp [Ne.symm hsc']
          · simp
        · intro dm' _ hdm'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hdm']
        · simp
      · intro ca' _ hca'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hca']
      · simp
    · intro qs' _ hqs'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hqs']
    · simp
  -- Collapse the Born-rule sum over `FullWork2S × QubitVec n` using `halmosStinespring_marginal_prob`,
  -- `padProtocolGlobalPOVM_measure`, and `uncontrolledQpeSingleRunSteps_marginal`!
  have hrhs_eq :
      probEvent (P_prot.runLaw U_H hU_H finDirac0 (fun _ => 1) hV_id ψ)
        (fun τ => E (P_prot.output τ)) =
      ∑ runs : Fin K_cal → Fin M_grid,
        (qpeCalDist U_H hU_H P_prot.m_bits P_prot.k_med ψ runs : ℝ) *
        ∑ t : (P_prot.protOf runs).Transcript,
          if E (P_prot.output ⟨runs, t⟩) then
            ((P_prot.protOf runs).transcriptLaw
              (AdaptiveBatchProtocol.iidSupply
                (ampSuffixState U_H hU_H finDirac0 (fun _ => 1) hV_id (P_prot.rOf runs) ψ)) t : ℝ)
          else 0 := by
    unfold probEvent
    rw [Finset.sum_filter, TwoStageGradProtocol.runLaw, probBindSigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun runs _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hE : E (P_prot.output ⟨runs, t⟩)
    · simp [hE]; rfl
    · simp [hE]
  rw [hrhs_eq]
  simp only [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp eQpeSplit.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun runs _ =>
    compileTwoStage_runs_marginal U_H hU_H U_prep hU P_prot S_max T_max N_max
      hN_cap hN_fit hN_le_S emb_runs defaultOut E qpeVec
      (fun p => uncontrolledQpeSingleRunSteps_marginal P_prot.m_bits U_H hU_H U_prep hU p)
      vFinal decodeW hvFinal_eq
      (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) runs

end LowVarianceUncontrolledCompiler

/-! ## Section 2: Unified Single-Model Coherent Upper Bound & Boundary Checks (Item 11) -/

section UnifiedUncontrolledPropL2UB

/-- **Unified Coherent Query Bound Constant for Proposition L.2 (Item 11):**
    Covers BOTH the low-variance compiled `TwoStageGradProtocol` branch (`≤ 2 * QBound_tomo`)
    and the high-variance uncontrolled Huggins branch (`Õ(L n^{3/2})`) inside ONE single
    `UncontrolledStatePrepProgram` model! -/
def unifiedPropL2QueryBound (n : ℕ) (L d ε : ℝ) : ℝ :=
  let coh := operationalCoherentGradInstance
  (1037232000000 * (1 + generalTomoOracle.constC) + 10 * coh.constC) * L *
    min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) *
    ((paperLog (n : ℝ)) ^ 5 +
      (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^ coh.logExp)

/-- **Unified Single-Model Proposition L.2 Coherent Upper Bound (Item 11):**
    For every admissible even ≤2-body `H : FermionicObjective n` (`n ≥ 6`, `0 < H.lambdaH`),
    variance promise `0 ≤ d ≤ H.lambdaH`, and error `0 < ε`:
    - Derives the exact Hermitian LCU block encoding `U_H` internally from known `H` (NO `U_H` or
      `hBE_H` argument required!),
    - Constructs **ONE SINGLE `prog : UncontrolledStatePrepProgram n (FullExcPool n → ℝ)`**
      BEFORE quantifying over `U_prep` (using ONLY ordinary `U` and `U†`, ZERO controlled unknown calls!),
    - Achieves:
      1. **Zero queries** (`prog.queryCount = 0`) whenever `d ≤ ε / 2`,
      2. **Worst-case `Õ(L min(d / ε, n √n))` queries** (`≤ unifiedPropL2QueryBound n L d ε`)
         whenever `ε / 2 < d`,
      3. **Simultaneous `≥ 2 / 3` accuracy** across ALL `FullExcPool n` derivatives on EVERY
         unknown `U_prep ∈ unitaryGroup (QubitVec n) ℂ` whose prepared state `ψ = U_prep |0^n⟩`
         satisfies `Δ_H(ψ) ≤ d`! -/
theorem prop_gradient_cost_unified_uncontrolled_ub
    {n : ℕ} (hn : 6 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {d ε : ℝ} (hd0 : 0 ≤ d) (hd_le : d ≤ H.lambdaH) (hε : 0 < ε) :
    let L := H.lambdaH / ε
    ∃ prog : UncontrolledStatePrepProgram n (FullExcPool n → ℝ),
      (d ≤ ε / 2 → prog.queryCount = 0) ∧
      (ε / 2 < d → (prog.queryCount : ℝ) ≤ unifiedPropL2QueryBound n L d ε) ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ e : FullExcPool n, |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) := by
  intro L
  -- Regime 1: `d ≤ ε / 2` — exact `0`-query constant-zero `UncontrolledStatePrepProgram`!
  by_cases hd_small : d ≤ ε / 2
  · refine ⟨UncontrolledStatePrepProgram.constOut n (fun _ => 0), fun _ => rfl,
      fun hgt => (not_lt_of_ge hd_small hgt).elim, fun U_prep hU hΔ => ?_⟩
    set ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
    have hzero : ∀ e : FullExcPool n,
        |(0 : ℝ) - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε := fun e =>
      (prop_gradient_cost_operational operationalCoherentGradInstance n hn hlam hd0 hd_le hε).1
        hd_small H ψ hΔ e
    have h1 := UncontrolledStatePrepProgram.constOut_probEvent_eq_one n (fun _ : FullExcPool n => (0 : ℝ))
      U_prep hU (fun est => ∀ e : FullExcPool n, |est e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)
      hzero
    linarith
  -- Regimes 2 & 3: `ε / 2 < d`.
  have hd_gt : ε / 2 < d := not_le.mp hd_small
  have hL_pos : 0 < L := div_pos hlam hε
  have hC_tomo := generalTomoOracle.constC_pos
  have hC_coh := operationalCoherentGradInstance.constC_pos
  have hlogn_nn : 0 ≤ (paperLog (n : ℝ)) ^ 5 := pow_nonneg (paperLog_pos _).le 5
  have hlogc_nn : 0 ≤ (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^
      operationalCoherentGradInstance.logExp := pow_nonneg (paperLog_pos _).le _
  by_cases hregime : d / ε ≤ (n : ℝ) * Real.sqrt (n : ℝ)
  · -- Regime 2 (Low Variance `d / ε ≤ n √n`): derive `U_H` from `H` and compile `TwoStageGradProtocol`!
    obtain ⟨U_H, hU_H, _hU_H_herm, hBE_H⟩ := fermionicObjective_lcu_block_encoding H hlam
    obtain ⟨P_prot, hq_prot, hacc_prot⟩ :=
      prop_gradient_cost_query_ub_tomo generalTomoOracle (by omega : 2 ≤ n) H hlam U_H hBE_H hε hd_gt
    set QBound_tomo : ℝ := (518616000000 * (1 + generalTomoOracle.constC)) * L * (d / ε) *
      (paperLog (n : ℝ)) ^ 5
    have hQBound_nn : 0 ≤ QBound_tomo := by
      have : 0 ≤ d / ε := div_nonneg hd0 hε.le
      positivity
    let Q_det : ℕ := Nat.floor QBound_tomo
    have hcap : ∀ τ : P_prot.Transcript, P_prot.totalQueries τ ≤ Q_det := fun τ =>
      Nat.le_floor (hq_prot τ)
    obtain ⟨prog, hq_prog, _hq0, hlaw_eq⟩ :=
      compileTwoStageToUncontrolled U_H hU_H P_prot Q_det hcap (fun _ => 0)
    refine ⟨prog, fun hle => (not_lt_of_ge hle hd_gt).elim, fun _ => ?_, fun U_prep hU hΔ => ?_⟩
    · have hmin : min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) = d / ε := min_eq_left hregime
      have hqR : (prog.queryCount : ℝ) ≤ 2 * QBound_tomo := by
        have h1 : (prog.queryCount : ℝ) ≤ 2 * (Q_det : ℝ) := by exact_mod_cast hq_prog
        have h2 : (Q_det : ℝ) ≤ QBound_tomo := Nat.floor_le hQBound_nn
        linarith
      dsimp only [unifiedPropL2QueryBound]
      rw [hmin]
      have hd_pos : 0 < d / ε := div_pos (by linarith) hε
      calc (prog.queryCount : ℝ)
          ≤ 2 * QBound_tomo := hqR
        _ = (1037232000000 * (1 + generalTomoOracle.constC)) * L * (d / ε) * (paperLog (n : ℝ)) ^ 5 := by
            dsimp only [QBound_tomo]; ring
        _ ≤ (1037232000000 * (1 + generalTomoOracle.constC) + 10 * operationalCoherentGradInstance.constC) *
              L * (d / ε) * ((paperLog (n : ℝ)) ^ 5 +
                (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^
                  operationalCoherentGradInstance.logExp) := by
            have hfac1 : (1037232000000 * (1 + generalTomoOracle.constC)) * L * (d / ε) ≤
                (1037232000000 * (1 + generalTomoOracle.constC) + 10 * operationalCoherentGradInstance.constC) *
                  L * (d / ε) := by nlinarith [mul_pos hL_pos hd_pos]
            have hfac2 : (paperLog (n : ℝ)) ^ 5 ≤ (paperLog (n : ℝ)) ^ 5 +
                (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^
                  operationalCoherentGradInstance.logExp := by linarith
            exact mul_le_mul hfac1 hfac2 hlogn_nn (by positivity)
    · set ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
      rw [hlaw_eq U_prep hU (fun est => ∀ e : FullExcPool n,
        |est e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)]
      exact hacc_prot ψ hΔ
  · -- Regime 3 (High Variance `n √n < d / ε`): uncontrolled Huggins coherent gradient program!
    have hgt : (n : ℝ) * Real.sqrt (n : ℝ) < d / ε := not_le.mp hregime
    obtain ⟨prog, hq_prog, hacc_prog⟩ :=
      prop_gradient_cost_query_ub_uncontrolled_high (by omega : 1 ≤ n) H hlam hε
    refine ⟨prog, fun hle => (not_lt_of_ge hle hd_gt).elim, fun _ => ?_, fun U_prep hU _ => hacc_prog U_prep hU⟩
    have hmin : min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) = (n : ℝ) * Real.sqrt (n : ℝ) :=
      min_eq_right hgt.le
    dsimp only [unifiedPropL2QueryBound]
    rw [hmin]
    have hns_pos : 0 < (n : ℝ) * Real.sqrt (n : ℝ) := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      positivity
    have hfac1 : (10 * operationalCoherentGradInstance.constC) * L * ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        (1037232000000 * (1 + generalTomoOracle.constC) + 10 * operationalCoherentGradInstance.constC) *
          L * ((n : ℝ) * Real.sqrt (n : ℝ)) := by nlinarith [mul_pos hL_pos hns_pos]
    have hfac2 : (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^
          operationalCoherentGradInstance.logExp ≤
        (paperLog (n : ℝ)) ^ 5 +
          (paperLog (max 2 ((n : ℝ) ^ 4 * (1 + 10 * L * ((n : ℝ) * Real.sqrt (n : ℝ)))))) ^
            operationalCoherentGradInstance.logExp := by linarith
    exact hq_prog.trans (mul_le_mul hfac1 hfac2 hlogc_nn (by positivity))

/-! ### Explicit Item-11 Acceptance Checks Across All Four Variance Regimes -/

/-- **Item 11 Check 1 — Exact Boundary `d = ε / 2`:**
    Obtains ONE `UncontrolledStatePrepProgram` with `prog.queryCount = 0` and `≥ 2/3` accuracy on
    every promised input `Δ_H(U |0⟩) ≤ ε / 2`. -/
theorem prop_gradient_cost_check_boundary
    {n : ℕ} (hn : 6 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε / 2 ≤ H.lambdaH) :
    ∃ prog : UncontrolledStatePrepProgram n (FullExcPool n → ℝ),
      prog.queryCount = 0 ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ ε / 2 →
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ e : FullExcPool n, |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) := by
  obtain ⟨prog, h0, _, hacc⟩ :=
    prop_gradient_cost_unified_uncontrolled_ub hn H hlam (by positivity : (0 : ℝ) ≤ ε / 2) hε_le hε
  exact ⟨prog, h0 le_rfl, hacc⟩

/-- **Item 11 Check 2 — Just Above Boundary `d = ε / 2 + η` (`0 < η`):**
    Obtains ONE `UncontrolledStatePrepProgram` achieving `≤ unifiedPropL2QueryBound n L (ε/2 + η) ε`
    queries and `≥ 2/3` accuracy on every promised input. -/
theorem prop_gradient_cost_check_above_boundary
    {n : ℕ} (hn : 6 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hd_le : ε / 2 + η ≤ H.lambdaH) :
    ∃ prog : UncontrolledStatePrepProgram n (FullExcPool n → ℝ),
      (prog.queryCount : ℝ) ≤ unifiedPropL2QueryBound n (H.lambdaH / ε) (ε / 2 + η) ε ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ ε / 2 + η →
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ e : FullExcPool n, |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) := by
  obtain ⟨prog, _, hq, hacc⟩ :=
    prop_gradient_cost_unified_uncontrolled_ub hn H hlam (by positivity : (0 : ℝ) ≤ ε / 2 + η) hd_le hε
  exact ⟨prog, hq (by linarith), hacc⟩

/-- **Item 11 Check 3 — Exact Crossover `d / ε = n √n` (`d = ε * n √n ≤ λ_H`):**
    At the exact crossover point, BOTH branches agree at `min(d/ε, n√n) = n√n` and ONE
    `UncontrolledStatePrepProgram` achieves `≤ unifiedPropL2QueryBound` and `≥ 2/3` accuracy. -/
theorem prop_gradient_cost_check_crossover
    {n : ℕ} (hn : 6 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε : ℝ} (hε : 0 < ε) (hcross_le : ε * ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ H.lambdaH) :
    let d := ε * ((n : ℝ) * Real.sqrt (n : ℝ))
    d / ε = (n : ℝ) * Real.sqrt (n : ℝ) ∧
    ∃ prog : UncontrolledStatePrepProgram n (FullExcPool n → ℝ),
      (prog.queryCount : ℝ) ≤ unifiedPropL2QueryBound n (H.lambdaH / ε) d ε ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ e : FullExcPool n, |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) := by
  intro d
  have hdiv : d / ε = (n : ℝ) * Real.sqrt (n : ℝ) := by
    dsimp only [d]; exact mul_div_cancel_left₀ _ hε.ne'
  have hn_ge : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have h6 : (6 : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
  have hd_gt : ε / 2 < d := by dsimp only [d]; nlinarith [h6, hε]
  obtain ⟨prog, _, hq, hacc⟩ :=
    prop_gradient_cost_unified_uncontrolled_ub hn H hlam (by positivity) hcross_le hε
  exact ⟨hdiv, prog, hq hd_gt, hacc⟩

/-- **Item 11 Check 4 — Full Variance `d = λ_H` (`ε / 2 < λ_H`):**
    At `d = H.lambdaH`, `min(λ_H / ε, n √n) = min(L, n √n)` and ONE `UncontrolledStatePrepProgram`
    achieves `≤ unifiedPropL2QueryBound n L H.lambdaH ε` and `≥ 2/3` accuracy on EVERY pure state! -/
theorem prop_gradient_cost_check_full_variance
    {n : ℕ} (hn : 6 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε : ℝ} (hε : 0 < ε) (hgt : ε / 2 < H.lambdaH) :
    ∃ prog : UncontrolledStatePrepProgram n (FullExcPool n → ℝ),
      (prog.queryCount : ℝ) ≤ unifiedPropL2QueryBound n (H.lambdaH / ε) H.lambdaH ε ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ H.lambdaH →
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ e : FullExcPool n, |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε) := by
  obtain ⟨prog, _, hq, hacc⟩ :=
    prop_gradient_cost_unified_uncontrolled_ub hn H hlam hlam.le le_rfl hε
  exact ⟨prog, hq hgt, hacc⟩

end UnifiedUncontrolledPropL2UB

/-! ## Section 3: Packaged `λ Z₀` Objective, Occupied-to-Virtual Pool & Specialized Lower Bounds (Item 21) -/

section OccupiedVirtualHardSubfamilyLB

/-- **Packaged One-Term One-Body Objective `H = λ Z₀` (`Item 21`, `app_extensions.tex:139, 408`):**
    Explicit `FermionicObjective n` with a single 2-Majorana (one-body) term `S = {0, 1}`
    (`|S| = 2`, coefficient `-lamH`), whose matrix is **EXACTLY `lamH • Z₀`** and whose
    coefficient ℓ₁ norm is **EXACTLY `lamH`** (for `0 ≤ lamH`)! -/
def oneBodyZ0Objective (n : ℕ) (hn0 : 0 < n) (lamH : ℝ) : FermionicObjective n where
  ι := PUnit
  instFintype := inferInstance
  instDecidableEq := inferInstance
  supp := fun _ => ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 * n)))
  coeff := fun _ => -lamH
  supp_even := fun _ => by
    have hne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Finset.card_pair hne]; exact ⟨1, rfl⟩
  supp_card_pos := fun _ => by
    have hne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Finset.card_pair hne]; omega
  supp_card_le := fun _ => by
    have hne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Finset.card_pair hne]; omega

lemma oneBodyZ0Objective_card_terms (n : ℕ) (hn0 : 0 < n) (lamH : ℝ) :
    Fintype.card (oneBodyZ0Objective n hn0 lamH).ι = 1 := rfl

lemma oneBodyZ0Objective_supp_card (n : ℕ) (hn0 : 0 < n) (lamH : ℝ)
    (a : (oneBodyZ0Objective n hn0 lamH).ι) :
    ((oneBodyZ0Objective n hn0 lamH).supp a).card = 2 := by
  have hne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  exact Finset.card_pair hne

lemma oneBodyZ0Objective_lambdaH_eq (n : ℕ) (hn0 : 0 < n) {lamH : ℝ} (hlam : 0 ≤ lamH) :
    (oneBodyZ0Objective n hn0 lamH).lambdaH = lamH := by
  change ∑ _ : PUnit, |-lamH| = lamH
  simp [abs_neg, abs_of_nonneg hlam]

/-- Exact matrix identity: `majoranaWord n {0, 1} = - pauliMat (singleQubitPauli ⟨0, hn0⟩ .Z)`. -/
lemma majoranaWord_pair01_eq_neg_Z0 (n : ℕ) (hn0 : 0 < n) :
    majoranaWord n ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 * n))) =
      -pauliMat (singleQubitPauli ⟨0, hn0⟩ .Z) := by
  let a0 : Fin (2 * n) := ⟨0, by omega⟩
  let a1 : Fin (2 * n) := ⟨1, by omega⟩
  have hlt : a0 < a1 := by change (0 : ℕ) < 1; omega
  have hne : a0 ≠ a1 := ne_of_lt hlt
  have hsort : ({a0, a1} : Finset (Fin (2 * n))).sort (· ≤ ·) = [a0, a1] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (a := a0) (s := {a1})
      (fun b hb => by simp only [Finset.mem_singleton] at hb; subst hb; exact hlt.le)
      (by simp [hne]), Finset.sort_singleton]
  have hcard : ({a0, a1} : Finset (Fin (2 * n))).card = 2 := Finset.card_pair hne
  have hphase : majoranaPhase 2 = Complex.I := by simp [majoranaPhase]
  unfold majoranaWord
  rw [hcard, hphase, hsort]
  simp only [majoranaListProd, Matrix.mul_one]
  -- Evaluate `Complex.I • (majoranaMat n a0 * majoranaMat n a1)` entrywise!
  have hX0 : majoranaPauli n a0 = singleQubitPauli ⟨0, hn0⟩ .X := by
    funext i; simp only [majoranaPauli, singleQubitPauli, a0]
    by_cases hi : i = ⟨0, hn0⟩
    · subst hi; simp
    · have hpos : ¬ (i.val < 0) ∧ i.val ≠ 0 := ⟨by omega, fun h => hi (Fin.ext h)⟩
      simp [hi, hpos.1, hpos.2]
  have hY0 : majoranaPauli n a1 = singleQubitPauli ⟨0, hn0⟩ .Y := by
    funext i; simp only [majoranaPauli, singleQubitPauli, a1]
    by_cases hi : i = ⟨0, hn0⟩
    · subst hi; simp
    · have hpos : ¬ (i.val < 0) ∧ i.val ≠ 0 := ⟨by omega, fun h => hi (Fin.ext h)⟩
      simp [hi, hpos.1, hpos.2]
  change Complex.I • (pauliMat (majoranaPauli n a0) * pauliMat (majoranaPauli n a1)) = _
  rw [hX0, hY0]
  ext x y
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.neg_apply, smul_eq_mul, pauliMat_apply]
  -- Only `z = Function.update x ⟨0, hn0⟩ (1 - x ⟨0, hn0⟩)` contributes since `X` flips bit 0!
  let i0 : Fin n := ⟨0, hn0⟩
  have hterm : ∀ z : QubitVec n,
      (∏ i : Fin n, pauli1Mat (singleQubitPauli i0 .X i) (x i) (z i)) *
      (∏ i : Fin n, pauli1Mat (singleQubitPauli i0 .Y i) (z i) (y i)) =
      (pauli1Mat .X (x i0) (z i0) * pauli1Mat .Y (z i0) (y i0)) *
      ∏ i ∈ Finset.univ.erase i0,
        (if x i = z i then (1 : ℂ) else 0) * (if z i = y i then (1 : ℂ) else 0) := fun z => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), mul_mul_mul_comm,
        ← Finset.prod_mul_distrib]
    have her : (∏ i ∈ Finset.univ.erase i0,
          pauli1Mat (singleQubitPauli i0 .X i) (x i) (z i) *
            pauli1Mat (singleQubitPauli i0 .Y i) (z i) (y i)) =
        ∏ i ∈ Finset.univ.erase i0,
          (if x i = z i then (1 : ℂ) else 0) * (if z i = y i then (1 : ℂ) else 0) :=
      Finset.prod_congr rfl fun i hi => by
        have hne_i := Finset.ne_of_mem_erase hi
        simp [singleQubitPauli, hne_i, pauli1Mat, Matrix.one_apply]
    rw [her]
    simp only [singleQubitPauli, ↓reduceIte]
  have hsum_rw : (∑ z : QubitVec n,
        (∏ i : Fin n, pauli1Mat (singleQubitPauli ⟨0, hn0⟩ .X i) (x i) (z i)) *
        (∏ i : Fin n, pauli1Mat (singleQubitPauli ⟨0, hn0⟩ .Y i) (z i) (y i))) =
      ∑ z : QubitVec n,
        (pauli1Mat .X (x i0) (z i0) * pauli1Mat .Y (z i0) (y i0)) *
        ∏ i ∈ Finset.univ.erase i0,
          (if x i = z i then (1 : ℂ) else 0) * (if z i = y i then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl fun z _ => hterm z
  rw [hsum_rw]
  by_cases hother : ∀ i ≠ i0, x i = y i
  · let fFlip : Qubit → QubitVec n := fun b => Function.update x i0 b
    have hsub : (∑ z : QubitVec n,
          (pauli1Mat .X (x i0) (z i0) * pauli1Mat .Y (z i0) (y i0)) *
          ∏ i ∈ Finset.univ.erase i0,
            (if x i = z i then (1 : ℂ) else 0) * (if z i = y i then (1 : ℂ) else 0)) =
        ∑ b : Qubit, pauli1Mat .X (x i0) b * pauli1Mat .Y b (y i0) := by
      have hsub0 : (∑ z ∈ Finset.univ.image fFlip,
            (pauli1Mat .X (x i0) (z i0) * pauli1Mat .Y (z i0) (y i0)) *
            ∏ i ∈ Finset.univ.erase i0,
              (if x i = z i then (1 : ℂ) else 0) * (if z i = y i then (1 : ℂ) else 0)) =
          ∑ z : QubitVec n,
            (pauli1Mat .X (x i0) (z i0) * pauli1Mat .Y (z i0) (y i0)) *
            ∏ i ∈ Finset.univ.erase i0,
              (if x i = z i then (1 : ℂ) else 0) * (if z i = y i then (1 : ℂ) else 0) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        have hex : ∃ i ≠ i0, x i ≠ z i := by
          by_contra hall; push Not at hall; apply hz
          refine Finset.mem_image.mpr ⟨z i0, Finset.mem_univ _, ?_⟩
          funext i; by_cases hi : i = i0
          · subst hi; simp [fFlip]
          · simp [fFlip, Function.update_of_ne hi, hall i hi]
        rcases hex with ⟨i, hi, hxz⟩
        have h0 : (∏ j ∈ Finset.univ.erase i0,
            (if x j = z j then (1 : ℂ) else 0) * (if z j = y j then (1 : ℂ) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) (by simp [hxz])
        rw [h0, mul_zero]
      rw [← hsub0, Finset.sum_image (g := fFlip) (fun b₁ _ b₂ _ hb => by
        have := congrFun hb i0; simpa [fFlip] using this)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 : (∏ i ∈ Finset.univ.erase i0,
          (if x i = fFlip b i then (1 : ℂ) else 0) * (if fFlip b i = y i then (1 : ℂ) else 0)) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hne_i := Finset.ne_of_mem_erase hi
          simp [fFlip, Function.update_of_ne hne_i, hother i hne_i]
      rw [h1, mul_one]; simp [fFlip]
    rw [hsub]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have hZ_er : (∏ i ∈ Finset.univ.erase i0, pauli1Mat (singleQubitPauli i0 .Z i) (x i) (y i)) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hne_i := Finset.ne_of_mem_erase hi
        simp [singleQubitPauli, hne_i, pauli1Mat, Matrix.one_apply, hother i hne_i]
    rw [hZ_er, mul_one]
    simp only [singleQubitPauli, Fin.sum_univ_two]
    change Complex.I * (pauli1Mat .X (x i0) 0 * pauli1Mat .Y 0 (y i0) +
      pauli1Mat .X (x i0) 1 * pauli1Mat .Y 1 (y i0)) = -(pauli1Mat .Z (x i0) (y i0))
    generalize x i0 = bx
    generalize y i0 = by_
    fin_cases bx <;> fin_cases by_ <;> simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z]
  · push Not at hother
    rcases hother with ⟨i, hi, hxy⟩
    have hlhs0 : (∑ z : QubitVec n,
        (pauli1Mat .X (x i0) (z i0) * pauli1Mat .Y (z i0) (y i0)) *
        ∏ j ∈ Finset.univ.erase i0,
          (if x j = z j then (1 : ℂ) else 0) * (if z j = y j then (1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      have h0 : (∏ j ∈ Finset.univ.erase i0,
          (if x j = z j then (1 : ℂ) else 0) * (if z j = y j then (1 : ℂ) else 0)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) ?_
        by_cases hxz : x i = z i
        · have hzy : z i ≠ y i := fun h => hxy (hxz.trans h)
          simp [hxz, hzy]
        · simp [hxz]
      rw [h0, mul_zero]
    have hrhs0 : (∏ j : Fin n, pauli1Mat (singleQubitPauli i0 .Z j) (x j) (y j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [singleQubitPauli, hi, pauli1Mat, hxy])
    rw [hlhs0, hrhs0, mul_zero, neg_zero]

/-- **Exact Matrix Packaging Theorem (`Item 21`):**
    `(oneBodyZ0Objective n hn0 lamH).mat = lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z)`. -/
theorem oneBodyZ0Objective_mat_eq (n : ℕ) (hn0 : 0 < n) (lamH : ℝ) :
    (oneBodyZ0Objective n hn0 lamH).mat = lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z) := by
  apply HermitianMat.ext_iff.mpr
  change (∑ _ : PUnit, (-lamH) • majoranaWordHerm n ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 * n)))).mat =
    (lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z)).mat
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, neg_smul,
    HermitianMat.mat_neg, HermitianMat.mat_smul, majoranaWordHerm_mat, pauliHerm_mat,
    majoranaWord_pair01_eq_neg_Z0 n hn0, smul_neg, neg_neg]

/-! ### Occupied-to-Virtual Excitation Subfamily & Canonical Embeddings -/

/-- Occupied-to-virtual single excitations (`i < n/2 ≤ a`) on `n` spin-orbitals. -/
def OccVirtSingleIdx (n : ℕ) : Type :=
  { e : SingleExcIdx n // e.1.1.val < n / 2 ∧ n / 2 ≤ e.1.2.val }

/-- Occupied-to-virtual double excitations (`i₁ < i₂ < n/2 ≤ a₁ < a₂`) on `n` spin-orbitals. -/
def OccVirtDoubleIdx (n : ℕ) : Type :=
  { e : DoubleExcIdx n // e.1.1.2.val < n / 2 ∧ n / 2 ≤ e.1.2.1.val }

/-- Occupied-to-virtual ADAPT-VQE excitation pool (occupied modes `{0, ..., n/2 - 1}`,
    virtual modes `{n/2, ..., n - 1}`). -/
abbrev OccVirtPool (n : ℕ) : Type := OccVirtSingleIdx n ⊕ OccVirtDoubleIdx n

instance (n : ℕ) : DecidableEq (OccVirtSingleIdx n) := by unfold OccVirtSingleIdx; infer_instance
instance (n : ℕ) : Fintype (OccVirtSingleIdx n) := by unfold OccVirtSingleIdx; infer_instance
instance (n : ℕ) : DecidableEq (OccVirtDoubleIdx n) := by unfold OccVirtDoubleIdx; infer_instance
instance (n : ℕ) : Fintype (OccVirtDoubleIdx n) := by unfold OccVirtDoubleIdx; infer_instance

/-- Canonical embedding of the mode-0-emptying hard doubles `DoubleIdx n` into `OccVirtDoubleIdx n`. -/
def doubleIdxToOccVirt {n : ℕ} (hn0 : 0 < n) : DoubleIdx n ↪ OccVirtDoubleIdx n where
  toFun idx := ⟨doubleIdxToPool hn0 idx, ⟨idx.2.2.1, idx.2.2.2.1⟩⟩
  inj' a b h := by
    have hval := congrArg (fun x : OccVirtDoubleIdx n => x.1.1) h
    dsimp [doubleIdxToPool] at hval
    rcases Prod.mk.inj hval with ⟨h1, h2⟩
    rcases Prod.mk.inj h1 with ⟨_, hi2⟩
    apply Subtype.ext
    exact Prod.ext hi2 h2

/-- Canonical embedding of `OccVirtDoubleIdx n` into `OccVirtPool n`. -/
def occVirtDoubleToPool (n : ℕ) : OccVirtDoubleIdx n ↪ OccVirtPool n where
  toFun := Sum.inr
  inj' _ _ h := Sum.inr.inj h

/-- Canonical embedding of `OccVirtPool n` into `FullExcPool n`. -/
def occVirtPoolToFull (n : ℕ) : OccVirtPool n ↪ FullExcPool n where
  toFun
    | Sum.inl e => Sum.inl e.1
    | Sum.inr e => Sum.inr e.1
  inj' a b h := by
    cases a <;> cases b <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact congrArg Sum.inr (Subtype.ext h)

lemma occVirtPoolToFull_doubleIdx {n : ℕ} (hn0 : 0 < n) (idx : DoubleIdx n) :
    occVirtPoolToFull n (occVirtDoubleToPool n (doubleIdxToOccVirt hn0 idx)) =
      Sum.inr (doubleIdxToPool hn0 idx) := rfl

/-! ### Specialized Hard-Subfamily Adversary Lower Bounds (Never Accessing Excluded Coordinates!) -/

private def swapMatU {w d : Type} [Fintype w] [DecidableEq w] [Fintype d] [DecidableEq d]
    (U : Matrix (w × d) (w × d) ℂ) : Matrix (d × w) (d × w) ℂ :=
  Matrix.of fun p q => U (p.2, p.1) (q.2, q.1)

private lemma swapMatU_mem {w d : Type} [Fintype w] [DecidableEq w] [Fintype d] [DecidableEq d]
    {U : Matrix (w × d) (w × d) ℂ} (hU : U ∈ Matrix.unitaryGroup (w × d) ℂ) :
    swapMatU U ∈ Matrix.unitaryGroup (d × w) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  have hent := congrFun (congrFun hU (y₁, x₁)) (y₂, x₂)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
    Fintype.sum_prod_type] at hent ⊢
  simp only [swapMatU, Matrix.of_apply]
  rw [Finset.sum_comm]
  simpa only [and_comm] using hent

private lemma advCircuitUnitary_mul_last_u {k : ℕ} {d w : Type}
    [Fintype d] [DecidableEq d] [Fintype w] [DecidableEq w]
    (Q : ℕ) (O : Fin Q → Matrix (QubitVec k × (d × w)) (QubitVec k × (d × w)) ℂ)
    (Vloc : Fin (Q + 1) → Matrix (d × w) (d × w) ℂ)
    (U_sw : Matrix (d × w) (d × w) ℂ) :
    advCircuitUnitary Q O (Fin.lastCases (U_sw * Vloc (Fin.last Q)) (fun t => Vloc t.castSucc)) =
      ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ U_sw) * advCircuitUnitary Q O Vloc := by
  cases Q with
  | zero =>
    simp only [advCircuitUnitary]
    have h0 : Fin.lastCases (U_sw * Vloc (Fin.last 0)) (fun t => Vloc t.castSucc) 0 =
        U_sw * Vloc 0 := Fin.lastCases_last
    rw [h0, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  | succ Q' =>
    simp only [advCircuitUnitary]
    have hlast : Fin.lastCases (U_sw * Vloc (Fin.last (Q' + 1))) (fun t => Vloc t.castSucc)
        (Fin.last (Q' + 1)) = U_sw * Vloc (Fin.last (Q' + 1)) := Fin.lastCases_last
    have hcast : (fun t : Fin (Q' + 1) =>
        Fin.lastCases (U_sw * Vloc (Fin.last (Q' + 1))) (fun t => Vloc t.castSucc) t.castSucc) =
        fun t => Vloc t.castSucc := by funext t; exact Fin.lastCases_castSucc t
    rw [hlast, hcast, ← Matrix.mul_assoc ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ U_sw),
      ← Matrix.mul_assoc ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ U_sw),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private lemma steps_compile_to_advCircuit_u {n w k : ℕ}
    (vac : Ket (QubitVec n)) (ψ : QubitVec k → Ket (QubitVec n))
    (steps : List (QueryStep n w)) :
    ∃ (ctrl : Fin ((steps.filter QueryStep.isQuery).length) → QubitVec w → Bool)
      (Vloc : Fin ((steps.filter QueryStep.isQuery).length + 1) →
        Matrix (QubitVec n × QubitVec w) (QubitVec n × QubitVec w) ℂ),
      (∀ t, Vloc t ∈ Matrix.unitaryGroup (QubitVec n × QubitVec w) ℂ) ∧
      ∀ (s s' : QubitVec k) (x x₀ : QubitVec n) (y y₀ : QubitVec w),
        (advCircuitUnitary (steps.filter QueryStep.isQuery).length
            (fun t => advControlledOracle vac ψ (ctrl t)) Vloc)
          (s', (x, y)) (s, (x₀, y₀)) =
        if s' = s then
          (QueryStep.evalUnitary steps (singleStateReflection vac (ψ s))) (y, x) (y₀, x₀)
        else 0 := by
  induction steps using List.reverseRecOn with
  | nil =>
    refine ⟨Fin.elim0, fun _ => 1, fun _ => Submonoid.one_mem _, ?_⟩
    intro s s' x x₀ y y₀
    simp only [List.filter_nil, List.length_nil, advCircuitUnitary, QueryStep.evalUnitary,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hs : s' = s
    · subst hs; by_cases hx : x = x₀ <;> by_cases hy : y = y₀ <;> simp [hx, hy]
    · simp [hs]
  | append_singleton l step ih =>
    rcases ih with ⟨ctrl, Vloc, hVloc, hslice⟩
    have hquery_step : ∀ (st : QueryStep n w) (c_step : QubitVec w → Bool),
        st.isQuery = true →
        (∀ s, st.toUnitary (singleStateReflection vac (ψ s)) =
          ctrlDataUnitary c_step (singleStateReflection vac (ψ s))) →
        ∃ (ctrl' : Fin (((l ++ [st]).filter QueryStep.isQuery).length) → QubitVec w → Bool)
          (Vloc' : Fin (((l ++ [st]).filter QueryStep.isQuery).length + 1) →
            Matrix (QubitVec n × QubitVec w) (QubitVec n × QubitVec w) ℂ),
          (∀ t, Vloc' t ∈ Matrix.unitaryGroup (QubitVec n × QubitVec w) ℂ) ∧
          ∀ (s s' : QubitVec k) (x x₀ : QubitVec n) (y y₀ : QubitVec w),
            (advCircuitUnitary ((l ++ [st]).filter QueryStep.isQuery).length
                (fun t => advControlledOracle vac ψ (ctrl' t)) Vloc')
              (s', (x, y)) (s, (x₀, y₀)) =
            if s' = s then
              (QueryStep.evalUnitary (l ++ [st]) (singleStateReflection vac (ψ s))) (y, x) (y₀, x₀)
            else 0 := by
      intro st c_step hq hmat_step
      have hlen : ((l ++ [st]).filter QueryStep.isQuery).length =
          (l.filter QueryStep.isQuery).length + 1 := by simp [List.filter_append, hq]
      rw [hlen]
      let Q := (l.filter QueryStep.isQuery).length
      let ctrl' : Fin (Q + 1) → QubitVec w → Bool := Fin.snoc ctrl c_step
      let Vloc' : Fin (Q + 2) → Matrix (QubitVec n × QubitVec w) (QubitVec n × QubitVec w) ℂ :=
        Fin.snoc Vloc 1
      have hVloc' : ∀ t, Vloc' t ∈ Matrix.unitaryGroup (QubitVec n × QubitVec w) ℂ := fun t => by
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [Vloc', Fin.snoc_last]; exact Submonoid.one_mem _
        · simp only [Vloc', Fin.snoc_castSucc]; exact hVloc _
      have hVlast : Vloc' (Fin.last (Q + 1)) = 1 := by simp [Vloc']
      have hVcast : (fun t : Fin (Q + 1) => Vloc' t.castSucc) = Vloc := by funext t; simp [Vloc']
      have hclast : ctrl' (Fin.last Q) = c_step := by simp [ctrl']
      have hccast : ∀ t : Fin Q, ctrl' t.castSucc = ctrl t := fun t => by simp [ctrl']
      refine ⟨ctrl', Vloc', hVloc', ?_⟩
      intro s s' x x₀ y y₀
      change (advCircuitUnitary (Q + 1) (fun t => advControlledOracle vac ψ (ctrl' t)) Vloc')
          (s', (x, y)) (s, (x₀, y₀)) = _
      simp only [advCircuitUnitary, hVlast, hVcast, hclast, hccast,
        Matrix.one_kronecker_one, Matrix.one_mul, QueryStep.evalUnitary_append,
        QueryStep.evalUnitary, hmat_step s]
      simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s']
      · by_cases hs : s' = s
        · subst hs
          simp only [↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₁ _ => ?_
          rw [hslice s' s' x₁ x₀ y₁ y₀]
          simp only [↓reduceIte, advControlledOracle, ctrlDataUnitary, Matrix.of_apply,
            advOracleU_apply_eq_singleStateReflection]
          by_cases hy : y = y₁ <;> cases c_step y <;> simp [hy]
        · simp only [hs, ↓reduceIte]
          refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
          rw [hslice s s' x₁ x₀ y₁ y₀]; simp [hs]
      · intro s₁ _ hs₁
        refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
        have hzero : advControlledOracle vac ψ c_step (s', (x, y)) (s₁, (x₁, y₁)) = 0 := by
          simp only [advControlledOracle, Matrix.of_apply, advOracleU_apply_eq_singleStateReflection,
            Ne.symm hs₁, ↓reduceIte, false_and, ite_self]
        rw [hzero, zero_mul]
      · simp
    cases step with
    | localUnitary U hU =>
      have hlen : ((l ++ [QueryStep.localUnitary U hU]).filter QueryStep.isQuery).length =
          (l.filter QueryStep.isQuery).length := by simp [List.filter_append, QueryStep.isQuery]
      rw [hlen]
      let Q := (l.filter QueryStep.isQuery).length
      let U_sw := swapMatU U
      have hU_sw : U_sw ∈ Matrix.unitaryGroup (QubitVec n × QubitVec w) ℂ := swapMatU_mem hU
      let Vloc' : Fin (Q + 1) → Matrix (QubitVec n × QubitVec w) (QubitVec n × QubitVec w) ℂ :=
        Fin.lastCases (U_sw * Vloc (Fin.last Q)) (fun t => Vloc t.castSucc)
      have hVloc' : ∀ t, Vloc' t ∈ Matrix.unitaryGroup (QubitVec n × QubitVec w) ℂ := by
        intro t; refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [Vloc', Fin.lastCases_last]; exact Submonoid.mul_mem _ hU_sw (hVloc _)
        · simp only [Vloc', Fin.lastCases_castSucc]; exact hVloc _
      refine ⟨ctrl, Vloc', hVloc', ?_⟩
      intro s s' x x₀ y y₀
      rw [advCircuitUnitary_mul_last_u, QueryStep.evalUnitary_append]
      simp only [QueryStep.evalUnitary, Matrix.one_mul, QueryStep.toUnitary,
        Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s']
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
        by_cases hs : s' = s
        · subst hs
          simp only [↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₁ _ => ?_
          rw [hslice s' s' x₁ x₀ y₁ y₀]; simp [U_sw, swapMatU]
        · simp only [hs, ↓reduceIte]
          refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
          rw [hslice s s' x₁ x₀ y₁ y₀]; simp [hs]
      · intro s₁ _ hs₁
        refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
        simp [Matrix.kroneckerMap_apply, Ne.symm hs₁]
      · simp
    | callU => exact hquery_step .callU (fun _ => true) rfl (fun _ => (ctrlDataUnitary_true _).symm)
    | callUAdj => exact hquery_step .callUAdj (fun _ => true) rfl (fun _ => by
        simp only [QueryStep.toUnitary, singleStateReflection_hermitian]
        exact (ctrlDataUnitary_true _).symm)
    | callCtrlU c => exact hquery_step (.callCtrlU c) c rfl (fun _ => rfl)
    | callCtrlUAdj c => exact hquery_step (.callCtrlUAdj c) c rfl (fun _ => by
        simp only [QueryStep.toUnitary, singleStateReflection_hermitian])

private lemma pauliZ_entry_u {k : ℕ} (j : Fin k) (s t : QubitVec k) :
    pauliMat (singleQubitPauli j .Z) s t = if s = t then (qSign (s j) : ℂ) else 0 := by
  have h := congrFun (singleQubitPauli_Z_mulVec_basis j t) s
  simp only [Matrix.mulVec, dotProduct, basisVec, Pi.smul_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single t] at h
  · simp only [↓reduceIte, mul_one] at h; rw [h]
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst]
  · intro u _ hu; simp [hu]
  · simp

/-- **Specialized Hard-Subfamily Coherent Query Lower Bound (`Item 21`):**
    On the packaged 1-term one-body objective `H_Z0 = oneBodyZ0Objective n hn0 lamH` (`lambdaH = lamH`),
    exposes the exact finite hard subfamily `hardIdx : Fin k ↪ OccVirtDoubleIdx n` of occupied-to-virtual
    doubles (`k = min (|DoubleIdx n| - 1) ⌊b²⌋`) and proves that ANY `StatePrepQueryProgram n (Fin k → ℝ)`
    — returning **ONLY** those `k` occupied-to-virtual coordinates (never even having output slots for
    any excluded coordinate!) — achieving `≤ ε` error with probability `≥ 2 / 3` on every `U_s` MUST
    make at least `((1 - √(8/9)) / (40 √2)) * L * min (d / ε) (n √n)` queries! -/
theorem prop_gradient_cost_query_lb_hard_subfamily
    (n : ℕ) (hn : 6 ≤ n) {lamH d ε : ℝ} (hlam : 0 < lamH)
    (hd_le : d ≤ lamH) (hε : 0 < ε) (hd_gt : ε / 2 < d) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 6) hn
    let L := lamH / ε
    let H_Z0 : FermionicObjective n := oneBodyZ0Objective n hn0 lamH
    let b : ℝ := max 1 (d / ε)
    let hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let θ : ℝ := Real.arcsin (d / lamH) / 2
    let k : ℕ := min (Fintype.card (DoubleIdx n) - 1) (Nat.floor (b ^ 2))
    H_Z0.lambdaH = lamH ∧
    Fintype.card H_Z0.ι = 1 ∧
    (∀ a, (H_Z0.supp a).card = 2) ∧
    ∃ (hk_b : (k : ℝ) ≤ b ^ 2) (idxOf : Fin (k + 1) ↪ DoubleIdx n)
      (hU_s : ∀ s, varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s ∈
        Matrix.unitaryGroup (QubitVec n) ℂ),
      let hardIdx : Fin k ↪ OccVirtDoubleIdx n :=
        (Fin.castSuccEmb (n := k)).trans (idxOf.trans (doubleIdxToOccVirt hn0))
      let hardPool : Fin k → FullExcPool n := fun j =>
        occVirtPoolToFull n (occVirtDoubleToPool n (hardIdx j))
      let ψ : QubitVec k → Ket (QubitVec n) :=
        fun s => varFamKet n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s
      let U_s : QubitVec k → Matrix (QubitVec n) (QubitVec n) ℂ :=
        varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b
      (∀ s, unitaryMulKet (U_s s) (hU_s s) (stdBasisKet (QubitVec n) 0) = ψ s) ∧
      (∀ s, vecNorm ((H_Z0.mat.mat - ((MState.pure (ψ s)).exp_val H_Z0.mat : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
      ∀ (prog : StatePrepQueryProgram n (Fin k → ℝ)),
        (∀ s : QubitVec k,
          (2 / 3 : ℝ) ≤ probEvent (prog.runLaw (U_s s) (hU_s s)) (fun z =>
            ∀ j : Fin k, |prog.decode z j - (MState.pure (ψ s)).exp_val (poolCommOp H_Z0.mat (hardPool j))| ≤ ε)) →
        ((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
          min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ (prog.queryCount : ℝ) := by
  intro hn0 L H_Z0 b hb θ k
  have hH_mat : H_Z0.mat = lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z) :=
    oneBodyZ0Objective_mat_eq n hn0 lamH
  refine ⟨oneBodyZ0Objective_lambdaH_eq n hn0 hlam.le, oneBodyZ0Objective_card_terms n hn0 lamH,
    oneBodyZ0Objective_supp_card n hn0 lamH, ?_⟩
  have hd_pos : 0 < d := lt_trans (by positivity) hd_gt
  have hcard_cub := card_doubleIdx_ge_cubic n hn
  have hk_r : k + 1 ≤ Fintype.card (DoubleIdx n) := by
    have h1 : k ≤ Fintype.card (DoubleIdx n) - 1 := Nat.min_le_left _ _
    have h2 := hcard_cub.1; omega
  have hk_b : (k : ℝ) ≤ b ^ 2 := by
    have h1 : (k : ℝ) ≤ (Nat.floor (b ^ 2) : ℝ) := by exact_mod_cast Nat.min_le_right _ _
    exact h1.trans (Nat.floor_le (by positivity))
  have hsqrt_k : (1 / 10 : ℝ) * min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ Real.sqrt (k : ℝ) := by
    set m := min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ))
    have hm0 : 0 ≤ m := le_min (div_nonneg hd_pos.le hε.le) (by positivity)
    have hm_sq_le_k : (m / 10) ^ 2 ≤ (k : ℝ) := by
      have hm2_d : m ^ 2 ≤ (d / ε) ^ 2 := pow_le_pow_left₀ hm0 (min_le_left _ _) 2
      have hm2_n : m ^ 2 ≤ (n : ℝ) ^ 3 := by
        have h1 : m ^ 2 ≤ ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ hm0 (min_le_right _ _) 2
        have h2 : ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
        linarith
      rcases le_total (Fintype.card (DoubleIdx n) - 1) (Nat.floor (b ^ 2)) with hle | hle
      · have hk_eq : k = Fintype.card (DoubleIdx n) - 1 := Nat.min_eq_left hle
        have hr_cub : (n : ℝ) ^ 3 ≤ 96 * (k : ℝ) := by rw [hk_eq]; exact_mod_cast hcard_cub.2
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
        have hde_le_b : (d / ε) ^ 2 ≤ b ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hd_pos.le hε.le) (le_max_right _ _) 2
        nlinarith [hm2_d, hde_le_b, hfl_ge]
    have h1 := Real.sqrt_le_sqrt hm_sq_le_k
    rw [Real.sqrt_sq (by positivity)] at h1
    linarith
  have hε_lt : ε < 2 * d := by linarith
  rcases fermionic_variance_family n (by omega) hlam hd_pos hd_le hε hε_lt k hk_r hk_b with
    ⟨_, idxOf, hvac, hvar_lb, ⟨hgap, hderiv⟩, ha_pos, _, ha_le, _, hdiff, _⟩
  let ψ : QubitVec k → Ket (QubitVec n) :=
    fun s => varFamKet n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s
  have hvar : ∀ s, vecNorm ((H_Z0.mat.mat - ((MState.pure (ψ s)).exp_val H_Z0.mat : ℂ) • 1) *ᵥ (ψ s).vec) = d := by
    intro s; rw [hH_mat]; exact hvar_lb s
  have hvac' : ∀ s, vecInner (basisKet (0 : QubitVec n)).vec (ψ s).vec = 0 := hvac
  let U_s : QubitVec k → Matrix (QubitVec n) (QubitVec n) ℂ :=
    varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b
  have hU_s : ∀ s, U_s s ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun s =>
    singleStateReflection_mem_unitary (hvac' s)
  have hprep : ∀ s, unitaryMulKet (U_s s) (hU_s s) (stdBasisKet (QubitVec n) 0) = ψ s := fun s => by
    rw [stdBasisKet_eq_basisKet]
    exact singleStateReflection_apply_vac (hvac' s)
  refine ⟨hk_b, idxOf, hU_s, hprep, hvar, ?_⟩
  let D : Fin k → (QubitVec n → ℂ) := fun j => doubleKetVec n hn0 (idxOf j.castSucc)
  have hact := doubleExcOp_actions n (by omega)
  have hadv := adversary_reflection_commutator_lb (basisKet (0 : QubitVec n)) ψ D ha_pos
    hvac (fun j => hact.1 _)
    (fun i j hij => hact.2.1 _ _ (fun h => hij (Fin.castSucc_injective k (idxOf.injective h))))
    hdiff
  intro prog hsucc
  rcases steps_compile_to_advCircuit_u (basisKet (0 : QubitVec n)) ψ prog.stepOps with
    ⟨ctrl, Vloc, hVloc, hslice⟩
  let Q := prog.queryCount
  let O : Fin Q → Matrix (QubitVec k × (QubitVec n × QubitVec prog.workQubits))
      (QubitVec k × (QubitVec n × QubitVec prog.workQubits)) ℂ :=
    fun t => advControlledOracle (basisKet (0 : QubitVec n)) ψ (ctrl t)
  have hO_u : ∀ t, O t ∈ Matrix.unitaryGroup _ ℂ := fun t => (hadv.2.2.1 (ctrl t)).1
  have hO_c : ∀ t, ‖(advHiddenW k ⊗ₖ (1 : Matrix (QubitVec n × QubitVec prog.workQubits) _ ℂ)) * O t -
      O t * (advHiddenW k ⊗ₖ (1 : Matrix (QubitVec n × QubitVec prog.workQubits) _ ℂ))‖ ≤
      4 * (Real.sin θ / b) * Real.sqrt (2 * (k : ℝ)) :=
    fun t => (hadv.2.2.1 (ctrl t)).2
  let φ₀ : Ket (QubitVec n × QubitVec prog.workQubits) :=
    ketTensor (stdBasisKet (QubitVec n) 0) (stdBasisKet (QubitVec prog.workQubits) 0)
  -- Sign-readout observable `B j` reading ONLY coordinate `j : Fin k` of `prog.decode`!
  let B : Fin k → HermitianMat (QubitVec n × QubitVec prog.workQubits) ℂ := fun j =>
    ⟨Matrix.diagonal (fun p : QubitVec n × QubitVec prog.workQubits =>
        if 0 ≤ prog.decode (p.2, p.1) j then (1 : ℂ) else -1), by
      change (Matrix.diagonal _ : Matrix _ _ ℂ)ᴴ = Matrix.diagonal _
      rw [Matrix.diagonal_conjTranspose]; congr 1; funext p
      by_cases h : 0 ≤ prog.decode (p.2, p.1) j <;> simp [h]⟩
  have hB_norm : ∀ j, ‖(B j).mat‖ ≤ 1 := fun j => by
    have hu : (B j).mat ∈ Matrix.unitaryGroup (QubitVec n × QubitVec prog.workQubits) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      change (Matrix.diagonal _ : Matrix _ _ ℂ)ᴴ * Matrix.diagonal _ = 1
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext p; by_cases h : 0 ≤ prog.decode (p.2, p.1) j <;> simp [h]
    exact unitary_l2_opNorm_le_one hu
  let Ψ_final := unitaryMulKet (advCircuitUnitary Q O Vloc)
    (advCircuitUnitary_mem Q O Vloc hO_u hVloc) (ketTensor (advPlusKet k) φ₀)
  have hΨ_entry : ∀ (s : QubitVec k) (x : QubitVec n) (y : QubitVec prog.workQubits),
      Ψ_final.vec (s, (x, y)) =
        (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (prog.evalKet (U_s s) (hU_s s)).vec (y, x) := by
    intro s x y
    change (advCircuitUnitary Q O Vloc *ᵥ (ketTensor (advPlusKet k) φ₀).vec) (s, (x, y)) = _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single (0 : QubitVec n)]
      · rw [Finset.sum_eq_single (0 : QubitVec prog.workQubits)]
        · have hsl := hslice s s x 0 y 0
          simp only [↓reduceIte] at hsl
          change (advCircuitUnitary Q O Vloc) (s, (x, y)) (s, (0, 0)) * _ = _
          dsimp only [Q, StatePrepQueryProgram.queryCount, O]
          rw [hsl]
          have hinit : (ketTensor (advPlusKet k) φ₀).vec (s, (0, 0)) =
              (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) := by
            simp [ketTensor, advPlusKet, φ₀, stdBasisKet]
          rw [hinit, mul_comm]; congr 1
          change (QueryStep.evalUnitary prog.stepOps (U_s s)) (y, x) (0, 0) =
            (QueryStep.evalUnitary prog.stepOps (U_s s) *ᵥ
              (ketTensor (stdBasisKet (QubitVec prog.workQubits) 0) (stdBasisKet (QubitVec n) 0)).vec) (y, x)
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (0 : QubitVec prog.workQubits)]
          · rw [Finset.sum_eq_single (0 : QubitVec n)]
            · simp [ketTensor, stdBasisKet]
            · intro x₁ _ hx₁; simp [ketTensor, stdBasisKet, hx₁]
            · simp
          · intro y₁ _ hy₁; refine Finset.sum_eq_zero fun x₁ _ => by simp [ketTensor, stdBasisKet, hy₁]
          · simp
        · intro y₁ _ hy₁; simp [ketTensor, φ₀, stdBasisKet, hy₁]
        · simp
      · intro x₁ _ hx₁; refine Finset.sum_eq_zero fun y₁ _ => by simp [ketTensor, φ₀, stdBasisKet, hx₁]
      · simp
    · intro s₁ _ hs₁
      refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
      have hsl := hslice s₁ s x x₁ y y₁
      simp only [Ne.symm hs₁, ↓reduceIte] at hsl
      change (advCircuitUnitary Q O Vloc) (s, (x, y)) (s₁, (x₁, y₁)) * _ = 0
      dsimp only [Q, StatePrepQueryProgram.queryCount, O]
      rw [hsl, zero_mul]
    · simp
  have hcorr : ∀ j : Fin k, (1 / 3 : ℝ) ≤ (MState.pure Ψ_final).exp_val
      ((pauliHerm (singleQubitPauli j .Z)).kronecker (B j)) := by
    intro j
    let hardPool_j : FullExcPool n := Sum.inr (doubleIdxToPool hn0 (idxOf j.castSucc))
    have hderiv_j : ∀ s : QubitVec k,
        (MState.pure (ψ s)).exp_val (poolCommOp H_Z0.mat hardPool_j) = 2 * d * qSign (s j) / b := fun s => by
      have hd := (hderiv s j).1
      let H_lb := lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z)
      have heq_op : poolCommOp H_Z0.mat hardPool_j =
          ⟨H_lb.mat * (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) -
            (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) * H_lb.mat, by
            change (H_lb.mat * (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) -
              (doubleExcOp n hn0 (idxOf j.castSucc) - (doubleExcOp n hn0 (idxOf j.castSucc))ᴴ) * H_lb.mat)ᴴ = _
            simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, H_lb.H.eq,
              Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub]
            abel⟩ := by
        apply HermitianMat.ext_iff.mpr
        change H_Z0.mat.mat * (poolExcOp hardPool_j - (poolExcOp hardPool_j)ᴴ) -
          (poolExcOp hardPool_j - (poolExcOp hardPool_j)ᴴ) * H_Z0.mat.mat = _
        rw [hH_mat, poolExcOp_doubleIdxToPool hn0 (idxOf j.castSucc)]
        rfl
      rw [heq_op]; exact hd
    rw [pure_exp_val_eq_vecInner_re]
    have hZ_B_mul : ∀ (s : QubitVec k) (p : QubitVec n × QubitVec prog.workQubits),
        (((pauliHerm (singleQubitPauli j .Z)).kronecker (B j)).mat *ᵥ Ψ_final.vec) (s, p) =
          ((qSign (s j) : ℂ) * (if 0 ≤ prog.decode (p.2, p.1) j then (1 : ℂ) else -1)) *
            Ψ_final.vec (s, p) := by
      intro s p
      have hB_entry : ∀ q : QubitVec n × QubitVec prog.workQubits,
          (B j).mat p q = if p = q then (if 0 ≤ prog.decode (p.2, p.1) j then (1 : ℂ) else -1) else 0 := fun q => by
        change Matrix.diagonal _ p q = _; rw [Matrix.diagonal_apply]
      change ((pauliMat (singleQubitPauli j .Z) ⊗ₖ (B j).mat) *ᵥ Ψ_final.vec) (s, p) = _
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single p.1]
        · rw [Finset.sum_eq_single p.2]
          · rw [pauliZ_entry_u, hB_entry]; simp
          · intro y₁ _ hy₁; rw [hB_entry]
            have hne : p ≠ (p.1, y₁) := fun h => hy₁ (congrArg Prod.snd h).symm
            simp [hne]
          · simp
        · intro x₁ _ hx₁; refine Finset.sum_eq_zero fun y₁ _ => ?_
          rw [hB_entry]
          have hne : p ≠ (x₁, y₁) := fun h => hx₁ (congrArg Prod.fst h).symm
          simp [hne]
        · simp
      · intro s₁ _ hs₁; refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
        rw [pauliZ_entry_u]; simp [Ne.symm hs₁]
      · simp
    have hexp_eq : (vecInner Ψ_final.vec
          (((pauliHerm (singleQubitPauli j .Z)).kronecker (B j)).mat *ᵥ Ψ_final.vec)).re =
        ((2 : ℝ) ^ k)⁻¹ * ∑ s : QubitVec k, ∑ z : QubitVec prog.workQubits × QubitVec n,
          (qSign (s j) * (if 0 ≤ prog.decode z j then (1 : ℝ) else -1)) *
            (prog.runLaw (U_s s) (hU_s s) z : ℝ) := by
      have hpos2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      simp only [vecInner, Complex.re_sum, Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hZ_B_mul s (x, y), hΨ_entry s x y, prog.runLaw_apply (U_s s) (hU_s s) (y, x)]
      have hsc : star ((((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (prog.evalKet (U_s s) (hU_s s)).vec (y, x)) *
            (((qSign (s j) : ℂ) * (if 0 ≤ prog.decode (y, x) j then (1 : ℂ) else -1)) *
              ((((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (prog.evalKet (U_s s) (hU_s s)).vec (y, x))) =
          ((((2 : ℝ) ^ k)⁻¹ * (qSign (s j) * (if 0 ≤ prog.decode (y, x) j then (1 : ℝ) else -1)) *
              ‖(prog.evalKet (U_s s) (hU_s s)).vec (y, x)‖ ^ 2 : ℝ) : ℂ) := by
        have hsq : (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) =
            ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos2k.le]
        have hnorm : star ((prog.evalKet (U_s s) (hU_s s)).vec (y, x)) *
              (prog.evalKet (U_s s) (hU_s s)).vec (y, x) =
            ((‖(prog.evalKet (U_s s) (hU_s s)).vec (y, x)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hsign : ((qSign (s j) : ℂ) * (if 0 ≤ prog.decode (y, x) j then (1 : ℂ) else -1)) =
            ((qSign (s j) * (if 0 ≤ prog.decode (y, x) j then (1 : ℝ) else -1) : ℝ) : ℂ) := by
          split_ifs <;> simp
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hsign]
        calc star ((prog.evalKet (U_s s) (hU_s s)).vec (y, x)) *
                (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) *
                (((qSign (s j) * (if 0 ≤ prog.decode (y, x) j then (1 : ℝ) else -1) : ℝ) : ℂ) *
                  ((((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (prog.evalKet (U_s s) (hU_s s)).vec (y, x)))
            = ((((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ)) *
                ((qSign (s j) * (if 0 ≤ prog.decode (y, x) j then (1 : ℝ) else -1) : ℝ) : ℂ) *
                (star ((prog.evalKet (U_s s) (hU_s s)).vec (y, x)) *
                  (prog.evalKet (U_s s) (hU_s s)).vec (y, x)) := by ring
          _ = _ := by rw [hsq, hnorm]; push_cast; ring
      rw [hsc, Complex.ofReal_re]; ring
    rw [hexp_eq]
    have hterm : ∀ s : QubitVec k,
        (1 / 3 : ℝ) ≤ ∑ z : QubitVec prog.workQubits × QubitVec n,
          (qSign (s j) * (if 0 ≤ prog.decode z j then (1 : ℝ) else -1)) *
            (prog.runLaw (U_s s) (hU_s s) z : ℝ) := by
      intro s
      let good : QubitVec prog.workQubits × QubitVec n → Prop := fun z =>
        ∀ j' : Fin k, |prog.decode z j' - (MState.pure (ψ s)).exp_val
          (poolCommOp H_Z0.mat (occVirtPoolToFull n (occVirtDoubleToPool n
            (((Fin.castSuccEmb (n := k)).trans (idxOf.trans (doubleIdxToOccVirt hn0))) j'))))| ≤ ε
      have hgood_sign : ∀ z, good z → qSign (s j) * (if 0 ≤ prog.decode z j then (1 : ℝ) else -1) = 1 := by
        intro z hz
        have hzj : |prog.decode z j - (MState.pure (ψ s)).exp_val (poolCommOp H_Z0.mat hardPool_j)| ≤ ε :=
          hz j
        rw [hderiv_j s] at hzj
        rcases Fin.cases (motive := fun q : Qubit => q = 0 ∨ q = 1) (Or.inl rfl)
            (fun i => Or.inr (Fin.eq_zero i ▸ rfl)) (s j) with h0 | h1
        · have hqs : qSign (s j) = 1 := by simp [qSign, h0]
          rw [hqs] at hzj ⊢
          have hdec_pos : 0 ≤ prog.decode z j := by
            have h1 := (abs_le.mp hzj).1
            have h2 : 2 * d * 1 / b = 2 * d / b := by ring
            linarith
          simp [hdec_pos]
        · have hqs : qSign (s j) = -1 := by simp [qSign, h1]
          rw [hqs] at hzj ⊢
          have hdec_neg : ¬ 0 ≤ prog.decode z j := by
            have h1 := (abs_le.mp hzj).2
            have h2 : 2 * d * (-1) / b = -(2 * d / b) := by ring
            linarith
          simp [hdec_neg]
      have hterm_lb : ∀ z, (if good z then (1 : ℝ) else -1) * (prog.runLaw (U_s s) (hU_s s) z : ℝ) ≤
          (qSign (s j) * (if 0 ≤ prog.decode z j then (1 : ℝ) else -1)) *
            (prog.runLaw (U_s s) (hU_s s) z : ℝ) := fun z => by
        refine mul_le_mul_of_nonneg_right ?_ (prob_nonneg _ z)
        by_cases hgz : good z
        · simp [hgz, hgood_sign z hgz]
        · simp only [hgz, ↓reduceIte]
          have hqs : qSign (s j) = 1 ∨ qSign (s j) = -1 := by unfold qSign; split_ifs <;> simp
          rcases hqs with h | h <;> split_ifs <;> linarith
      have hsplit : ∑ z : QubitVec prog.workQubits × QubitVec n,
            (if good z then (1 : ℝ) else -1) * (prog.runLaw (U_s s) (hU_s s) z : ℝ) =
          2 * probEvent (prog.runLaw (U_s s) (hU_s s)) good - 1 := by
        have h1 : ∀ z, (if good z then (1 : ℝ) else -1) * (prog.runLaw (U_s s) (hU_s s) z : ℝ) =
            2 * ((if good z then (1 : ℝ) else 0) * (prog.runLaw (U_s s) (hU_s s) z : ℝ)) -
              (prog.runLaw (U_s s) (hU_s s) z : ℝ) := fun z => by split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, (prog.runLaw (U_s s) (hU_s s)).normalized]
        congr 2; rw [probEvent_eq_expect]; simp only [probExpect]
        refine Finset.sum_congr rfl fun z _ => mul_comm _ _
      calc (1 / 3 : ℝ) ≤ 2 * probEvent (prog.runLaw (U_s s) (hU_s s)) good - 1 := by linarith [hsucc s]
        _ = ∑ z, (if good z then (1 : ℝ) else -1) * (prog.runLaw (U_s s) (hU_s s) z : ℝ) := hsplit.symm
        _ ≤ _ := Finset.sum_le_sum fun z _ => hterm_lb z
    have hsum_lb : (2 : ℝ) ^ k * (1 / 3 : ℝ) ≤
        ∑ s : QubitVec k, ∑ z : QubitVec prog.workQubits × QubitVec n,
          (qSign (s j) * (if 0 ≤ prog.decode z j then (1 : ℝ) else -1)) *
            (prog.runLaw (U_s s) (hU_s s) z : ℝ) := by
      calc (2 : ℝ) ^ k * (1 / 3 : ℝ)
          = ∑ _s : QubitVec k, (1 / 3 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, show Fintype.card (QubitVec k) = 2 ^ k by simp [QubitVec],
              nsmul_eq_mul]; push_cast; rfl
        _ ≤ _ := Finset.sum_le_sum fun s _ => hterm s
    have hpos2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc (1 / 3 : ℝ) = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * (1 / 3 : ℝ)) := by
          rw [inv_mul_cancel_left₀ hpos2k.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_lb (by positivity)
  have hq1 := (hadv.2.2.2 Q φ₀ O hO_u hO_c Vloc hVloc B hB_norm hcorr).2 L (div_pos hlam hε) ha_le
  have hconst_pos : 0 < (1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2) := by
    have hsqrt_lt : Real.sqrt (8 / 9) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
    positivity
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  calc ((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
          min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ))
      = ((1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2)) * L *
          ((1 / 10 : ℝ) * min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ))) := by ring
    _ ≤ ((1 - Real.sqrt (8 / 9)) / (4 * Real.sqrt 2)) * L * Real.sqrt (k : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_k (mul_nonneg hconst_pos.le hL0)
    _ ≤ (prog.queryCount : ℝ) := hq1

/-- **Item 21 Query Lower Bound Directly for Estimators Returning ONLY `OccVirtDoubleIdx n → ℝ`:**
    Applies to BOTH `StatePrepQueryProgram` AND `UncontrolledStatePrepProgram` (via faithful
    embedding `toStatePrepQueryProgram`) — never reads any excluded coordinate! -/
theorem prop_gradient_cost_query_lb_occVirtDoubles
    (n : ℕ) (hn : 6 ≤ n) {lamH d ε : ℝ} (hlam : 0 < lamH)
    (hd_le : d ≤ lamH) (hε : 0 < ε) (hd_gt : ε / 2 < d) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 6) hn
    let L := lamH / ε
    let H_Z0 : FermionicObjective n := oneBodyZ0Objective n hn0 lamH
    let b : ℝ := max 1 (d / ε)
    let hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let θ : ℝ := Real.arcsin (d / lamH) / 2
    let k : ℕ := min (Fintype.card (DoubleIdx n) - 1) (Nat.floor (b ^ 2))
    H_Z0.lambdaH = lamH ∧
    ∃ (hk_b : (k : ℝ) ≤ b ^ 2) (idxOf : Fin (k + 1) ↪ DoubleIdx n)
      (hU_s : ∀ s, varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s ∈
        Matrix.unitaryGroup (QubitVec n) ℂ),
      let ψ : QubitVec k → Ket (QubitVec n) :=
        fun s => varFamKet n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s
      let U_s : QubitVec k → Matrix (QubitVec n) (QubitVec n) ℂ :=
        varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b
      (∀ s, unitaryMulKet (U_s s) (hU_s s) (stdBasisKet (QubitVec n) 0) = ψ s) ∧
      (∀ s, vecNorm ((H_Z0.mat.mat - ((MState.pure (ψ s)).exp_val H_Z0.mat : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
      (∀ (prog : StatePrepQueryProgram n (OccVirtDoubleIdx n → ℝ)),
        (∀ s : QubitVec k,
          (2 / 3 : ℝ) ≤ probEvent (prog.runLaw (U_s s) (hU_s s)) (fun z =>
            ∀ e : OccVirtDoubleIdx n,
              |prog.decode z e - (MState.pure (ψ s)).exp_val
                (poolCommOp H_Z0.mat (occVirtPoolToFull n (occVirtDoubleToPool n e)))| ≤ ε)) →
        ((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
          min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ (prog.queryCount : ℝ)) ∧
      (∀ (prog : UncontrolledStatePrepProgram n (OccVirtDoubleIdx n → ℝ)),
        (∀ s : QubitVec k,
          (2 / 3 : ℝ) ≤ probEvent (prog.runLaw (U_s s) (hU_s s)) (fun z =>
            ∀ e : OccVirtDoubleIdx n,
              |prog.decode z e - (MState.pure (ψ s)).exp_val
                (poolCommOp H_Z0.mat (occVirtPoolToFull n (occVirtDoubleToPool n e)))| ≤ ε)) →
        ((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
          min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ (prog.queryCount : ℝ)) := by
  intro hn0 L H_Z0 b hb θ k
  rcases prop_gradient_cost_query_lb_hard_subfamily n hn hlam hd_le hε hd_gt with
    ⟨hlam_eq, _, _, hk_b, idxOf, hU_s, hprep, hvar, hlb⟩
  refine ⟨hlam_eq, hk_b, idxOf, hU_s, hprep, hvar, ?_, ?_⟩
  · intro prog hsucc
    let hardIdx : Fin k ↪ OccVirtDoubleIdx n :=
      (Fin.castSuccEmb (n := k)).trans (idxOf.trans (doubleIdxToOccVirt hn0))
    let prog_proj : StatePrepQueryProgram n (Fin k → ℝ) :=
      prog.mapDecode (fun f j => f (hardIdx j))
    have hq : prog_proj.queryCount = prog.queryCount := StatePrepQueryProgram.mapDecode_queryCount _ _
    rw [← hq]
    refine hlb prog_proj fun s => ?_
    rw [StatePrepQueryProgram.mapDecode_runLaw]
    exact (hsucc s).trans (probEvent_mono _ fun z hz j => hz (hardIdx j))
  · intro prog hsucc
    let prog_q := prog.toStatePrepQueryProgram
    let hardIdx : Fin k ↪ OccVirtDoubleIdx n :=
      (Fin.castSuccEmb (n := k)).trans (idxOf.trans (doubleIdxToOccVirt hn0))
    let prog_proj : StatePrepQueryProgram n (Fin k → ℝ) :=
      prog_q.mapDecode (fun f j => f (hardIdx j))
    have hq : prog_proj.queryCount = prog.queryCount := by
      rw [StatePrepQueryProgram.mapDecode_queryCount,
        UncontrolledStatePrepProgram.toStatePrepQueryProgram_queryCount]
    rw [← hq]
    refine hlb prog_proj fun s => ?_
    rw [StatePrepQueryProgram.mapDecode_runLaw,
      UncontrolledStatePrepProgram.toStatePrepQueryProgram_runLaw]
    exact (hsucc s).trans (probEvent_mono _ fun z hz j => hz (hardIdx j))

/-- **Item 21 Trial-Copy Lower Bound Specialized to `oneBodyZ0Objective` & Occupied-to-Virtual Doubles:**
    Requires accuracy ONLY on a single exposed occupied-to-virtual double `e₀ : OccVirtDoubleIdx n`
    (never accessing any excluded coordinate), proving `L² / 36 ≤ N` for EVERY unrestricted-batch
    `AdaptiveBatchProtocol`! -/
theorem prop_gradient_cost_copy_lb_occVirtDoubles
    (n : ℕ) (hn : 6 ≤ n) {lamH d ε : ℝ} (hlam : 0 < lamH)
    (hd_le : d ≤ lamH) (hε : 0 < ε) (hd_gt : ε / 2 < d) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 6) hn
    let L := lamH / ε
    let H_Z0 : FermionicObjective n := oneBodyZ0Objective n hn0 lamH
    let b : ℝ := max 1 (d / ε)
    let hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let θ : ℝ := Real.arcsin (d / lamH) / 2
    H_Z0.lambdaH = lamH ∧
    ∃ (hk1_b : ((1 : ℕ) : ℝ) ≤ b ^ 2) (idxOf : Fin 2 ↪ DoubleIdx n),
      let e₀ : OccVirtDoubleIdx n := doubleIdxToOccVirt hn0 (idxOf 0)
      let ψ : QubitVec 1 → Ket (QubitVec n) :=
        fun s => varFamKet n (Nat.le_trans (by decide : 4 ≤ 6) hn) 1 idxOf θ b hb hk1_b s
      (∀ s, vecNorm ((H_Z0.mat.mat - ((MState.pure (ψ s)).exp_val H_Z0.mat : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
      ∀ {Out : Type} [Fintype Out] [DecidableEq Out]
        (est : Out → OccVirtDoubleIdx n → ℝ)
        {B N : ℕ} (P : AdaptiveBatchProtocol (QubitVec n) Out B),
        (∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ N) →
        (∀ s : QubitVec 1,
          (2 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure (ψ s)))
            (fun out => |est out e₀ - (MState.pure (ψ s)).exp_val
              (poolCommOp H_Z0.mat (occVirtPoolToFull n (occVirtDoubleToPool n e₀)))| ≤ ε)) →
        L ^ 2 / 36 ≤ (N : ℝ) := by
  intro hn0 L H_Z0 b hb θ
  have hH_mat : H_Z0.mat = lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z) :=
    oneBodyZ0Objective_mat_eq n hn0 lamH
  have hbase := (prop_gradient_cost_operational operationalCoherentGradInstance n hn hlam
    (lt_trans (by positivity) hd_gt).le hd_le hε).2 hd_gt
  rcases hbase.1 with ⟨hk1_b, idxOf, hvar, hcopy⟩
  refine ⟨oneBodyZ0Objective_lambdaH_eq n hn0 hlam.le, hk1_b, idxOf, ?_, ?_⟩
  · intro s; rw [hH_mat]; exact hvar s
  · intro Out _ _ est B N P hN hsucc
    refine hcopy (fun out _ => est out (doubleIdxToOccVirt hn0 (idxOf 0))) P hN fun s => ?_
    refine (hsucc s).trans (probEvent_mono _ fun out hout j => ?_)
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    simpa only [hH_mat, occVirtPoolToFull_doubleIdx, Fin.castSucc_zero] using hout

/-- **Legitimate Restriction Upper Bound to `OccVirtPool n` & `OccVirtDoubleIdx n` (Item 21):**
    Restricts `prop_gradient_cost_unified_uncontrolled_ub` to `OccVirtPool n` and
    `OccVirtDoubleIdx n` with identical zero-query / `Õ(L min(d/ε, n√n))` uncontrolled query cost! -/
theorem prop_gradient_cost_ub_occVirtPool
    {n : ℕ} (hn : 6 ≤ n) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {d ε : ℝ} (hd0 : 0 ≤ d) (hd_le : d ≤ H.lambdaH) (hε : 0 < ε) :
    let L := H.lambdaH / ε
    ∃ prog : UncontrolledStatePrepProgram n (OccVirtPool n → ℝ),
      (d ≤ ε / 2 → prog.queryCount = 0) ∧
      (ε / 2 < d → (prog.queryCount : ℝ) ≤ unifiedPropL2QueryBound n L d ε) ∧
      ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
        (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
        vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
        (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
          ∀ e : OccVirtPool n,
            |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat (occVirtPoolToFull n e))| ≤ ε) := by
  intro L
  obtain ⟨progFull, h0, hq, hacc⟩ :=
    prop_gradient_cost_unified_uncontrolled_ub hn H hlam hd0 hd_le hε
  refine ⟨progFull.mapDecode (fun f e => f (occVirtPoolToFull n e)), h0, hq, fun U_prep hU hΔ => ?_⟩
  rw [UncontrolledStatePrepProgram.mapDecode_runLaw]
  exact (hacc U_prep hU hΔ).trans (probEvent_mono _ fun z hz e => hz (occVirtPoolToFull n e))

/-- **Unified Master Proposition L.2 (`prop_gradient_cost_unified_complete`, Items 11 + 21):**
    Single zero-premise headline theorem uniting:
    1. **Item 11 (`UncontrolledStatePrepProgram` across ALL variance regimes):** for every
       admissible `H : FermionicObjective n`, ONE `UncontrolledStatePrepProgram` (NO `U_H` arg,
       NO controlled unknown calls!) achieving `0` queries at `d ≤ ε/2`, `Õ(L min(d/ε, n√n))`
       uncontrolled queries otherwise, and `≥ 2/3` simultaneous accuracy on every promised `U`;
    2. **Item 21 (`oneBodyZ0Objective` + occupied-to-virtual hard subfamily LBs):** BOTH the
       trial-copy LB (`L²/36`) AND the operational coherent-query LB (`Ω(L min(d/ε, n√n))`)
       on the explicitly packaged 1-term one-body objective `H_Z0 = oneBodyZ0Objective n hn0 lamH`,
       requiring accuracy ONLY on occupied-to-virtual double coordinates (never reading excluded
       coordinates)! -/
theorem prop_gradient_cost_unified_complete
    (n : ℕ) (hn : 6 ≤ n) {lamH d ε : ℝ} (hlam : 0 < lamH) (hd0 : 0 ≤ d)
    (hd_le : d ≤ lamH) (hε : 0 < ε) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 6) hn
    let L := lamH / ε
    let H_Z0 : FermionicObjective n := oneBodyZ0Objective n hn0 lamH
    -- (1) Packaged one-term one-body `λ Z₀` objective
    (H_Z0.mat = lamH • pauliHerm (singleQubitPauli ⟨0, hn0⟩ .Z) ∧
     H_Z0.lambdaH = lamH ∧ Fintype.card H_Z0.ι = 1 ∧ ∀ a, (H_Z0.supp a).card = 2) ∧
    -- (2) Unified single-model `UncontrolledStatePrepProgram` upper bound across ALL variance regimes
    (∀ (H : FermionicObjective n), H.lambdaH = lamH →
      ∃ prog : UncontrolledStatePrepProgram n (FullExcPool n → ℝ),
        (d ≤ ε / 2 → prog.queryCount = 0) ∧
        (ε / 2 < d → (prog.queryCount : ℝ) ≤ unifiedPropL2QueryBound n L d ε) ∧
        ∀ (U_prep : Matrix (QubitVec n) (QubitVec n) ℂ)
          (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
          let ψ := unitaryMulKet U_prep hU (stdBasisKet (QubitVec n) 0)
          vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec) ≤ d →
          (2 / 3 : ℝ) ≤ probEvent (prog.runLaw U_prep hU) (fun z =>
            ∀ e : FullExcPool n, |prog.decode z e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε)) ∧
    -- (3) When `ε / 2 < d`: tight trial-copy & coherent-query LBs specialized to occupied-to-virtual doubles ONLY!
    (ε / 2 < d →
      let b : ℝ := max 1 (d / ε)
      let hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let θ : ℝ := Real.arcsin (d / lamH) / 2
      let k : ℕ := min (Fintype.card (DoubleIdx n) - 1) (Nat.floor (b ^ 2))
      (∃ (hk1_b : ((1 : ℕ) : ℝ) ≤ b ^ 2) (idxOf : Fin 2 ↪ DoubleIdx n),
        let e₀ : OccVirtDoubleIdx n := doubleIdxToOccVirt hn0 (idxOf 0)
        let ψ : QubitVec 1 → Ket (QubitVec n) :=
          fun s => varFamKet n (Nat.le_trans (by decide : 4 ≤ 6) hn) 1 idxOf θ b hb hk1_b s
        (∀ s, vecNorm ((H_Z0.mat.mat - ((MState.pure (ψ s)).exp_val H_Z0.mat : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
        ∀ {Out : Type} [Fintype Out] [DecidableEq Out] (est : Out → OccVirtDoubleIdx n → ℝ)
          {B N : ℕ} (P : AdaptiveBatchProtocol (QubitVec n) Out B),
          (∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ N) →
          (∀ s : QubitVec 1,
            (2 / 3 : ℝ) ≤ probEvent (AdaptiveBatchProtocol.protocolLaw P (MState.pure (ψ s)))
              (fun out => |est out e₀ - (MState.pure (ψ s)).exp_val
                (poolCommOp H_Z0.mat (occVirtPoolToFull n (occVirtDoubleToPool n e₀)))| ≤ ε)) →
          L ^ 2 / 36 ≤ (N : ℝ)) ∧
      (∃ (hk_b : (k : ℝ) ≤ b ^ 2) (idxOf : Fin (k + 1) ↪ DoubleIdx n)
         (hU_s : ∀ s, varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s ∈
           Matrix.unitaryGroup (QubitVec n) ℂ),
        let ψ : QubitVec k → Ket (QubitVec n) :=
          fun s => varFamKet n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b s
        let U_s : QubitVec k → Matrix (QubitVec n) (QubitVec n) ℂ :=
          varFamPrepUnitary n (Nat.le_trans (by decide : 4 ≤ 6) hn) k idxOf θ b hb hk_b
        (∀ s, unitaryMulKet (U_s s) (hU_s s) (stdBasisKet (QubitVec n) 0) = ψ s) ∧
        (∀ s, vecNorm ((H_Z0.mat.mat - ((MState.pure (ψ s)).exp_val H_Z0.mat : ℂ) • 1) *ᵥ (ψ s).vec) = d) ∧
        ∀ (prog : StatePrepQueryProgram n (OccVirtDoubleIdx n → ℝ)),
          (∀ s : QubitVec k,
            (2 / 3 : ℝ) ≤ probEvent (prog.runLaw (U_s s) (hU_s s)) (fun z =>
              ∀ e : OccVirtDoubleIdx n,
                |prog.decode z e - (MState.pure (ψ s)).exp_val
                  (poolCommOp H_Z0.mat (occVirtPoolToFull n (occVirtDoubleToPool n e)))| ≤ ε)) →
          ((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
            min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ (prog.queryCount : ℝ))) := by
  intro hn0 L H_Z0
  refine ⟨⟨oneBodyZ0Objective_mat_eq n hn0 lamH, oneBodyZ0Objective_lambdaH_eq n hn0 hlam.le,
      oneBodyZ0Objective_card_terms n hn0 lamH, oneBodyZ0Objective_supp_card n hn0 lamH⟩, ?_, ?_⟩
  · intro H hH
    have hlam' : 0 < H.lambdaH := hH.symm ▸ hlam
    have hd_le' : d ≤ H.lambdaH := hH.symm ▸ hd_le
    simpa only [hH] using prop_gradient_cost_unified_uncontrolled_ub hn H hlam' hd0 hd_le' hε
  · intro hd_gt
    exact ⟨(prop_gradient_cost_copy_lb_occVirtDoubles n hn hlam hd_le hε hd_gt).2,
      by rcases (prop_gradient_cost_query_lb_occVirtDoubles n hn hlam hd_le hε hd_gt).2 with
          ⟨hk_b, idxOf, hU_s, hprep, hvar, hlb_q, _⟩
         exact ⟨hk_b, idxOf, hU_s, hprep, hvar, hlb_q⟩⟩

/-- **Explicit Item-21 Acceptance Check (`prop_gradient_cost_item21_acceptance_check`):**
    1. Exhibits an explicit excluded coordinate `e_excl ∈ FullExcPool n` (an occupied-to-occupied
       single excitation `0 < 1 < n/2`) and proves `e_excl ∉ range (occVirtPoolToFull n ∘ occVirtDoubleToPool n)`
       AND `e_excl ∉ range (occVirtPoolToFull n)`;
    2. Instantiates BOTH the query lower bound (on `UncontrolledStatePrepProgram n (OccVirtDoubleIdx n → ℝ)`)
       and copy lower bound (on `est : Out → OccVirtDoubleIdx n → ℝ`) at `n = 6, lamH = 4, d = 1, ε = 1`,
       where the estimator's output type literally contains ONLY `OccVirtDoubleIdx 6` entries! -/
theorem prop_gradient_cost_item21_acceptance_check :
    let hn0 : 0 < 6 := by decide
    let e_excl : FullExcPool 6 := Sum.inl ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩
    let H_Z0 : FermionicObjective 6 := oneBodyZ0Objective 6 hn0 4
    -- (a) `e_excl` is genuinely excluded from BOTH `OccVirtDoubleIdx 6` and `OccVirtPool 6`!
    (∀ e : OccVirtPool 6, occVirtPoolToFull 6 e ≠ e_excl) ∧
    (∀ e : OccVirtDoubleIdx 6, occVirtPoolToFull 6 (occVirtDoubleToPool 6 e) ≠ e_excl) ∧
    -- (b) `H_Z0` is packaged as a 1-term one-body objective of exact norm `4`!
    (H_Z0.lambdaH = 4 ∧ Fintype.card H_Z0.ι = 1 ∧ ∀ a, (H_Z0.supp a).card = 2) ∧
    -- (c) Instantiated query LB for `UncontrolledStatePrepProgram 6 (OccVirtDoubleIdx 6 → ℝ)`
    --     (literally CANNOT even output or be read at `e_excl`!)
    (∃ (hk_b : ((min (Fintype.card (DoubleIdx 6) - 1) (Nat.floor ((max 1 ((1 : ℝ) / 1)) ^ 2)) : ℕ) : ℝ) ≤
          (max 1 ((1 : ℝ) / 1)) ^ 2)
       (idxOf : Fin (min (Fintype.card (DoubleIdx 6) - 1) (Nat.floor ((max 1 ((1 : ℝ) / 1)) ^ 2)) + 1) ↪ DoubleIdx 6)
       (hU_s : ∀ s, varFamPrepUnitary 6 (by decide) _ idxOf (Real.arcsin ((1 : ℝ) / 4) / 2)
          (max 1 ((1 : ℝ) / 1)) (by norm_num) hk_b s ∈ Matrix.unitaryGroup (QubitVec 6) ℂ),
      ∀ (prog : UncontrolledStatePrepProgram 6 (OccVirtDoubleIdx 6 → ℝ)),
        (∀ s, (2 / 3 : ℝ) ≤ probEvent (prog.runLaw _ (hU_s s)) (fun z =>
          ∀ e : OccVirtDoubleIdx 6,
            |prog.decode z e -
              (MState.pure (varFamKet 6 (by decide) _ idxOf (Real.arcsin ((1 : ℝ) / 4) / 2)
                (max 1 ((1 : ℝ) / 1)) (by norm_num) hk_b s)).exp_val
                (poolCommOp H_Z0.mat (occVirtPoolToFull 6 (occVirtDoubleToPool 6 e)))| ≤ 1)) →
        ((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * (4 / 1) *
          min ((1 : ℝ) / 1) ((6 : ℝ) * Real.sqrt (6 : ℝ)) ≤ (prog.queryCount : ℝ)) := by
  intro hn0 e_excl H_Z0
  refine ⟨?_, ?_, ⟨oneBodyZ0Objective_lambdaH_eq 6 hn0 (by norm_num),
      oneBodyZ0Objective_card_terms 6 hn0 4, oneBodyZ0Objective_supp_card 6 hn0 4⟩, ?_⟩
  · intro e heq
    cases e with
    | inl es =>
      have h1 : es.1 = ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩ := Sum.inl.inj heq
      have hge := es.2.2
      rw [h1] at hge
      exact absurd hge (by decide)
    | inr ed => exact Sum.inr_ne_inl heq
  · intro ed heq; exact Sum.inr_ne_inl heq
  · rcases (prop_gradient_cost_query_lb_occVirtDoubles 6 (le_refl 6) (lamH := 4) (d := 1) (ε := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 with
      ⟨hk_b, idxOf, hU_s, _, _, _, hlb_uc⟩
    exact ⟨hk_b, idxOf, hU_s, hlb_uc⟩

end OccupiedVirtualHardSubfamilyLB

end WUP.ADAPTGradients

end
