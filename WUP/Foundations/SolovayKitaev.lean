import WUP.Foundations.SolovayKitaevSU2

/-!
# Multi-Qubit Ancilla-Free Solovay–Kitaev Synthesis (`WUP.Foundations.SolovayKitaev`)

Constructs the complete ancilla-free multi-qubit Clifford+T synthesis reduction from any
single-qubit `U(2)` Solovay–Kitaev theorem (`solovayKitaevOfSU2`) and instantiates
`SolovayKitaevSpec` unconditionally once `WUP.Foundations.SolovayKitaevSU2` is imported:

1. **Section 1 — 2×2 `U(2)` / `SU(2)` Algebra:**
   - Determinant-phase factorization `U(2) = e^{i δ} · SU(2)` (`u2_factor_su2`),
   - Explicit `SU(2)` matrix structure (`su2_entries`),
   - ZYZ Euler factorization (`su2_zyz_decomp`) and Barenco Lemma 4.3 `A B C = I, A X B X C = V₀` (`su2_abc_decomp`),
   - Exact algebraic square roots `W * W = V` in `U(2)` (`u2_exists_sqrt`),
   - Exact Clifford+T identity `H T⁴ H = X` (`hadamard_tPow4_hadamard`).
2. **Section 2 — Elementary Gate Calculus & Ancilla-Free `C^k(V)` (Barenco Lemmas 4.3 & 7.1):**
   - `ElemGate q` (arbitrary single-qubit `U(2)` gates + `CNOT`), `ctrlGateMat`,
   - Exact `ctrl1_elemWord` (`≤ 6` elementary gates for any `V ∈ U(2)`),
   - Exact ancilla-free `ctrlK_elemWord` (`≤ 6 * 3 ^ ctrls.length` elementary gates for any `V ∈ U(2)`).
3. **Section 3 — 2-Level Unitaries & Direct CNOT/X Reduction to `C^{q-1}(V)`:**
   - `twoLevelUnitary` on arbitrary basis pairs `(a, b)` (`a ≠ b`),
   - Direct permutation conjugation by `≤ 2 * q` involutive CNOT / `X` gates reducing any
     2-level unitary to `C^{q-1}(V)` in `≤ 10 * 3 ^ q` elementary gates (`twoLevel_elemWord`).
4. **Section 4 — Exact Givens 2-Level Decomposition of `U(2^q)`:**
   - Column-by-column Givens elimination + diagonal elimination factoring any `U ∈ U(2^q)` (`q ≥ 1`)
     into `≤ 4^q` two-level unitaries (`unitary_twoLevel_decomp`), hence `≤ 10 * 12^q` elementary
     `U(2)` + `CNOT` gates (`unitary_elemWord_decomp`).
5. **Section 5 — Compilation to `List (CliffordTGate q)` & `solovayKitaevOfSU2`:**
   - Operator-norm preservation under `liftSingleQubitGate` and `Matrix.reindex`,
   - Unitary telescoping error bound (`compile_elemWord_cliffordT`),
   - `q = 0` exact phase synthesis + `q ≥ 1` full `SolovayKitaevSpec` constructor
     `solovayKitaevOfSU2` with `gateCount q p ≤ bitOps q p`.
-/

noncomputable section

namespace WUP.Foundations

open BigOperators Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: 2×2 `U(2)` / `SU(2)` Algebra (ZYZ Euler, Barenco 4.3, Square Roots) -/

section SU2Algebra

/-- Single-qubit Z-rotation `R_z(θ) = diag(e^{-i θ/2}, e^{i θ/2}) ∈ SU(2)`. -/
def rzMat (θ : ℝ) : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal ![Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)),
                    Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))]

/-- Single-qubit Y-rotation `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]] ∈ SU(2)`. -/
def ryMat (θ : ℝ) : Matrix Qubit Qubit ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
     (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- Single-qubit phase gate `P(δ) = diag(1, e^{i δ}) ∈ U(2)`. -/
def phase1Mat (δ : ℝ) : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal ![1, Complex.exp (Complex.I * (δ : ℂ))]

/-- Single-qubit Pauli-X gate `[[0, 1], [1, 0]] ∈ U(2)`. -/
def pauliX1Mat : Matrix Qubit Qubit ℂ :=
  !![(0 : ℂ), 1; 1, 0]

private lemma qubit_cases (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma ite_of_pos {p : Prop} [Decidable p] (h : p) (a b : ℂ) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_of_neg {p : Prop} [Decidable p] (h : ¬p) (a b : ℂ) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma mul_star_self_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [mul_comm]; exact star_mul_self_re z

private lemma star_exp_I_mul_ofReal (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

private lemma star_exp_neg_I_mul_ofReal (θ : ℝ) :
    star (Complex.exp (-Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

lemma rzMat_mem_unitary (θ : ℝ) : rzMat θ ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rzMat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add,
      map_ofNat]

lemma ryMat_mem_unitary (θ : ℝ) : ryMat θ ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hcs : ((Real.cos (θ / 2) : ℂ)) ^ 2 + ((Real.sin (θ / 2) : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [ryMat, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

lemma phase1Mat_mem_unitary (δ : ℝ) : phase1Mat δ ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [phase1Mat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add]

lemma pauliX1Mat_mem_unitary : pauliX1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliX1Mat, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX1Mat_mul_self : pauliX1Mat * pauliX1Mat = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliX1Mat, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX1Mat_conjTranspose : pauliX1Matᴴ = pauliX1Mat := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliX1Mat, Matrix.conjTranspose_apply]

lemma rzMat_zero : rzMat 0 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [rzMat]

lemma ryMat_zero : ryMat 0 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [ryMat]

lemma rzMat_mul (α β : ℝ) : rzMat α * rzMat β = rzMat (α + β) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rzMat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;>
    congr 1 <;> ring

lemma ryMat_mul (α β : ℝ) : ryMat α * ryMat β = ryMat (α + β) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [ryMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  · have h : (α + β) / 2 = α / 2 + β / 2 := by ring
    rw [h, Real.cos_add]; push_cast; ring
  · have h : (α + β) / 2 = α / 2 + β / 2 := by ring
    rw [h, Real.sin_add]; push_cast; ring
  · have h : (α + β) / 2 = α / 2 + β / 2 := by ring
    rw [h, Real.sin_add]; push_cast; ring
  · have h : (α + β) / 2 = α / 2 + β / 2 := by ring
    rw [h, Real.cos_add]; push_cast; ring

lemma pauliX1Mat_conj_rzMat (θ : ℝ) :
    pauliX1Mat * rzMat θ * pauliX1Mat = rzMat (-θ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliX1Mat, rzMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
    congr 1 <;> ring

lemma pauliX1Mat_conj_ryMat (θ : ℝ) :
    pauliX1Mat * ryMat θ * pauliX1Mat = ryMat (-θ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliX1Mat, ryMat, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

lemma hadamard_tPow4_hadamard :
    hadamard1Mat * (tGate1Mat * tGate1Mat * tGate1Mat * tGate1Mat) * hadamard1Mat = pauliX1Mat := by
  have ht4 : tGate1Mat * tGate1Mat * tGate1Mat * tGate1Mat = Matrix.diagonal ![(1 : ℂ), -1] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [tGate1Mat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
    have hpi : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
        Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = ↑Real.pi * Complex.I := by ring
    rw [hpi, Complex.exp_pi_mul_I]
  rw [ht4]
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hadamard1Mat, pauliX1Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
    rw [hsq2] <;> norm_num

/-- Factor any `V ∈ U(2)` as `V = e^{i δ} • V₀` with `V₀ ∈ SU(2)` (`det V₀ = 1`). -/
lemma u2_factor_su2 {V : Matrix Qubit Qubit ℂ} (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) :
    ∃ (δ : ℝ) (V₀ : Matrix Qubit Qubit ℂ),
      V₀ ∈ Matrix.unitaryGroup Qubit ℂ ∧ V₀.det = 1 ∧
      V = Complex.exp (Complex.I * (δ : ℂ)) • V₀ := by
  have hU : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hdet_mul : star V.det * V.det = 1 := by
    have h1 := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
    exact h1
  have hdet_norm : ‖V.det‖ = 1 := by
    have hsq : ‖V.det‖ ^ 2 = 1 := by
      have h2 := congrArg Complex.re hdet_mul
      rwa [star_mul_self_re, Complex.one_re] at h2
    have hnn : 0 ≤ ‖V.det‖ := norm_nonneg _
    nlinarith only [hsq, hnn]
  let δ : ℝ := Complex.arg V.det / 2
  let V₀ : Matrix Qubit Qubit ℂ := Complex.exp (-Complex.I * (δ : ℂ)) • V
  have hphase : Complex.exp (Complex.I * ((2 * δ : ℝ) : ℂ)) = V.det := by
    have h2δ : (2 * δ : ℝ) = Complex.arg V.det := by dsimp only [δ]; ring
    rw [h2δ]
    have harg := Complex.norm_mul_exp_arg_mul_I V.det
    rw [hdet_norm, Complex.ofReal_one, one_mul, mul_comm] at harg
    exact harg
  refine ⟨δ, V₀, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    dsimp only [V₀]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_exp_neg_I_mul_ofReal, ← Complex.exp_add]
    have h0 : Complex.I * (δ : ℂ) + -Complex.I * (δ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul, hU]
  · dsimp only [V₀]
    rw [Matrix.det_smul, Fintype.card_fin, ← Complex.exp_nat_mul]
    have h1 : (2 : ℕ) * (-Complex.I * (δ : ℂ)) = -(Complex.I * ((2 * δ : ℝ) : ℂ)) := by push_cast; ring
    rw [h1, Complex.exp_neg, hphase]
    exact inv_mul_cancel₀ (by intro h0; rw [h0, norm_zero] at hdet_norm; norm_num at hdet_norm)
  · dsimp only [V₀]
    rw [smul_smul, ← Complex.exp_add]
    have h0 : Complex.I * (δ : ℂ) + -Complex.I * (δ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]

/-- Explicit matrix entries of any `V₀ ∈ SU(2)`: `V₀ = !![a, -star b; b, star a]` with `‖a‖² + ‖b‖² = 1`. -/
lemma su2_entries {V₀ : Matrix Qubit Qubit ℂ}
    (hU : V₀ ∈ Matrix.unitaryGroup Qubit ℂ) (hdet : V₀.det = 1) :
    V₀ 0 1 = -star (V₀ 1 0) ∧ V₀ 1 1 = star (V₀ 0 0) ∧
    ‖V₀ 0 0‖ ^ 2 + ‖V₀ 1 0‖ ^ 2 = 1 := by
  have h1 : V₀ᴴ * V₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h00 : star (V₀ 0 0) * V₀ 0 0 + star (V₀ 1 0) * V₀ 1 0 = 1 := by
    have := congrFun (congrFun h1 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using this
  have h01 : star (V₀ 0 0) * V₀ 0 1 + star (V₀ 1 0) * V₀ 1 1 = 0 := by
    have := congrFun (congrFun h1 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using this
  have hd : V₀ 0 0 * V₀ 1 1 - V₀ 0 1 * V₀ 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have h11 : V₀ 1 1 = star (V₀ 0 0) := by
    linear_combination star (V₀ 0 0) * hd + V₀ 1 0 * h01 - V₀ 1 1 * h00
  have h01_eq : V₀ 0 1 = -star (V₀ 1 0) := by
    linear_combination -star (V₀ 1 0) * hd + V₀ 0 0 * h01 - V₀ 0 1 * h00
  have hnorm : ‖V₀ 0 0‖ ^ 2 + ‖V₀ 1 0‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h00
    rwa [Complex.add_re, star_mul_self_re, star_mul_self_re, Complex.one_re] at hre
  exact ⟨h01_eq, h11, hnorm⟩

/-- Exact ZYZ Euler-angle factorization of every `V₀ ∈ SU(2)`: `V₀ = R_z(α) R_y(β) R_z(γ)`. -/
lemma su2_zyz_decomp {V₀ : Matrix Qubit Qubit ℂ}
    (hU : V₀ ∈ Matrix.unitaryGroup Qubit ℂ) (hdet : V₀.det = 1) :
    ∃ α β γ : ℝ, V₀ = rzMat α * ryMat β * rzMat γ := by
  obtain ⟨h01, h11, hnorm⟩ := su2_entries hU hdet
  set a : ℂ := V₀ 0 0
  set b : ℂ := V₀ 1 0
  have ha_le1 : ‖a‖ ≤ 1 := by
    have hsq : ‖a‖ ^ 2 ≤ 1 := by nlinarith only [hnorm, sq_nonneg ‖b‖]
    nlinarith only [hsq, norm_nonneg a]
  let β : ℝ := 2 * Real.arccos ‖a‖
  let θ_a : ℝ := Complex.arg a
  let θ_b : ℝ := Complex.arg b
  let α : ℝ := θ_b - θ_a
  let γ : ℝ := -(θ_b + θ_a)
  have hcos : Real.cos (β / 2) = ‖a‖ := by
    have hhalf : β / 2 = Real.arccos ‖a‖ := by dsimp only [β]; ring
    rw [hhalf, Real.cos_arccos (by linarith [norm_nonneg a]) ha_le1]
  have hsin : Real.sin (β / 2) = ‖b‖ := by
    have hhalf : β / 2 = Real.arccos ‖a‖ := by dsimp only [β]; ring
    rw [hhalf, Real.sin_arccos]
    have h1 : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith only [hnorm]
    rw [h1, Real.sqrt_sq (norm_nonneg b)]
  have ha_polar : (‖a‖ : ℂ) * Complex.exp (Complex.I * (θ_a : ℂ)) = a := by
    simpa [θ_a, mul_comm] using Complex.norm_mul_exp_arg_mul_I a
  have hb_polar : (‖b‖ : ℂ) * Complex.exp (Complex.I * (θ_b : ℂ)) = b := by
    simpa [θ_b, mul_comm] using Complex.norm_mul_exp_arg_mul_I b
  have ha_conj : (‖a‖ : ℂ) * Complex.exp (-Complex.I * (θ_a : ℂ)) = star a := by
    have h := congrArg star ha_polar
    simpa [star_exp_I_mul_ofReal] using h
  have hb_conj : (‖b‖ : ℂ) * Complex.exp (-Complex.I * (θ_b : ℂ)) = star b := by
    have h := congrArg star hb_polar
    simpa [star_exp_I_mul_ofReal] using h
  refine ⟨α, β, γ, ?_⟩
  ext r c
  fin_cases r <;> fin_cases c
  · simp only [rzMat, ryMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, ite_true,
      show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_false,
      mul_zero, zero_mul, add_zero]
    rw [hcos, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    have he : -Complex.I * ((α / 2 : ℝ) : ℂ) + -Complex.I * ((γ / 2 : ℝ) : ℂ) =
        Complex.I * (θ_a : ℂ) := by dsimp only [α, γ]; push_cast; ring
    rw [he, ha_polar]
  · simp only [rzMat, ryMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true,
      show (0 : Qubit) ≠ 1 by decide, ite_false,
      mul_zero, zero_mul, add_zero, zero_add]
    rw [hsin, h01]
    have h1 : Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ)) * -(‖b‖ : ℂ) *
        Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ)) =
        -((‖b‖ : ℂ) * (Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ)))) := by ring
    rw [h1, ← Complex.exp_add]
    have he : -Complex.I * ((α / 2 : ℝ) : ℂ) + Complex.I * ((γ / 2 : ℝ) : ℂ) =
        -Complex.I * (θ_b : ℂ) := by dsimp only [α, γ]; push_cast; ring
    rw [he, hb_conj]
  · simp only [rzMat, ryMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true,
      show (1 : Qubit) ≠ 0 by decide, ite_false,
      mul_zero, zero_mul, add_zero, zero_add]
    rw [hsin]
    have h1 : Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) * (‖b‖ : ℂ) *
        Complex.exp (-Complex.I * ((γ / 2 : ℝ) : ℂ)) =
        (‖b‖ : ℂ) * (Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((γ / 2 : ℝ) : ℂ))) := by ring
    rw [h1, ← Complex.exp_add]
    have he : Complex.I * ((α / 2 : ℝ) : ℂ) + -Complex.I * ((γ / 2 : ℝ) : ℂ) =
        Complex.I * (θ_b : ℂ) := by dsimp only [α, γ]; push_cast; ring
    rw [he, hb_polar]
  · simp only [rzMat, ryMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Fin.mk_one, ite_true,
      show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_false,
      mul_zero, zero_mul, zero_add]
    rw [hcos, h11]
    have h1 : Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) * (‖a‖ : ℂ) *
        Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ)) =
        (‖a‖ : ℂ) * (Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ))) := by ring
    rw [h1, ← Complex.exp_add]
    have he : Complex.I * ((α / 2 : ℝ) : ℂ) + Complex.I * ((γ / 2 : ℝ) : ℂ) =
        -Complex.I * (θ_a : ℂ) := by dsimp only [α, γ]; push_cast; ring
    rw [he, ha_conj]

/-- Barenco Lemma 4.3 (`ABC` decomposition of `SU(2)`):
    for any `V₀ ∈ SU(2)`, there exist `A, B, C ∈ U(2)` with `A * B * C = 1` and
    `A * X * B * X * C = V₀`. -/
lemma su2_abc_decomp {V₀ : Matrix Qubit Qubit ℂ}
    (hU : V₀ ∈ Matrix.unitaryGroup Qubit ℂ) (hdet : V₀.det = 1) :
    ∃ A B C : Matrix Qubit Qubit ℂ,
      A ∈ Matrix.unitaryGroup Qubit ℂ ∧
      B ∈ Matrix.unitaryGroup Qubit ℂ ∧
      C ∈ Matrix.unitaryGroup Qubit ℂ ∧
      A * B * C = 1 ∧
      A * pauliX1Mat * B * pauliX1Mat * C = V₀ := by
  obtain ⟨α, β, γ, hV₀⟩ := su2_zyz_decomp hU hdet
  let A : Matrix Qubit Qubit ℂ := rzMat α * ryMat (β / 2)
  let B : Matrix Qubit Qubit ℂ := ryMat (-β / 2) * rzMat (-(α + γ) / 2)
  let C : Matrix Qubit Qubit ℂ := rzMat ((γ - α) / 2)
  refine ⟨A, B, C,
    Submonoid.mul_mem _ (rzMat_mem_unitary _) (ryMat_mem_unitary _),
    Submonoid.mul_mem _ (ryMat_mem_unitary _) (rzMat_mem_unitary _),
    rzMat_mem_unitary _, ?_, ?_⟩
  · dsimp only [A, B, C]
    calc rzMat α * ryMat (β / 2) * (ryMat (-β / 2) * rzMat (-(α + γ) / 2)) * rzMat ((γ - α) / 2)
        = rzMat α * (ryMat (β / 2) * ryMat (-β / 2)) *
          (rzMat (-(α + γ) / 2) * rzMat ((γ - α) / 2)) := by simp only [Matrix.mul_assoc]
      _ = rzMat α * ryMat (β / 2 + -β / 2) * rzMat (-(α + γ) / 2 + (γ - α) / 2) := by
          rw [ryMat_mul, rzMat_mul]
      _ = rzMat α * 1 * rzMat (-α) := by
          rw [show β / 2 + -β / 2 = 0 by ring, ryMat_zero,
              show -(α + γ) / 2 + (γ - α) / 2 = -α by ring]
      _ = rzMat (α + -α) := by rw [Matrix.mul_one, rzMat_mul]
      _ = 1 := by rw [add_neg_cancel, rzMat_zero]
  · dsimp only [A, B, C]
    have hXBX : pauliX1Mat * (ryMat (-β / 2) * rzMat (-(α + γ) / 2)) * pauliX1Mat =
        ryMat (β / 2) * rzMat ((α + γ) / 2) := by
      calc pauliX1Mat * (ryMat (-β / 2) * rzMat (-(α + γ) / 2)) * pauliX1Mat
          = (pauliX1Mat * ryMat (-β / 2) * pauliX1Mat) *
            (pauliX1Mat * rzMat (-(α + γ) / 2) * pauliX1Mat) := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc pauliX1Mat pauliX1Mat,
                pauliX1Mat_mul_self, Matrix.one_mul]
        _ = ryMat (-(-β / 2)) * rzMat (-(-(α + γ) / 2)) := by
              rw [pauliX1Mat_conj_ryMat, pauliX1Mat_conj_rzMat]
        _ = ryMat (β / 2) * rzMat ((α + γ) / 2) := by ring_nf
    calc rzMat α * ryMat (β / 2) * pauliX1Mat * (ryMat (-β / 2) * rzMat (-(α + γ) / 2)) *
          pauliX1Mat * rzMat ((γ - α) / 2)
        = rzMat α * ryMat (β / 2) *
          (pauliX1Mat * (ryMat (-β / 2) * rzMat (-(α + γ) / 2)) * pauliX1Mat) *
          rzMat ((γ - α) / 2) := by simp only [Matrix.mul_assoc]
      _ = rzMat α * (ryMat (β / 2) * ryMat (β / 2)) *
          (rzMat ((α + γ) / 2) * rzMat ((γ - α) / 2)) := by
            rw [hXBX]; simp only [Matrix.mul_assoc]
      _ = rzMat α * ryMat (β / 2 + β / 2) * rzMat ((α + γ) / 2 + (γ - α) / 2) := by
            rw [ryMat_mul, rzMat_mul]
      _ = rzMat α * ryMat β * rzMat γ := by
            rw [show β / 2 + β / 2 = β by ring, show (α + γ) / 2 + (γ - α) / 2 = γ by ring]
      _ = V₀ := hV₀.symm

/-- Every `V ∈ U(2)` admits an exact unitary square root `W ∈ U(2)` satisfying `W * W = V`. -/
lemma u2_exists_sqrt {V : Matrix Qubit Qubit ℂ} (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) :
    ∃ W : Matrix Qubit Qubit ℂ, W ∈ Matrix.unitaryGroup Qubit ℂ ∧ W * W = V := by
  obtain ⟨δ, V₀, hV₀u, hV₀det, hVeq⟩ := u2_factor_su2 hV
  suffices h0 : ∃ W₀ : Matrix Qubit Qubit ℂ, W₀ ∈ Matrix.unitaryGroup Qubit ℂ ∧ W₀ * W₀ = V₀ by
    obtain ⟨W₀, hW₀u, hW₀sq⟩ := h0
    let W : Matrix Qubit Qubit ℂ := Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) • W₀
    refine ⟨W, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      dsimp only [W]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        star_exp_I_mul_ofReal, ← Complex.exp_add]
      have h0' : -Complex.I * ((δ / 2 : ℝ) : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ) = 0 := by ring
      have hW₀u' : W₀ᴴ * W₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hW₀u
      rw [h0', Complex.exp_zero, one_smul, hW₀u']
    · dsimp only [W]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add, hW₀sq, hVeq]
      congr 1; congr 1; push_cast; ring
  -- Construct `W₀ ∈ U(2)` with `W₀ * W₀ = V₀` for `V₀ ∈ SU(2)`.
  obtain ⟨h01, h11, hnorm⟩ := su2_entries hV₀u hV₀det
  set a : ℂ := V₀ 0 0
  set b : ℂ := V₀ 1 0
  have ha_re_sq : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have ha_ge : -1 ≤ a.re := by
    have h1 : a.re ^ 2 ≤ 1 := by nlinarith only [ha_re_sq, hnorm, sq_nonneg a.im, sq_nonneg ‖b‖]
    nlinarith only [h1]
  by_cases hneg : a.re = -1
  · -- `V₀ = -1`; take `W₀ = diag(i, -i)`.
    have haim : a.im = 0 := by
      have : a.im ^ 2 + ‖b‖ ^ 2 = 0 := by nlinarith only [ha_re_sq, hnorm, hneg]
      nlinarith only [this, sq_nonneg a.im, sq_nonneg ‖b‖]
    have hb0 : b = 0 := by
      have : ‖b‖ ^ 2 = 0 := by nlinarith only [ha_re_sq, hnorm, hneg, haim]
      exact norm_eq_zero.mp (by nlinarith only [this, norm_nonneg b])
    have ha_eq : a = -1 := Complex.ext (by simp [hneg]) (by simp [haim])
    let W₀ : Matrix Qubit Qubit ℂ := Matrix.diagonal ![Complex.I, -Complex.I]
    refine ⟨W₀, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [W₀, Matrix.mul_apply, Fin.sum_univ_two]
    · ext r c
      fin_cases r <;> fin_cases c <;>
        simp [W₀, Matrix.mul_apply, Fin.sum_univ_two, h01, h11, show V₀ 0 0 = a from rfl,
          show V₀ 1 0 = b from rfl, ha_eq, hb0]
  · -- `a.re > -1`: `W₀ = (1 / √(2 (1 + a.re))) • (V₀ + 1)`.
    have hpos : 0 < 2 * (1 + a.re) := by
      have hgt : -1 < a.re := lt_of_le_of_ne ha_ge (Ne.symm hneg)
      linarith only [hgt]
    let r : ℝ := Real.sqrt (2 * (1 + a.re))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : (r : ℂ) ^ 2 = (2 * (1 + a.re) : ℂ) := by
      have h1 : r ^ 2 = 2 * (1 + a.re) := Real.sq_sqrt hpos.le
      exact_mod_cast h1
    have hsum_a : a + star a = (2 * a.re : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    have hab_c : a * star a + b * star b = 1 := by
      have h1 : a * star a = (‖a‖ ^ 2 : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
      have h2 : b * star b = (‖b‖ ^ 2 : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
      rw [h1, h2]
      exact_mod_cast hnorm
    have htrace_add : a + star a + 2 = (r : ℂ) ^ 2 := by
      rw [hsum_a, hr_sq]; ring
    let W₀ : Matrix Qubit Qubit ℂ := ((r : ℂ)⁻¹) • (V₀ + 1)
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    refine ⟨W₀, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      dsimp only [W₀]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hstar_r : star ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by simp
      rw [hstar_r, ← sq, inv_pow]
      have hprod : (V₀ + 1)ᴴ * (V₀ + 1) = ((r : ℂ) ^ 2) • (1 : Matrix Qubit Qubit ℂ) := by
        have hV0u' : V₀ᴴ * V₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hV₀u
        have hsum_V : V₀ᴴ + V₀ = ((2 * a.re : ℝ) : ℂ) • (1 : Matrix Qubit Qubit ℂ) := by
          have hsum_a' : a + (starRingEnd ℂ) a = 2 * (a.re : ℂ) := by
            simpa [Complex.star_def] using hsum_a
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [h01, h11, show V₀ 0 0 = a from rfl, show V₀ 1 0 = b from rfl]
          · rw [add_comm, hsum_a']
          · rw [hsum_a']
        calc (V₀ + 1)ᴴ * (V₀ + 1)
            = V₀ᴴ * V₀ + V₀ᴴ + V₀ + 1 := by
                rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul,
                  Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
                abel
          _ = 1 + (V₀ᴴ + V₀) + 1 := by rw [hV0u']; abel
          _ = ((r : ℂ) ^ 2) • (1 : Matrix Qubit Qubit ℂ) := by
                rw [hsum_V, hr_sq]
                ext i j
                fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [hprod, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hr_ne), one_smul]
    · dsimp only [W₀]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, inv_pow]
      have hsq : (V₀ + 1) * (V₀ + 1) = ((r : ℂ) ^ 2) • V₀ := by
        rw [Complex.star_def] at hab_c htrace_add
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h11,
            show V₀ 0 0 = a from rfl, show V₀ 1 0 = b from rfl]
        · linear_combination a * htrace_add - hab_c
        · linear_combination -(starRingEnd ℂ) b * htrace_add
        · linear_combination b * htrace_add
        · linear_combination (starRingEnd ℂ) a * htrace_add - hab_c
      rw [hsq, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hr_ne), one_smul]

end SU2Algebra

/-! ## Section 2: Elementary Gate Calculus & Ancilla-Free `C^k(V)` (Barenco Lemmas 4.3 & 7.1) -/

section BarencoControlled

/-- Elementary ancilla-free gate on `q` qubits: either an arbitrary single-qubit unitary `G ∈ U(2)`
    or a `CNOT` gate between distinct qubits. -/
inductive ElemGate (q : ℕ) : Type
  | single (i : Fin q) (G : Matrix Qubit Qubit ℂ) (hG : G ∈ Matrix.unitaryGroup Qubit ℂ) : ElemGate q
  | cnot (ctrl tgt : Fin q) (hne : ctrl ≠ tgt) : ElemGate q

/-- Matrix semantics of an `ElemGate q`. -/
def evalElemGate {q : ℕ} : ElemGate q → Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ
  | .single i G _ => liftSingleQubitGate i G
  | .cnot c t _ => cnotQubitGate c t

/-- Matrix semantics of a word of `ElemGate q` (right-to-left composition matching `evalCliffordTWord`). -/
def evalElemWord {q : ℕ} : List (ElemGate q) → Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ
  | [] => 1
  | g :: gs => evalElemGate g * evalElemWord gs

lemma evalElemWord_append {q : ℕ} (w₁ w₂ : List (ElemGate q)) :
    evalElemWord (w₁ ++ w₂) = evalElemWord w₁ * evalElemWord w₂ := by
  induction w₁ with
  | nil => simp [evalElemWord]
  | cons g gs ih => simp [evalElemWord, ih, Matrix.mul_assoc]

lemma liftSingleQubitGate_mem_unitary' {q : ℕ} (i : Fin q)
    {G : Matrix Qubit Qubit ℂ} (hG : G ∈ Matrix.unitaryGroup Qubit ℂ) :
    liftSingleQubitGate i G ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hG ⊢
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftSingleQubitGate]
  by_cases hother : ∀ j : Fin q, j ≠ i → x j = y j
  · let f : Qubit → (Fin q → Qubit) := fun a => Function.update x i a
    have hsum : ∑ z : Fin q → Qubit,
        star (if ∀ j, j ≠ i → z j = x j then G (z i) (x i) else 0) *
          (if ∀ j, j ≠ i → z j = y j then G (z i) (y i) else 0) =
        ∑ a : Qubit, star (G a (x i)) * G a (y i) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun a _ => ?_
          have h1 : ∀ j, j ≠ i → f a j = x j := fun j hj => by simp [f, hj]
          have h2 : ∀ j, j ≠ i → f a j = y j := fun j hj => by simp [f, hj, hother j hj]
          have hfi : f a i = a := by simp [f]
          rw [ite_of_pos h1, ite_of_pos h2, hfi]
        · intro a _ b _ hab
          have := congrFun hab i
          simpa [f] using this
      · intro z _ hz
        by_cases hzx : ∀ j, j ≠ i → z j = x j
        · exfalso
          apply hz
          rw [Finset.mem_image]
          refine ⟨z i, Finset.mem_univ _, funext fun j => ?_⟩
          by_cases hji : j = i
          · subst hji; simp [f]
          · simp [f, hji, hzx j hji]
        · simp [hzx]
    rw [hsum]
    have hGxy := congrFun (congrFun hG (x i)) (y i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hGxy
    rw [hGxy, Matrix.one_apply, Matrix.one_apply]
    by_cases hxi : x i = y i
    · have hxy : x = y := funext fun j => if hji : j = i then hji ▸ hxi else hother j hji
      simp [hxy]
    · have hxy : x ≠ y := fun h => hxi (congrFun h i)
      simp [hxi, hxy]
  · have hxy : x ≠ y := fun h => hother (fun j _ => congrFun h j)
    rw [Matrix.one_apply]
    simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzx : ∀ j, j ≠ i → z j = x j
    · have hzy : ¬ ∀ j, j ≠ i → z j = y j := fun h =>
        hother (fun j hj => (hzx j hj).symm.trans (h j hj))
      simp [hzy]
    · simp [hzx]

lemma evalElemGate_mem_unitary {q : ℕ} (g : ElemGate q) :
    evalElemGate g ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
  cases g with
  | single i G hG => exact liftSingleQubitGate_mem_unitary' i hG
  | cnot c t hne => exact evalCliffordTGate_mem_unitary (.CNOT c t hne)

lemma evalElemWord_mem_unitary {q : ℕ} (w : List (ElemGate q)) :
    evalElemWord w ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
  induction w with
  | nil => exact Submonoid.one_mem _
  | cons g gs ih => exact Submonoid.mul_mem _ (evalElemGate_mem_unitary g) ih

lemma liftSingleQubitGate_one {q : ℕ} (i : Fin q) :
    liftSingleQubitGate i (1 : Matrix Qubit Qubit ℂ) = 1 := by
  ext x y
  simp only [liftSingleQubitGate, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnot : ¬ ((∀ j, j ≠ i → x j = y j) ∧ x i = y i) := by
      rintro ⟨ho, hi⟩
      exact hxy (funext fun j => if h : j = i then h ▸ hi else ho j h)
    by_cases ho : ∀ j, j ≠ i → x j = y j
    · have hne : x i ≠ y i := fun hi => hnot ⟨ho, hi⟩
      rw [ite_of_pos ho]; simp [hne, hxy]
    · rw [ite_of_neg ho]; simp [hxy]

lemma liftSingleQubitGate_mul {q : ℕ} (i : Fin q) (A B : Matrix Qubit Qubit ℂ) :
    liftSingleQubitGate i A * liftSingleQubitGate i B = liftSingleQubitGate i (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, liftSingleQubitGate]
  by_cases ho : ∀ j, j ≠ i → x j = y j
  · rw [ite_of_pos ho]
    let f : Qubit → (Fin q → Qubit) := fun a => Function.update x i a
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : ∀ j, j ≠ i → x j = f a j := fun j hj => by simp [f, hj]
        have h2 : ∀ j, j ≠ i → f a j = y j := fun j hj => by simp [f, hj, ho j hj]
        rw [ite_of_pos h1, ite_of_pos h2]
        simp [f]
      · intro a _ b _ hab
        have := congrFun hab i
        simpa [f] using this
    · intro z _ hz
      by_cases hxz : ∀ j, j ≠ i → x j = z j
      · exfalso; apply hz; rw [Finset.mem_image]
        refine ⟨z i, Finset.mem_univ _, funext fun j => ?_⟩
        by_cases hji : j = i
        · subst hji; simp [f]
        · simp [f, hji, (hxz j hji).symm]
      · rw [ite_of_neg hxz, zero_mul]
  · rw [ite_of_neg ho]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ j, j ≠ i → x j = z j
    · have hzy : ¬ ∀ j, j ≠ i → z j = y j := fun h =>
        ho (fun j hj => (hxz j hj).trans (h j hj))
      rw [ite_of_neg hzy, mul_zero]
    · rw [ite_of_neg hxz, zero_mul]

/-- Multi-controlled single-qubit unitary `C^{ctrls}_{tgt}(V)` acting as `V` on qubit `tgt`
    when every control qubit `c ∈ ctrls` is `1`, and as identity otherwise. -/
def ctrlGateMat {q : ℕ} (ctrls : List (Fin q)) (tgt : Fin q) (V : Matrix Qubit Qubit ℂ) :
    Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ :=
  fun x y =>
    if ∀ j : Fin q, j ≠ tgt → x j = y j then
      if ∀ c ∈ ctrls, x c = 1 then V (x tgt) (y tgt)
      else if x tgt = y tgt then 1 else 0
    else 0

lemma ctrlGateMat_nil {q : ℕ} (tgt : Fin q) (V : Matrix Qubit Qubit ℂ) :
    ctrlGateMat [] tgt V = liftSingleQubitGate tgt V := by
  ext x y; simp [ctrlGateMat, liftSingleQubitGate]

lemma ctrlGateMat_single_X {q : ℕ} {c t : Fin q} (hne : c ≠ t) :
    ctrlGateMat [c] t pauliX1Mat = cnotQubitGate c t := by
  ext x y
  simp only [ctrlGateMat, cnotQubitGate, List.mem_singleton, forall_eq]
  by_cases ho : ∀ j, j ≠ t → x j = y j
  · have hxc : x c = y c := ho c hne
    rw [ite_of_pos ho, hxc]
    simp only [and_iff_right ho]
    by_cases hyc : y c = 1
    · simp only [hyc, ↓reduceIte]
      rcases qubit_cases (x t) with hxt | hxt <;> rcases qubit_cases (y t) with hyt | hyt <;>
        simp [hxt, hyt, pauliX1Mat]
    · simp only [hyc, ↓reduceIte]
  · rw [ite_of_neg ho]
    have hnot : ¬ ((∀ j, j ≠ t → x j = y j) ∧ x t = (if y c = 1 then 1 - y t else y t)) :=
      fun h => ho h.1
    rw [ite_of_neg hnot]

/-- Left multiplication formula for `ctrlGateMat` (when `tgt ∉ ctrls`). -/
lemma ctrlGateMat_mul_left {q : ℕ} (ctrls : List (Fin q)) (tgt : Fin q)
    (V : Matrix Qubit Qubit ℂ) (B : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ)
    (x y : Fin q → Qubit) :
    (ctrlGateMat ctrls tgt V * B) x y =
      if ∀ c ∈ ctrls, x c = 1 then
        V (x tgt) 0 * B (Function.update x tgt 0) y +
        V (x tgt) 1 * B (Function.update x tgt 1) y
      else B x y := by
  rw [Matrix.mul_apply]
  let f : Qubit → (Fin q → Qubit) := fun a => Function.update x tgt a
  have hsub : ∑ z : Fin q → Qubit, ctrlGateMat ctrls tgt V x z * B z y =
      ∑ a : Qubit, ctrlGateMat ctrls tgt V x (f a) * B (f a) y := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image]
      intro a _ b _ hab
      have := congrFun hab tgt
      simpa [f] using this
    · intro z _ hz
      by_cases hxz : ∀ j, j ≠ tgt → x j = z j
      · exfalso; apply hz; rw [Finset.mem_image]
        refine ⟨z tgt, Finset.mem_univ _, funext fun j => ?_⟩
        by_cases hjt : j = tgt
        · subst hjt; simp [f]
        · simp [f, hjt, (hxz j hjt).symm]
      · simp only [ctrlGateMat, ite_of_neg hxz, zero_mul]
  rw [hsub, Fin.sum_univ_two]
  have h0 : ∀ j, j ≠ tgt → x j = f 0 j := fun j hj => by simp [f, hj]
  have h1 : ∀ j, j ≠ tgt → x j = f 1 j := fun j hj => by simp [f, hj]
  have hf0 : f 0 tgt = 0 := by simp [f]
  have hf1 : f 1 tgt = 1 := by simp [f]
  by_cases hc : ∀ c ∈ ctrls, x c = 1
  · simp only [ctrlGateMat, ite_of_pos h0, ite_of_pos h1, ite_of_pos hc, hf0, hf1]; rfl
  · simp only [ctrlGateMat, ite_of_pos h0, ite_of_pos h1, ite_of_neg hc, hf0, hf1]
    rcases qubit_cases (x tgt) with hxt | hxt
    · have hfx : f 0 = x := funext fun j => by
        by_cases hj : j = tgt
        · subst hj; simp [f, hxt]
        · simp [f, hj]
      simp [hxt, hfx]
    · have hfx : f 1 = x := funext fun j => by
        by_cases hj : j = tgt
        · subst hj; simp [f, hxt]
        · simp [f, hj]
      simp [hxt, hfx]

lemma liftSingleQubitGate_mul_left {q : ℕ} (i : Fin q) (V : Matrix Qubit Qubit ℂ)
    (B : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ) (x y : Fin q → Qubit) :
    (liftSingleQubitGate i V * B) x y =
      V (x i) 0 * B (Function.update x i 0) y +
      V (x i) 1 * B (Function.update x i 1) y := by
  rw [← ctrlGateMat_nil, ctrlGateMat_mul_left]
  simp

lemma ctrlGateMat_X_mul_left {q : ℕ} (ctrls : List (Fin q)) (tgt : Fin q)
    (B : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ) (x y : Fin q → Qubit) :
    (ctrlGateMat ctrls tgt pauliX1Mat * B) x y =
      if ∀ c ∈ ctrls, x c = 1 then
        B (Function.update x tgt (1 - x tgt)) y
      else B x y := by
  rw [ctrlGateMat_mul_left]
  by_cases hc : ∀ c ∈ ctrls, x c = 1
  · rw [ite_of_pos hc, ite_of_pos hc]
    rcases qubit_cases (x tgt) with hxt | hxt <;> simp [pauliX1Mat, hxt]
  · rw [ite_of_neg hc, ite_of_neg hc]

/-- Exact 1-controlled unitary `C^1_{c → t}(V)` for ANY `V ∈ U(2)` using at most 6 elementary gates
    (Barenco Lemma 4.3 + phase gate on control qubit). -/
lemma ctrl1_elemWord {q : ℕ} {c t : Fin q} (hne : c ≠ t)
    {V : Matrix Qubit Qubit ℂ} (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) :
    ∃ w : List (ElemGate q), w.length ≤ 6 ∧ evalElemWord w = ctrlGateMat [c] t V := by
  obtain ⟨δ, V₀, hV₀u, hV₀det, hVeq⟩ := u2_factor_su2 hV
  obtain ⟨A, B, C, hAu, hBu, hCu, hABC, hAXBXC⟩ := su2_abc_decomp hV₀u hV₀det
  let w : List (ElemGate q) :=
    [.single c (phase1Mat δ) (phase1Mat_mem_unitary δ),
     .single t A hAu,
     .cnot c t hne,
     .single t B hBu,
     .cnot c t hne,
     .single t C hCu]
  refine ⟨w, by simp [w], ?_⟩
  ext x y
  have hinner : ∀ x' : Fin q → Qubit,
      (liftSingleQubitGate t A * (cnotQubitGate c t *
        (liftSingleQubitGate t B * (cnotQubitGate c t * liftSingleQubitGate t C)))) x' y =
      ctrlGateMat [c] t V₀ x' y := fun x' => by
    have hc_eq : cnotQubitGate c t = ctrlGateMat [c] t pauliX1Mat := (ctrlGateMat_single_X hne).symm
    rw [hc_eq]
    rw [liftSingleQubitGate_mul_left, ctrlGateMat_X_mul_left, ctrlGateMat_X_mul_left]
    simp only [List.mem_singleton, forall_eq, Function.update_of_ne hne, Function.update_self,
      Function.update_idem]
    by_cases hxc : x' c = 1
    · simp only [hxc, ↓reduceIte]
      have hupd0 : ∀ (a : Qubit), (liftSingleQubitGate t B *
          (ctrlGateMat [c] t pauliX1Mat * liftSingleQubitGate t C)) (Function.update x' t a) y =
          (B a 0 * (pauliX1Mat * C) 0 (y t) + B a 1 * (pauliX1Mat * C) 1 (y t)) *
            (if ∀ j, j ≠ t → x' j = y j then 1 else 0) := fun a => by
        rw [liftSingleQubitGate_mul_left, ctrlGateMat_X_mul_left, ctrlGateMat_X_mul_left]
        simp only [List.mem_singleton, forall_eq, Function.update_of_ne hne, hxc, ↓reduceIte,
          Function.update_self, Function.update_idem]
        have hupd_eq : ∀ b : Qubit,
            liftSingleQubitGate t C (Function.update x' t (1 - b)) y =
              (if ∀ j, j ≠ t → x' j = y j then (pauliX1Mat * C) b (y t) else 0) := fun b => by
          simp only [liftSingleQubitGate, Function.update_self]
          have hiff : (∀ j, j ≠ t → Function.update x' t (1 - b) j = y j) ↔
              (∀ j, j ≠ t → x' j = y j) :=
            forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
          simp only [hiff]
          by_cases ho : ∀ j, j ≠ t → x' j = y j
          · rw [ite_of_pos ho, ite_of_pos ho]
            fin_cases b <;> simp [pauliX1Mat, Matrix.mul_apply, Fin.sum_univ_two]
          · rw [ite_of_neg ho, ite_of_neg ho]
        rw [hupd_eq 0, hupd_eq 1]
        by_cases ho : ∀ j, j ≠ t → x' j = y j
        · rw [ite_of_pos ho, ite_of_pos ho, ite_of_pos ho, mul_one]
        · rw [ite_of_neg ho, ite_of_neg ho, ite_of_neg ho]; ring
      have h10 : (1 : Qubit) - 0 = 1 := rfl
      have h11 : (1 : Qubit) - 1 = 0 := rfl
      rw [h10, h11, hupd0 1, hupd0 0]
      have hV0xy := congrFun (congrFun hAXBXC (x' t)) (y t)
      have hAX_exp : (A * pauliX1Mat * B * pauliX1Mat * C) (x' t) (y t) =
          A (x' t) 0 * (B 1 0 * (pauliX1Mat * C) 0 (y t) + B 1 1 * (pauliX1Mat * C) 1 (y t)) +
          A (x' t) 1 * (B 0 0 * (pauliX1Mat * C) 0 (y t) + B 0 1 * (pauliX1Mat * C) 1 (y t)) := by
        have hAX0 : (A * pauliX1Mat) (x' t) 0 = A (x' t) 1 := by
          simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX1Mat]
        have hAX1 : (A * pauliX1Mat) (x' t) 1 = A (x' t) 0 := by
          simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX1Mat]
        have hB0 : (B * (pauliX1Mat * C)) 0 (y t) =
            B 0 0 * (pauliX1Mat * C) 0 (y t) + B 0 1 * (pauliX1Mat * C) 1 (y t) := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hB1 : (B * (pauliX1Mat * C)) 1 (y t) =
            B 1 0 * (pauliX1Mat * C) 0 (y t) + B 1 1 * (pauliX1Mat * C) 1 (y t) := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hAssoc : A * pauliX1Mat * B * pauliX1Mat * C =
            (A * pauliX1Mat) * (B * (pauliX1Mat * C)) := by simp only [Matrix.mul_assoc]
        rw [hAssoc, Matrix.mul_apply, Fin.sum_univ_two, hAX0, hAX1, hB0, hB1]
        ring
      simp only [ctrlGateMat, List.mem_singleton, forall_eq, hxc, ↓reduceIte]
      by_cases ho : ∀ j, j ≠ t → x' j = y j
      · rw [ite_of_pos ho, ite_of_pos ho, mul_one, mul_one, ← hAX_exp, hV0xy]
      · rw [ite_of_neg ho, ite_of_neg ho]; ring
    · simp only [hxc, ↓reduceIte]
      have hupd0 : ∀ (a : Qubit), (liftSingleQubitGate t B *
          (ctrlGateMat [c] t pauliX1Mat * liftSingleQubitGate t C)) (Function.update x' t a) y =
          (if ∀ j, j ≠ t → x' j = y j then (B * C) a (y t) else 0) := fun a => by
        rw [liftSingleQubitGate_mul_left, ctrlGateMat_X_mul_left, ctrlGateMat_X_mul_left]
        simp only [List.mem_singleton, forall_eq, Function.update_of_ne hne, hxc, ↓reduceIte,
          Function.update_self, Function.update_idem, liftSingleQubitGate]
        have hiff0 : (∀ j, j ≠ t → Function.update x' t 0 j = y j) ↔ (∀ j, j ≠ t → x' j = y j) :=
          forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
        have hiff1 : (∀ j, j ≠ t → Function.update x' t 1 j = y j) ↔ (∀ j, j ≠ t → x' j = y j) :=
          forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
        simp only [hiff0, hiff1]
        by_cases ho : ∀ j, j ≠ t → x' j = y j
        · rw [ite_of_pos ho, ite_of_pos ho, ite_of_pos ho]
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        · rw [ite_of_neg ho, ite_of_neg ho, ite_of_neg ho]; simp
      rw [hupd0 0, hupd0 1]
      simp only [ctrlGateMat, List.mem_singleton, forall_eq, hxc, ↓reduceIte]
      by_cases ho : ∀ j, j ≠ t → x' j = y j
      · rw [ite_of_pos ho, ite_of_pos ho, ite_of_pos ho]
        have h1 : A (x' t) 0 * (B * C) 0 (y t) + A (x' t) 1 * (B * C) 1 (y t) =
            (A * B * C) (x' t) (y t) := by
          rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [h1, hABC, Matrix.one_apply]
      · rw [ite_of_neg ho, ite_of_neg ho, ite_of_neg ho]; simp
  dsimp only [w]
  simp only [evalElemWord, evalElemGate, Matrix.mul_one]
  rw [liftSingleQubitGate_mul_left, hinner, hinner]
  by_cases hxc : x c = 1
  · simp only [hxc, phase1Mat, Matrix.diagonal_apply, Fin.isValue, show (1 : Qubit) ≠ 0 by decide,
      ite_false, ite_true, zero_mul, zero_add, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hfx : Function.update x c 1 = x := funext fun j => by
      by_cases hj : j = c
      · subst hj; simp [hxc]
      · simp [hj]
    rw [hfx]
    simp only [ctrlGateMat, List.mem_singleton, forall_eq, hxc, ↓reduceIte, hVeq, Matrix.smul_apply,
      smul_eq_mul]
    by_cases ho : ∀ j, j ≠ t → x j = y j
    · rw [ite_of_pos ho, ite_of_pos ho]
    · rw [ite_of_neg ho, ite_of_neg ho, mul_zero]
  · have hxc0 : x c = 0 := by rcases qubit_cases (x c) with h | h <;> simp_all
    simp only [hxc0, phase1Mat, Matrix.diagonal_apply, Fin.isValue, show (0 : Qubit) ≠ 1 by decide,
      ite_true, ite_false, Matrix.cons_val_zero, one_mul, zero_mul, add_zero]
    have hfx : Function.update x c 0 = x := funext fun j => by
      by_cases hj : j = c
      · subst hj; simp [hxc0]
      · simp [hj]
    rw [hfx]
    simp only [ctrlGateMat, List.mem_singleton, forall_eq, hxc, ↓reduceIte]

/-- Core Barenco Lemma 7.1 matrix identity for `C^{c :: rest}_{tgt}(V)` with `W * W = V`. -/
private lemma barenco71_matrix_eq {q : ℕ} (c : Fin q) (rest : List (Fin q)) (tgt : Fin q)
    (hc_rest : c ∉ rest) (ht_c : tgt ≠ c) (ht_rest : tgt ∉ rest)
    {V W : Matrix Qubit Qubit ℂ} (hWu : W ∈ Matrix.unitaryGroup Qubit ℂ) (hWsq : W * W = V) :
    ctrlGateMat [c] tgt W *
      (ctrlGateMat rest c pauliX1Mat *
        (ctrlGateMat [c] tgt Wᴴ *
          (ctrlGateMat rest c pauliX1Mat * ctrlGateMat rest tgt W))) =
    ctrlGateMat (c :: rest) tgt V := by
  have hWWh : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hWu
  have hWhW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hWu
  have hupd_rest_t : ∀ (x : Fin q → Qubit) (a : Qubit),
      (∀ u ∈ rest, Function.update x tgt a u = 1) ↔ (∀ u ∈ rest, x u = 1) := fun x a =>
    forall_congr' fun u => imp_congr_right fun hu => by
      have hut : u ≠ tgt := fun h => ht_rest (h ▸ hu)
      simp [hut]
  have hupd_rest_c : ∀ (x : Fin q → Qubit) (a : Qubit),
      (∀ u ∈ rest, Function.update x c a u = 1) ↔ (∀ u ∈ rest, x u = 1) := fun x a =>
    forall_congr' fun u => imp_congr_right fun hu => by
      have huc : u ≠ c := fun h => hc_rest (h ▸ hu)
      simp [huc]
  have hrest_step : ∀ (x y : Fin q → Qubit),
      (ctrlGateMat rest c pauliX1Mat *
        (ctrlGateMat [c] tgt Wᴴ *
          (ctrlGateMat rest c pauliX1Mat * ctrlGateMat rest tgt W))) x y =
      if ∀ u ∈ rest, x u = 1 then
        if x c = 1 then ctrlGateMat rest tgt W x y
        else ctrlGateMat rest tgt (Wᴴ * W) x y
      else
        if x c = 1 then ctrlGateMat [c] tgt Wᴴ x y
        else if x = y then 1 else 0 := fun x y => by
    rw [ctrlGateMat_X_mul_left]
    by_cases hrest : ∀ u ∈ rest, x u = 1
    · rw [ite_of_pos hrest, ite_of_pos hrest]
      rw [ctrlGateMat_mul_left]
      simp only [List.mem_singleton, forall_eq, Function.update_self]
      by_cases hxc : x c = 1
      · have hxc_flip : (1 : Qubit) - 1 ≠ 1 := by decide
        simp only [hxc, hxc_flip, ↓reduceIte]
        rw [ctrlGateMat_X_mul_left]
        have hrest' : ∀ u ∈ rest, Function.update x c (1 - 1) u = 1 :=
          (hupd_rest_c x (1 - 1)).mpr hrest
        rw [ite_of_pos hrest']
        simp only [Function.update_idem, Function.update_self]
        have hinv : (1 : Qubit) - (1 - 1) = x c := by rw [hxc]; decide
        rw [hinv, Function.update_eq_self]
      · have hxc0 : x c = 0 := by rcases qubit_cases (x c) with h | h <;> simp_all
        have h10 : (1 : Qubit) - 0 = 1 := rfl
        simp only [hxc, ↓reduceIte]
        simp only [hxc0, h10, ↓reduceIte]
        have heval_b : ∀ b : Qubit,
            (ctrlGateMat rest c pauliX1Mat * ctrlGateMat rest tgt W)
              (Function.update (Function.update x c 1) tgt b) y =
            ctrlGateMat rest tgt W (Function.update x tgt b) y := fun b => by
          rw [ctrlGateMat_X_mul_left]
          have hrest1 : ∀ u ∈ rest, Function.update (Function.update x c 1) tgt b u = 1 :=
            (hupd_rest_t _ b).mpr ((hupd_rest_c x 1).mpr hrest)
          rw [ite_of_pos hrest1]
          have hcomm : Function.update (Function.update (Function.update x c 1) tgt b) c
              (1 - Function.update (Function.update x c 1) tgt b c) =
              Function.update x tgt b := by
            funext j
            by_cases hjc : j = c
            · subst hjc
              simp only [Function.update_self, Function.update_of_ne ht_c.symm, hxc0]
              decide
            · by_cases hjt : j = tgt
              · subst hjt; simp [ht_c]
              · simp [hjc, hjt]
          rw [hcomm]
        rw [heval_b 0, heval_b 1]
        have hxt_eq : Function.update x c 1 tgt = x tgt := Function.update_of_ne ht_c _ _
        rw [hxt_eq]
        have hiff0 : (∀ j, j ≠ tgt → Function.update x tgt 0 j = y j) ↔ (∀ j, j ≠ tgt → x j = y j) :=
          forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
        have hiff1 : (∀ j, j ≠ tgt → Function.update x tgt 1 j = y j) ↔ (∀ j, j ≠ tgt → x j = y j) :=
          forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
        have hrest0 : ∀ u ∈ rest, Function.update x tgt 0 u = 1 := (hupd_rest_t x 0).mpr hrest
        have hrest1 : ∀ u ∈ rest, Function.update x tgt 1 u = 1 := (hupd_rest_t x 1).mpr hrest
        simp only [ctrlGateMat, hiff0, hiff1, ite_of_pos hrest, ite_of_pos hrest0,
          ite_of_pos hrest1, Function.update_self]
        by_cases ho : ∀ j, j ≠ tgt → x j = y j
        · rw [ite_of_pos ho, ite_of_pos ho, ite_of_pos ho]
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        · rw [ite_of_neg ho, ite_of_neg ho, ite_of_neg ho]; simp
    · rw [ite_of_neg hrest, ite_of_neg hrest]
      rw [ctrlGateMat_mul_left]
      simp only [List.mem_singleton, forall_eq]
      by_cases hxc : x c = 1
      · simp only [hxc, ↓reduceIte]
        have heval_b : ∀ b : Qubit,
            (ctrlGateMat rest c pauliX1Mat * ctrlGateMat rest tgt W) (Function.update x tgt b) y =
            if Function.update x tgt b = y then 1 else 0 := fun b => by
          rw [ctrlGateMat_X_mul_left]
          have hnr : ¬ ∀ u ∈ rest, Function.update x tgt b u = 1 :=
            fun h => hrest ((hupd_rest_t x b).mp h)
          simp only [ite_of_neg hnr, ctrlGateMat, Function.update_self]
          by_cases ho : ∀ j, j ≠ tgt → Function.update x tgt b j = y j
          · rw [ite_of_pos ho]
            by_cases hby : b = y tgt
            · have heq : Function.update x tgt b = y := funext fun j => by
                by_cases hj : j = tgt
                · subst hj; simp [hby]
                · exact ho j hj
              rw [ite_of_pos hby, ite_of_pos heq]
            · have hne : Function.update x tgt b ≠ y := fun h => hby (by simpa using congrFun h tgt)
              rw [ite_of_neg hby, ite_of_neg hne]
          · have hne : Function.update x tgt b ≠ y := fun h => ho (fun j _ => congrFun h j)
            rw [ite_of_neg ho, ite_of_neg hne]
        rw [heval_b 0, heval_b 1]
        simp only [ctrlGateMat, List.mem_singleton, forall_eq, hxc, ↓reduceIte]
        by_cases ho : ∀ j, j ≠ tgt → x j = y j
        · rw [ite_of_pos ho]
          have h0 : Function.update x tgt 0 = y ↔ y tgt = 0 := by
            constructor
            · intro h; simpa using (congrFun h tgt).symm
            · intro h; funext j; by_cases hj : j = tgt <;> simp [hj, h, ho]
          have h1 : Function.update x tgt 1 = y ↔ y tgt = 1 := by
            constructor
            · intro h; simpa using (congrFun h tgt).symm
            · intro h; funext j; by_cases hj : j = tgt <;> simp [hj, h, ho]
          rcases qubit_cases (y tgt) with hy | hy <;> simp [h0, h1, hy]
        · have h0 : Function.update x tgt 0 ≠ y := fun h =>
            ho (fun j hj => by simpa [hj] using congrFun h j)
          have h1 : Function.update x tgt 1 ≠ y := fun h =>
            ho (fun j hj => by simpa [hj] using congrFun h j)
          rw [ite_of_neg ho, ite_of_neg h0, ite_of_neg h1]; simp
      · simp only [hxc, ↓reduceIte]
        rw [ctrlGateMat_X_mul_left]
        simp only [ite_of_neg hrest, ctrlGateMat]
        by_cases ho : ∀ j, j ≠ tgt → x j = y j
        · rw [ite_of_pos ho]
          by_cases hxt : x tgt = y tgt
          · have heq : x = y := funext fun j => if hj : j = tgt then hj ▸ hxt else ho j hj
            rw [ite_of_pos hxt, ite_of_pos heq]
          · have hne : x ≠ y := fun h => hxt (congrFun h tgt)
            rw [ite_of_neg hxt, ite_of_neg hne]
        · have hne : x ≠ y := fun h => ho (fun j _ => congrFun h j)
          rw [ite_of_neg ho, ite_of_neg hne]
  ext x y
  rw [ctrlGateMat_mul_left, hrest_step, hrest_step, hrest_step]
  simp only [List.mem_singleton, forall_eq, Function.update_of_ne ht_c.symm, hupd_rest_t]
  by_cases hrest : ∀ u ∈ rest, x u = 1
  · by_cases hxc : x c = 1
    · have hiff0 : (∀ j, j ≠ tgt → Function.update x tgt 0 j = y j) ↔ (∀ j, j ≠ tgt → x j = y j) :=
        forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
      have hiff1 : (∀ j, j ≠ tgt → Function.update x tgt 1 j = y j) ↔ (∀ j, j ≠ tgt → x j = y j) :=
        forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
      have hrest0 : ∀ u ∈ rest, Function.update x tgt 0 u = 1 := (hupd_rest_t x 0).mpr hrest
      have hrest1 : ∀ u ∈ rest, Function.update x tgt 1 u = 1 := (hupd_rest_t x 1).mpr hrest
      simp only [ite_of_pos hrest, hxc, ↓reduceIte, ctrlGateMat, List.mem_cons, forall_eq_or_imp,
        true_and, hiff0, hiff1, ite_of_pos hrest0, ite_of_pos hrest1, Function.update_self]
      by_cases ho : ∀ j, j ≠ tgt → x j = y j
      · rw [ite_of_pos ho, ite_of_pos ho, ite_of_pos ho]
        have hWW : W (x tgt) 0 * W 0 (y tgt) + W (x tgt) 1 * W 1 (y tgt) = (W * W) (x tgt) (y tgt) := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hWW, hWsq]
      · rw [ite_of_neg ho, ite_of_neg ho, ite_of_neg ho]; simp
    · simp only [ite_of_pos hrest, hxc, ↓reduceIte, hWhW, ctrlGateMat, List.mem_cons,
        forall_eq_or_imp, false_and, Matrix.one_apply]
  · by_cases hxc : x c = 1
    · have hiff0 : (∀ j, j ≠ tgt → Function.update x tgt 0 j = y j) ↔ (∀ j, j ≠ tgt → x j = y j) :=
        forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
      have hiff1 : (∀ j, j ≠ tgt → Function.update x tgt 1 j = y j) ↔ (∀ j, j ≠ tgt → x j = y j) :=
        forall_congr' fun j => imp_congr_right fun hj => by simp [hj]
      simp only [ite_of_neg hrest, hxc, ↓reduceIte, ctrlGateMat, List.mem_cons, forall_eq_or_imp,
        true_and, Function.update_of_ne ht_c.symm, Function.update_self, hiff0, hiff1]
      have hnil0 : ∀ a ∈ ([] : List (Fin q)), Function.update x tgt 0 a = 1 := fun _ h => by cases h
      have hnil1 : ∀ a ∈ ([] : List (Fin q)), Function.update x tgt 1 a = 1 := fun _ h => by cases h
      by_cases ho : ∀ j, j ≠ tgt → x j = y j
      · rw [ite_of_pos ho, ite_of_pos ho, ite_of_pos ho, ite_of_pos hnil0, ite_of_pos hnil1]
        have hWWh_xy : W (x tgt) 0 * Wᴴ 0 (y tgt) + W (x tgt) 1 * Wᴴ 1 (y tgt) =
            (W * Wᴴ) (x tgt) (y tgt) := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hWWh_xy, hWWh, Matrix.one_apply]
      · rw [ite_of_neg ho, ite_of_neg ho, ite_of_neg ho]; simp
    · simp only [ite_of_neg hrest, hxc, ↓reduceIte, ctrlGateMat, List.mem_cons, forall_eq_or_imp,
        false_and]
      by_cases ho : ∀ j, j ≠ tgt → x j = y j
      · rw [ite_of_pos ho]
        by_cases hxt : x tgt = y tgt
        · have heq : x = y := funext fun j => if hj : j = tgt then hj ▸ hxt else ho j hj
          rw [ite_of_pos hxt, ite_of_pos heq]
        · have hne : x ≠ y := fun h => hxt (congrFun h tgt)
          rw [ite_of_neg hxt, ite_of_neg hne]
      · have hne : x ≠ y := fun h => ho (fun j _ => congrFun h j)
        rw [ite_of_neg ho, ite_of_neg hne]

/-- **Barenco Lemma 7.1 (ancilla-free `C^k(V)` decomposition):**
    For any `Nodup` list of controls `ctrls`, target `tgt ∉ ctrls`, and ANY `V ∈ U(2)`,
    `ctrlGateMat ctrls tgt V` compiles exactly into `≤ 6 * 3 ^ ctrls.length` elementary gates
    with ZERO extra ancilla qubits. -/
lemma ctrlK_elemWord {q : ℕ} (ctrls : List (Fin q)) (hnodup : ctrls.Nodup) :
    ∀ (tgt : Fin q) (_ht : tgt ∉ ctrls) (V : Matrix Qubit Qubit ℂ)
      (_hV : V ∈ Matrix.unitaryGroup Qubit ℂ),
      ∃ w : List (ElemGate q),
        (if ctrls.length = 0 then w.length ≤ 1 else w.length + 6 ≤ 6 * 3 ^ ctrls.length) ∧
        evalElemWord w = ctrlGateMat ctrls tgt V := by
  induction ctrls with
  | nil =>
      intro tgt _ V hV
      exact ⟨[.single tgt V hV], by simp, by simp [evalElemWord, evalElemGate, ctrlGateMat_nil]⟩
  | cons c rest ih =>
      intro tgt ht V hV
      rcases List.nodup_cons.mp hnodup with ⟨hc_rest, hnodup_rest⟩
      have ht_c : tgt ≠ c := fun h => ht (by simp [h])
      have ht_rest : tgt ∉ rest := fun h => ht (List.mem_cons_of_mem c h)
      cases rest with
      | nil =>
          obtain ⟨w, hwlen, hweval⟩ := ctrl1_elemWord ht_c.symm hV
          refine ⟨w, ?_, hweval⟩
          simp only [List.length_singleton, Nat.one_ne_zero, ↓reduceIte, pow_one]
          omega
      | cons c' rest' =>
          obtain ⟨W, hWu, hWsq⟩ := u2_exists_sqrt hV
          have hWhu : Wᴴ ∈ Matrix.unitaryGroup Qubit ℂ := by
            rw [Matrix.mem_unitaryGroup_iff']
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hWu
          obtain ⟨w1, hw1_len, hw1_eq⟩ := ctrl1_elemWord ht_c.symm hWu
          obtain ⟨w2, hw2_len, hw2_eq⟩ := ih hnodup_rest c hc_rest pauliX1Mat pauliX1Mat_mem_unitary
          obtain ⟨w3, hw3_len, hw3_eq⟩ := ctrl1_elemWord ht_c.symm hWhu
          obtain ⟨w5, hw5_len, hw5_eq⟩ := ih hnodup_rest tgt ht_rest W hWu
          let w := w1 ++ w2 ++ w3 ++ w2 ++ w5
          refine ⟨w, ?_, ?_⟩
          · simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte] at hw2_len hw5_len ⊢
            have hlen : w.length = w1.length + w2.length + w3.length + w2.length + w5.length := by
              simp only [w, List.length_append]
            rw [hlen, pow_succ]
            omega
          · dsimp only [w]
            simp only [evalElemWord_append, hw1_eq, hw2_eq, hw3_eq, hw5_eq, Matrix.mul_assoc]
            exact barenco71_matrix_eq c (c' :: rest') tgt hc_rest ht_c ht_rest hWu hWsq

/-- Simplified length bound for `ctrlK_elemWord`: `w.length ≤ 6 * 3 ^ ctrls.length`. -/
lemma ctrlK_elemWord_le {q : ℕ} (ctrls : List (Fin q)) (hnodup : ctrls.Nodup)
    (tgt : Fin q) (ht : tgt ∉ ctrls)
    {V : Matrix Qubit Qubit ℂ} (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) :
    ∃ w : List (ElemGate q), w.length ≤ 6 * 3 ^ ctrls.length ∧ evalElemWord w = ctrlGateMat ctrls tgt V := by
  obtain ⟨w, hlen, heq⟩ := ctrlK_elemWord ctrls hnodup tgt ht V hV
  refine ⟨w, ?_, heq⟩
  split_ifs at hlen with h0
  · rw [h0]; omega
  · omega

end BarencoControlled

/-! ## Section 3: 2-Level Unitaries & Direct CNOT/X Reduction to `C^{q-1}(V)` -/

section TwoLevelReduction

/-- Two-level unitary acting as `V : Matrix Qubit Qubit ℂ` on `span{|a⟩, |b⟩}` (`a ≠ b`)
    and as identity on all other basis vectors. -/
def twoLevelUnitary {d : Type} [DecidableEq d] (a b : d) (_hab : a ≠ b)
    (V : Matrix Qubit Qubit ℂ) : Matrix d d ℂ :=
  fun x y =>
    if x = a ∧ y = a then V 0 0
    else if x = a ∧ y = b then V 0 1
    else if x = b ∧ y = a then V 1 0
    else if x = b ∧ y = b then V 1 1
    else if x = y ∧ x ≠ a ∧ x ≠ b then 1
    else 0

lemma twoLevelUnitary_one {d : Type} [DecidableEq d] (a b : d) (hab : a ≠ b) :
    twoLevelUnitary a b hab (1 : Matrix Qubit Qubit ℂ) = 1 := by
  ext x y
  simp only [twoLevelUnitary, Matrix.one_apply]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;>
    by_cases hyb : y = b <;> by_cases hxy : x = y <;> simp_all

lemma twoLevelUnitary_conjTranspose {d : Type} [DecidableEq d] (a b : d) (hab : a ≠ b)
    (V : Matrix Qubit Qubit ℂ) :
    (twoLevelUnitary a b hab V)ᴴ = twoLevelUnitary a b hab Vᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, twoLevelUnitary]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;> by_cases hyb : y = b
  all_goals simp_all
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, hyx]

lemma twoLevelUnitary_mul_left {d : Type} [Fintype d] [DecidableEq d]
    (a b : d) (hab : a ≠ b) (V : Matrix Qubit Qubit ℂ) (M : Matrix d d ℂ) (r c : d) :
    (twoLevelUnitary a b hab V * M) r c =
      if r = a then V 0 0 * M a c + V 0 1 * M b c
      else if r = b then V 1 0 * M a c + V 1 1 * M b c
      else M r c := by
  rw [Matrix.mul_apply]
  by_cases hra : r = a
  · subst hra
    simp only [↓reduceIte]
    have hsub : ∑ z : d, twoLevelUnitary r b hab V r z * M z c =
        ∑ z ∈ ({r, b} : Finset d), twoLevelUnitary r b hab V r z * M z c := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      have hzr : z ≠ r := fun h => hz (by simp [h])
      have hzb : z ≠ b := fun h => hz (by simp [h])
      simp [twoLevelUnitary, hzr, hzb, hab]
    rw [hsub, Finset.sum_pair hab]
    simp [twoLevelUnitary, hab.symm]
  · by_cases hrb : r = b
    · subst hrb
      simp only [hra, ↓reduceIte]
      have hsub : ∑ z : d, twoLevelUnitary a r hab V r z * M z c =
          ∑ z ∈ ({a, r} : Finset d), twoLevelUnitary a r hab V r z * M z c := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        have hza : z ≠ a := fun h => hz (by simp [h])
        have hzr : z ≠ r := fun h => hz (by simp [h])
        simp [twoLevelUnitary, hza, hzr, hab.symm]
      rw [hsub, Finset.sum_pair hab]
      simp [twoLevelUnitary, hab, hab.symm]
    · simp only [hra, hrb, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [twoLevelUnitary, hra, hrb]
      · intro z _ hzr
        simp [twoLevelUnitary, hra, hrb, hzr.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma twoLevelUnitary_mul {d : Type} [Fintype d] [DecidableEq d]
    (a b : d) (hab : a ≠ b) (V₁ V₂ : Matrix Qubit Qubit ℂ) :
    twoLevelUnitary a b hab V₁ * twoLevelUnitary a b hab V₂ =
      twoLevelUnitary a b hab (V₁ * V₂) := by
  ext r c
  rw [twoLevelUnitary_mul_left]
  by_cases hra : r = a
  · by_cases hca : c = a
    · simp [hra, hca, twoLevelUnitary, hab, hab.symm, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hcb : c = b
      · simp [hra, hcb, twoLevelUnitary, hab.symm, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [hra, twoLevelUnitary, hab, hab.symm, hca, hcb]
  · by_cases hrb : r = b
    · by_cases hca : c = a
      · simp [hrb, hca, twoLevelUnitary, hab, hab.symm, Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hcb : c = b
        · simp [hrb, hcb, twoLevelUnitary, hab.symm, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [hrb, twoLevelUnitary, hab, hab.symm, hca, hcb]
    · simp [twoLevelUnitary, hra, hrb]

lemma twoLevelUnitary_mem_unitary {d : Type} [Fintype d] [DecidableEq d]
    (a b : d) (hab : a ≠ b) {V : Matrix Qubit Qubit ℂ} (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) :
    twoLevelUnitary a b hab V ∈ Matrix.unitaryGroup d ℂ := by
  have hV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, twoLevelUnitary_conjTranspose,
    twoLevelUnitary_mul, hV', twoLevelUnitary_one]

lemma twoLevelUnitary_swap {d : Type} [DecidableEq d] (a b : d) (hab : a ≠ b)
    (V : Matrix Qubit Qubit ℂ) :
    twoLevelUnitary a b hab V = twoLevelUnitary b a hab.symm (pauliX1Mat * V * pauliX1Mat) := by
  ext x y
  unfold twoLevelUnitary
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hya : y = a <;> by_cases hyb : y = b
  all_goals simp_all [pauliX1Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- Permutation matrix `(permMat π) x y = 1` iff `x = π y`. -/
def permMat {d : Type} [DecidableEq d] (π : d ≃ d) : Matrix d d ℂ :=
  fun x y => if x = π y then 1 else 0

lemma permMat_one {d : Type} [DecidableEq d] :
    permMat (Equiv.refl d) = (1 : Matrix d d ℂ) := by
  ext x y
  by_cases h : x = y <;> simp [permMat, Matrix.one_apply, h]

lemma permMat_mul {d : Type} [Fintype d] [DecidableEq d] (π₁ π₂ : d ≃ d) :
    permMat π₁ * permMat π₂ = permMat (π₂.trans π₁) := by
  ext x y
  simp only [Matrix.mul_apply, permMat, Equiv.trans_apply]
  rw [Finset.sum_eq_single (π₂ y)]
  · by_cases h : x = π₁ (π₂ y) <;> simp [h]
  · intro z _ hz; simp [hz]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma permMat_conjTranspose {d : Type} [DecidableEq d] (π : d ≃ d) :
    (permMat π)ᴴ = permMat π.symm := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permMat]
  have hiff : y = π x ↔ x = π.symm y := by
    constructor <;> intro h
    · subst h; simp
    · subst h; simp
  by_cases h : y = π x
  · rw [ite_of_pos h, ite_of_pos (hiff.mp h), star_one]
  · rw [ite_of_neg h, ite_of_neg (mt hiff.mpr h), star_zero]

lemma permMat_conj_twoLevel {d : Type} [Fintype d] [DecidableEq d]
    (π : d ≃ d) (a b : d) (hab : a ≠ b) (V : Matrix Qubit Qubit ℂ) :
    (permMat π)ᴴ * twoLevelUnitary (π a) (π b) (π.injective.ne hab) V * permMat π =
      twoLevelUnitary a b hab V := by
  ext x y
  rw [permMat_conjTranspose, Matrix.mul_apply]
  rw [Finset.sum_eq_single (π y)]
  · simp only [permMat, ↓reduceIte, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single (π x)]
    · simp only [Equiv.symm_apply_apply, ↓reduceIte, one_mul, twoLevelUnitary, ne_eq,
        π.injective.eq_iff]
    · intro z _ hz
      have hne : x ≠ π.symm z := fun h => hz (by rw [h, Equiv.apply_symm_apply])
      simp [hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro z _ hz; simp [permMat, hz]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Involutive CNOT basis permutation on `Fin q → Qubit`. -/
def cnotEquiv {q : ℕ} (c t : Fin q) (hne : c ≠ t) : (Fin q → Qubit) ≃ (Fin q → Qubit) where
  toFun := fun x j => if j = t then (if x c = 1 then 1 - x t else x t) else x j
  invFun := fun x j => if j = t then (if x c = 1 then 1 - x t else x t) else x j
  left_inv := fun x => funext fun j => by
    by_cases hj : j = t
    · subst hj
      simp only [hne, ↓reduceIte]
      by_cases hc : x c = 1
      · simp only [hc, ↓reduceIte]; rcases qubit_cases (x j) with h | h <;> simp [h]
      · simp [hc]
    · simp [hj]
  right_inv := fun x => funext fun j => by
    by_cases hj : j = t
    · subst hj
      simp only [hne, ↓reduceIte]
      by_cases hc : x c = 1
      · simp only [hc, ↓reduceIte]; rcases qubit_cases (x j) with h | h <;> simp [h]
      · simp [hc]
    · simp [hj]

lemma cnotQubitGate_eq_permMat {q : ℕ} (c t : Fin q) (hne : c ≠ t) :
    cnotQubitGate c t = permMat (cnotEquiv c t hne) := by
  ext x y
  simp only [cnotQubitGate, permMat]
  have hiff : ((∀ j, j ≠ t → x j = y j) ∧ x t = (if y c = 1 then 1 - y t else y t)) ↔
      x = cnotEquiv c t hne y := by
    constructor
    · rintro ⟨ho, ht⟩; funext j; by_cases hj : j = t <;> simp [cnotEquiv, hj, ht, ho]
    · rintro rfl; exact ⟨fun j hj => by simp [cnotEquiv, hj], by simp [cnotEquiv]⟩
  by_cases h : x = cnotEquiv c t hne y
  · rw [ite_of_pos (hiff.mpr h), ite_of_pos h]
  · rw [ite_of_neg (mt hiff.mp h), ite_of_neg h]

/-- Involutive single-qubit bit-flip permutation on `Fin q → Qubit`. -/
def flipBitEquiv {q : ℕ} (i : Fin q) : (Fin q → Qubit) ≃ (Fin q → Qubit) where
  toFun := fun x => Function.update x i (1 - x i)
  invFun := fun x => Function.update x i (1 - x i)
  left_inv := fun x => funext fun j => by
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; rcases qubit_cases (x j) with h | h <;> simp [h]
    · simp [hj]
  right_inv := fun x => funext fun j => by
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; rcases qubit_cases (x j) with h | h <;> simp [h]
    · simp [hj]

lemma liftSingleQubitGate_X_eq_permMat {q : ℕ} (i : Fin q) :
    liftSingleQubitGate i pauliX1Mat = permMat (flipBitEquiv i) := by
  ext x y
  simp only [liftSingleQubitGate, permMat]
  by_cases ho : ∀ j, j ≠ i → x j = y j
  · rw [ite_of_pos ho]
    have hiff : x = flipBitEquiv i y ↔ x i = 1 - y i := by
      constructor
      · intro h; simpa [flipBitEquiv] using congrFun h i
      · intro h; funext j; by_cases hj : j = i <;> simp [flipBitEquiv, hj, h, ho]
    simp only [hiff]
    rcases qubit_cases (x i) with hxi | hxi <;> rcases qubit_cases (y i) with hyi | hyi <;>
      simp [pauliX1Mat, hxi, hyi]
  · have hne : x ≠ flipBitEquiv i y := fun h =>
      ho (fun j hj => by simpa [flipBitEquiv, hj] using congrFun h j)
    rw [ite_of_neg ho, ite_of_neg hne]

/-- The basis vector with `1` on every qubit `j ≠ t` and bit `b` on qubit `t`. -/
def allOnesExcept {q : ℕ} (t : Fin q) (b : Qubit) : Fin q → Qubit :=
  fun j => if j = t then b else 1

lemma allOnesExcept_ne {q : ℕ} (t : Fin q) : allOnesExcept t 0 ≠ allOnesExcept t 1 := by
  intro h
  have := congrFun h t
  simp [allOnesExcept] at this

/-- `ctrlGateMat` controlled on ALL qubits except `t` is literally the two-level unitary
    on `(allOnesExcept t 0, allOnesExcept t 1)`. -/
lemma ctrlGateMat_allOthers_eq_twoLevel {q : ℕ} (t : Fin q) (ctrls : List (Fin q))
    (hmem : ∀ j : Fin q, j ∈ ctrls ↔ j ≠ t) (V : Matrix Qubit Qubit ℂ) :
    ctrlGateMat ctrls t V =
      twoLevelUnitary (allOnesExcept t 0) (allOnesExcept t 1) (allOnesExcept_ne t) V := by
  ext x y
  simp only [ctrlGateMat, twoLevelUnitary]
  have hiff_all1 : (∀ c ∈ ctrls, x c = 1) ↔ (∀ j : Fin q, j ≠ t → x j = 1) :=
    ⟨fun h j hj => h j ((hmem j).mpr hj), fun h j hj => h j ((hmem j).mp hj)⟩
  have heq_b : ∀ (z : Fin q → Qubit) (b : Qubit),
      z = allOnesExcept t b ↔ (∀ j, j ≠ t → z j = 1) ∧ z t = b := fun z b => by
    constructor
    · rintro rfl; exact ⟨fun j hj => by simp [allOnesExcept, hj], by simp [allOnesExcept]⟩
    · rintro ⟨ho, ht⟩; funext j; by_cases hj : j = t <;> simp [allOnesExcept, hj, ht, ho]
  simp only [hiff_all1]
  by_cases ho : ∀ j, j ≠ t → x j = y j
  · rw [ite_of_pos ho]
    by_cases hall : ∀ j, j ≠ t → x j = 1
    · have hally : ∀ j, j ≠ t → y j = 1 := fun j hj => (ho j hj).symm.trans (hall j hj)
      rw [ite_of_pos hall]
      simp only [heq_b x 0, heq_b x 1, heq_b y 0, heq_b y 1, and_iff_right hall, and_iff_right hally]
      rcases qubit_cases (x t) with hx | hx <;> rcases qubit_cases (y t) with hy | hy <;>
        simp [hx, hy]
    · have hnx0 : x ≠ allOnesExcept t 0 := fun h => hall ((heq_b x 0).mp h).1
      have hnx1 : x ≠ allOnesExcept t 1 := fun h => hall ((heq_b x 1).mp h).1
      rw [ite_of_neg hall]
      simp only [hnx0, hnx1, false_and, ↓reduceIte]
      by_cases hxt : x t = y t
      · have hxy : x = y := funext fun j => if hj : j = t then hj ▸ hxt else ho j hj
        subst hxy; simp [hnx0, hnx1]
      · have hxy : x ≠ y := fun h => hxt (congrFun h t)
        simp [hxt, hxy]
  · have hxy : x ≠ y := fun h => ho (fun j _ => congrFun h j)
    have hnot : ¬ (x = allOnesExcept t 0 ∧ y = allOnesExcept t 0) ∧
                ¬ (x = allOnesExcept t 0 ∧ y = allOnesExcept t 1) ∧
                ¬ (x = allOnesExcept t 1 ∧ y = allOnesExcept t 0) ∧
                ¬ (x = allOnesExcept t 1 ∧ y = allOnesExcept t 1) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨rfl, rfl⟩ <;>
        exact ho (fun j hj => by simp [allOnesExcept, hj])
    rw [ite_of_neg ho]
    simp [hxy, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]

/-- Build an involutive CNOT/X word `w_perm` of length `≤ 2 * q` whose permutation `π` maps
    `a ↦ allOnesExcept t 0` and `b ↦ allOnesExcept t 1`, given `a t = 0` and `b t = 1`. -/
private lemma twoLevel_perm_word {q : ℕ} (t : Fin q) (a b : Fin q → Qubit)
    (hat : a t = 0) (hbt : b t = 1) :
    ∃ (w : List (ElemGate q)) (π : (Fin q → Qubit) ≃ (Fin q → Qubit)),
      w.length ≤ 2 * q ∧
      evalElemWord w = permMat π ∧
      evalElemWord w.reverse = (permMat π)ᴴ ∧
      π a = allOnesExcept t 0 ∧
      π b = allOnesExcept t 1 := by
  -- Phase 1: for each `j ≠ t` with `a j ≠ b j`, apply `CNOT(t, j)` so `π₁ a = a` and `π₁ b` agrees with `a` off `t`.
  -- Phase 2: for each `j ≠ t` with `a j = 0`, apply `X_j` so both map to `allOnesExcept t 0 / 1`.
  -- Build by folding over a list of indices `L : List (Fin q)` with `L.Nodup` and `t ∉ L`.
  have hfold : ∀ (L : List (Fin q)), L.Nodup → t ∉ L →
      ∃ (w : List (ElemGate q)) (π : (Fin q → Qubit) ≃ (Fin q → Qubit)),
        w.length ≤ 2 * L.length ∧
        evalElemWord w = permMat π ∧
        evalElemWord w.reverse = (permMat π)ᴴ ∧
        (∀ j, j ∉ L → π a j = a j ∧ π b j = b j) ∧
        (∀ j, j ∈ L → π a j = 1 ∧ π b j = 1) := by
    intro L
    induction L with
    | nil =>
        intro _ _
        refine ⟨[], Equiv.refl _, by simp, by simp [evalElemWord, permMat_one],
          by simp [evalElemWord, permMat_one], fun _ _ => ⟨rfl, rfl⟩, fun _ h => by simp at h⟩
    | cons j rest ih =>
        intro hnd htL
        rcases List.nodup_cons.mp hnd with ⟨hj_rest, hnd_rest⟩
        have hjt : j ≠ t := fun h => htL (by simp [h])
        have ht_rest : t ∉ rest := fun h => htL (List.mem_cons_of_mem j h)
        obtain ⟨w_r, π_r, hlen_r, heval_r, hrev_r, hout_r, hin_r⟩ := ih hnd_rest ht_rest
        have hta : π_r a t = 0 := by rw [(hout_r t ht_rest).1, hat]
        have htb : π_r b t = 1 := by rw [(hout_r t ht_rest).2, hbt]
        have hja : π_r a j = a j := (hout_r j hj_rest).1
        have hjb : π_r b j = b j := (hout_r j hj_rest).2
        -- Step 1 on qubit `j`: if `a j ≠ b j`, apply `CNOT t j`; else `[]`.
        let w_c : List (ElemGate q) := if a j = b j then [] else [.cnot t j hjt.symm]
        let π_c : (Fin q → Qubit) ≃ (Fin q → Qubit) :=
          if a j = b j then Equiv.refl _ else cnotEquiv t j hjt.symm
        have hw_c_len : w_c.length ≤ 1 := by dsimp only [w_c]; split_ifs <;> simp
        have hw_c_eval : evalElemWord w_c = permMat π_c := by
          dsimp only [w_c, π_c]; split_ifs
          · simp [evalElemWord, permMat_one]
          · simp only [evalElemWord, evalElemGate, Matrix.mul_one]
            exact cnotQubitGate_eq_permMat t j hjt.symm
        have hw_c_rev : evalElemWord w_c.reverse = (permMat π_c)ᴴ := by
          dsimp only [w_c, π_c]; split_ifs
          · simp [evalElemWord, permMat_one]
          · rw [List.reverse_singleton, permMat_conjTranspose]
            have hsymm : (cnotEquiv t j hjt.symm).symm = cnotEquiv t j hjt.symm := rfl
            rw [hsymm]; simp only [evalElemWord, evalElemGate, Matrix.mul_one]
            exact cnotQubitGate_eq_permMat t j hjt.symm
        -- Step 2 on qubit `j`: if `a j = 0`, apply `X_j`; else `[]`.
        let w_x : List (ElemGate q) := if a j = 0 then [.single j pauliX1Mat pauliX1Mat_mem_unitary] else []
        let π_x : (Fin q → Qubit) ≃ (Fin q → Qubit) :=
          if a j = 0 then flipBitEquiv j else Equiv.refl _
        have hw_x_len : w_x.length ≤ 1 := by dsimp only [w_x]; split_ifs <;> simp
        have hw_x_eval : evalElemWord w_x = permMat π_x := by
          dsimp only [w_x, π_x]; split_ifs
          · simp [evalElemWord, evalElemGate, liftSingleQubitGate_X_eq_permMat]
          · simp [evalElemWord, permMat_one]
        have hw_x_rev : evalElemWord w_x.reverse = (permMat π_x)ᴴ := by
          dsimp only [w_x, π_x]; split_ifs
          · rw [List.reverse_singleton, permMat_conjTranspose]
            have hsymm : (flipBitEquiv j).symm = flipBitEquiv j := rfl
            rw [hsymm]; simp [evalElemWord, evalElemGate, liftSingleQubitGate_X_eq_permMat]
          · simp [evalElemWord, permMat_one]
        -- Combine: `w_new = w_x ++ w_c ++ w_r`, permutation `π_new = π_r.trans (π_c.trans π_x)`.
        let w_new := w_x ++ w_c ++ w_r
        let π_new := (π_r.trans π_c).trans π_x
        have h_other_c : ∀ (z : Fin q → Qubit) (u : Fin q), u ≠ j → π_c z u = z u := fun z u huj => by
          dsimp only [π_c]; split_ifs
          · rfl
          · simp [cnotEquiv, huj]
        have h_other_x : ∀ (z : Fin q → Qubit) (u : Fin q), u ≠ j → π_x z u = z u := fun z u huj => by
          dsimp only [π_x]; split_ifs
          · simp [flipBitEquiv, huj]
          · rfl
        have hj_done : π_new a j = 1 ∧ π_new b j = 1 := by
          have hc_a : π_c (π_r a) j = a j := by
            dsimp only [π_c]; split_ifs
            · exact hja
            · simp [cnotEquiv, hta, hja]
          have hc_b : π_c (π_r b) j = a j := by
            dsimp only [π_c]; split_ifs with hab
            · simp only [Equiv.refl_apply]; rw [hjb, hab]
            · simp only [cnotEquiv, Equiv.coe_fn_mk, ↓reduceIte, htb, hjb]
              rcases qubit_cases (a j) with ha' | ha' <;> rcases qubit_cases (b j) with hb' | hb' <;>
                simp_all
          dsimp only [π_new, Equiv.trans_apply]
          dsimp only [π_x]; split_ifs with ha0
          · simp [flipBitEquiv, hc_a, hc_b, ha0]
          · have ha1 : a j = 1 := by rcases qubit_cases (a j) with h | h <;> simp_all
            simp [hc_a, hc_b, ha1]
        refine ⟨w_new, π_new, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [w_new]; simp only [List.length_append, List.length_cons]; omega
        · dsimp only [w_new, π_new]
          rw [evalElemWord_append, evalElemWord_append, hw_x_eval, hw_c_eval, heval_r,
            Matrix.mul_assoc, permMat_mul, permMat_mul]
        · dsimp only [w_new, π_new]
          rw [List.reverse_append, List.reverse_append, evalElemWord_append, evalElemWord_append,
            hrev_r, hw_c_rev, hw_x_rev]
          rw [show permMat ((π_r.trans π_c).trans π_x) = permMat π_x * (permMat π_c * permMat π_r) by
            rw [permMat_mul, permMat_mul]]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        · intro u hu
          have huj : u ≠ j := fun h => hu (by simp [h])
          have hur : u ∉ rest := fun h => hu (List.mem_cons_of_mem j h)
          dsimp only [π_new, Equiv.trans_apply]
          rw [h_other_x _ u huj, h_other_c _ u huj, h_other_x _ u huj, h_other_c _ u huj]
          exact hout_r u hur
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hur
          · exact hj_done
          · have huj : u ≠ j := fun h => hj_rest (h ▸ hur)
            dsimp only [π_new, Equiv.trans_apply]
            rw [h_other_x _ u huj, h_other_c _ u huj, h_other_x _ u huj, h_other_c _ u huj]
            exact hin_r u hur
  let L : List (Fin q) := (List.finRange q).filter (fun j => decide (j ≠ t))
  have hnd : L.Nodup := (List.nodup_finRange q).filter _
  have htL : t ∉ L := by simp [L]
  have hLlen : L.length ≤ q := by
    calc L.length ≤ (List.finRange q).length := List.length_filter_le _ _
      _ = q := List.length_finRange
  obtain ⟨w, π, hlen, heval, hrev, hout, hin⟩ := hfold L hnd htL
  refine ⟨w, π, by omega, heval, hrev, ?_, ?_⟩
  · funext j
    by_cases hjt : j = t
    · subst hjt; simp [allOnesExcept, (hout j htL).1, hat]
    · have hjL : j ∈ L := by simp [L, hjt]
      simp [allOnesExcept, hjt, (hin j hjL).1]
  · funext j
    by_cases hjt : j = t
    · subst hjt; simp [allOnesExcept, (hout j htL).2, hbt]
    · have hjL : j ∈ L := by simp [L, hjt]
      simp [allOnesExcept, hjt, (hin j hjL).2]

/-- **Direct ancilla-free compilation of ANY 2-level unitary on `q ≥ 1` qubits** into at most
    `10 * 3 ^ q` elementary `U(2)` + `CNOT` gates. -/
lemma twoLevel_elemWord {q : ℕ} (hq : 1 ≤ q) (a b : Fin q → Qubit) (hab : a ≠ b)
    {V : Matrix Qubit Qubit ℂ} (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) :
    ∃ w : List (ElemGate q), w.length ≤ 10 * 3 ^ q ∧ evalElemWord w = twoLevelUnitary a b hab V := by
  have hdiff : ∃ t : Fin q, a t ≠ b t := by
    by_contra hall
    push Not at hall
    exact hab (funext hall)
  obtain ⟨t, htab⟩ := hdiff
  -- Helper assuming `a' t = 0` and `b' t = 1`
  have hcore : ∀ (a' b' : Fin q → Qubit) (hab' : a' ≠ b'), a' t = 0 → b' t = 1 →
      ∀ (V' : Matrix Qubit Qubit ℂ), V' ∈ Matrix.unitaryGroup Qubit ℂ →
        ∃ w : List (ElemGate q), w.length ≤ 10 * 3 ^ q ∧
          evalElemWord w = twoLevelUnitary a' b' hab' V' := fun a' b' hab' ha0 hb1 V' hV' => by
    obtain ⟨w_p, π, hlen_p, heval_p, hrev_p, hπa, hπb⟩ := twoLevel_perm_word t a' b' ha0 hb1
    let ctrls : List (Fin q) := (List.finRange q).filter (fun j => decide (j ≠ t))
    have hnd : ctrls.Nodup := (List.nodup_finRange q).filter _
    have ht_c : t ∉ ctrls := by simp [ctrls]
    have hmem : ∀ j : Fin q, j ∈ ctrls ↔ j ≠ t := fun j => by simp [ctrls]
    have hclen : ctrls.length ≤ q - 1 := by
      have hcard : ctrls.toFinset.card = q - 1 := by
        have hfs : ctrls.toFinset = Finset.univ.erase t := by
          ext j; simp [ctrls]
        rw [hfs, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
      rw [← List.toFinset_card_of_nodup hnd, hcard]
    obtain ⟨w_c, hlen_c, heval_c⟩ := ctrlK_elemWord_le ctrls hnd t ht_c hV'
    refine ⟨w_p.reverse ++ w_c ++ w_p, ?_, ?_⟩
    · simp only [List.length_append, List.length_reverse]
      have h3pow : 3 ^ ctrls.length ≤ 3 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) hclen
      have h3mul : 3 * 3 ^ (q - 1) = 3 ^ q := by
        conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ, mul_comm]
      have h4q : 4 * q ≤ 8 * 3 ^ q := by
        have hq3 : ∀ n : ℕ, n ≤ 3 ^ n := fun n => by
          induction n with
          | zero => simp
          | succ m ihm =>
              have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
              rw [pow_succ]; omega
        have := hq3 q
        omega
      omega
    · rw [evalElemWord_append, evalElemWord_append, hrev_p, heval_c, heval_p,
        ctrlGateMat_allOthers_eq_twoLevel t ctrls hmem V']
      have h_eq : twoLevelUnitary (allOnesExcept t 0) (allOnesExcept t 1) (allOnesExcept_ne t) V' =
          twoLevelUnitary (π a') (π b') (π.injective.ne hab') V' := by
        congr 1
        · exact hπa.symm
        · exact hπb.symm
      rw [h_eq]
      exact permMat_conj_twoLevel π a' b' hab' V'
  by_cases hat0 : a t = 0
  · have hbt1 : b t = 1 := by rcases qubit_cases (b t) with h | h <;> simp_all
    exact hcore a b hab hat0 hbt1 V hV
  · have hat1 : a t = 1 := by rcases qubit_cases (a t) with h | h <;> simp_all
    have hbt0 : b t = 0 := by rcases qubit_cases (b t) with h | h <;> simp_all
    have hXVX : pauliX1Mat * V * pauliX1Mat ∈ Matrix.unitaryGroup Qubit ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ pauliX1Mat_mem_unitary hV) pauliX1Mat_mem_unitary
    obtain ⟨w, hlen, heq⟩ := hcore b a hab.symm hbt0 hat1 (pauliX1Mat * V * pauliX1Mat) hXVX
    exact ⟨w, hlen, heq.trans (twoLevelUnitary_swap a b hab V).symm⟩

end TwoLevelReduction

/-! ## Section 4: Exact Givens 2-Level Decomposition of `U(2^q)` -/

section GivensDecomposition

/-- A single 2-level unitary specification on `d`. -/
structure TwoLevelSpec (d : Type) [DecidableEq d] where
  a : d
  b : d
  hab : a ≠ b
  V : Matrix Qubit Qubit ℂ
  hV : V ∈ Matrix.unitaryGroup Qubit ℂ

/-- Evaluate a list of 2-level unitary specs (right-to-left product). -/
def evalTwoLevelList {d : Type} [Fintype d] [DecidableEq d] :
    List (TwoLevelSpec d) → Matrix d d ℂ
  | [] => 1
  | s :: ss => twoLevelUnitary s.a s.b s.hab s.V * evalTwoLevelList ss

lemma evalTwoLevelList_append {d : Type} [Fintype d] [DecidableEq d]
    (l₁ l₂ : List (TwoLevelSpec d)) :
    evalTwoLevelList (l₁ ++ l₂) = evalTwoLevelList l₁ * evalTwoLevelList l₂ := by
  induction l₁ with
  | nil => simp [evalTwoLevelList]
  | cons s ss ih => simp [evalTwoLevelList, ih, Matrix.mul_assoc]

lemma evalTwoLevelList_mem_unitary {d : Type} [Fintype d] [DecidableEq d]
    (l : List (TwoLevelSpec d)) :
    evalTwoLevelList l ∈ Matrix.unitaryGroup d ℂ := by
  induction l with
  | nil => exact Submonoid.one_mem _
  | cons s ss ih =>
      exact Submonoid.mul_mem _ (twoLevelUnitary_mem_unitary s.a s.b s.hab s.hV) ih

/-- Adjoint of a list of 2-level specs (reverses order and conjugates each 2×2 block). -/
def adjTwoLevelList {d : Type} [DecidableEq d] (l : List (TwoLevelSpec d)) :
    List (TwoLevelSpec d) :=
  (l.map fun s =>
    { a := s.a, b := s.b, hab := s.hab, V := s.Vᴴ
      hV := by
        rw [Matrix.mem_unitaryGroup_iff']
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp s.hV }).reverse

lemma adjTwoLevelList_length {d : Type} [DecidableEq d] (l : List (TwoLevelSpec d)) :
    (adjTwoLevelList l).length = l.length := by
  simp [adjTwoLevelList]

lemma evalTwoLevelList_adj {d : Type} [Fintype d] [DecidableEq d] (l : List (TwoLevelSpec d)) :
    evalTwoLevelList (adjTwoLevelList l) = (evalTwoLevelList l)ᴴ := by
  induction l with
  | nil => simp [adjTwoLevelList, evalTwoLevelList]
  | cons s ss ih =>
      simp only [adjTwoLevelList, List.map_cons, List.reverse_cons, evalTwoLevelList_append,
        evalTwoLevelList, Matrix.mul_one, Matrix.conjTranspose_mul, twoLevelUnitary_conjTranspose]
      simpa [adjTwoLevelList] using congrArg (fun X => X * twoLevelUnitary s.a s.b s.hab s.Vᴴ) ih

/-- Single Givens rotation zeroing entry `(j, k)` using rows `(k, j)`. -/
private lemma givens_zero_entry {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (k j : Fin N) (hkj : k ≠ j) :
    ∃ (V : Matrix Qubit Qubit ℂ), V ∈ Matrix.unitaryGroup Qubit ℂ ∧
      (twoLevelUnitary k j hkj V * M) j k = 0 := by
  set a : ℂ := M k k
  set b : ℂ := M j k
  by_cases hb : b = 0
  · refine ⟨1, Submonoid.one_mem _, ?_⟩
    rw [twoLevelUnitary_one, Matrix.one_mul]; exact hb
  · have hr2_pos : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      nlinarith only [sq_nonneg ‖a‖, hb_pos]
    let r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hr_sq : (r : ℂ) ^ 2 = star a * a + star b * b := by
      have h1 : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt hr2_pos.le
      have ha : star a * a = (‖a‖ ^ 2 : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
      have hbc : star b * b = (‖b‖ ^ 2 : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
      rw [ha, hbc]; exact_mod_cast h1
    let V : Matrix Qubit Qubit ℂ := !![star a / (r : ℂ), star b / (r : ℂ); -b / (r : ℂ), a / (r : ℂ)]
    refine ⟨V, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      rw [Complex.star_def] at hr_sq
      ext p q
      fin_cases p <;> fin_cases q <;>
        simp [V, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [hr_ne]; linear_combination -hr_sq
      · field_simp [hr_ne]; ring
      · field_simp [hr_ne]; ring
      · field_simp [hr_ne]; linear_combination -hr_sq
    · rw [twoLevelUnitary_mul_left]
      simp only [hkj.symm, ↓reduceIte, V, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
      change (-b / (r : ℂ)) * a + (a / (r : ℂ)) * b = 0
      ring

/-- If a unitary matrix `M` has zeros off the diagonal in column `k`, then `‖M k k‖ = 1`
    and row `k` is also zero off the diagonal. -/
private lemma unitary_zero_col_implies_zero_row {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin N) ℂ) (k : Fin N)
    (hcol : ∀ r : Fin N, r ≠ k → M r k = 0) :
    ‖M k k‖ = 1 ∧ ∀ c : Fin N, c ≠ k → M k c = 0 := by
  have hM' : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  have h1 : (Mᴴ * M) k k = 1 := by rw [hM', Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single k] at h1
  · have hnorm_sq : ‖M k k‖ ^ 2 = 1 := by
      rw [Matrix.conjTranspose_apply] at h1
      have hre := congrArg Complex.re h1
      rwa [star_mul_self_re, Complex.one_re] at hre
    have hnorm1 : ‖M k k‖ = 1 := by nlinarith only [hnorm_sq, norm_nonneg (M k k)]
    refine ⟨hnorm1, fun c hc => ?_⟩
    have hM'' : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM
    have h2 : (M * Mᴴ) k k = 1 := by rw [hM'', Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h2
    have hsum_re : ∑ j : Fin N, ‖M k j‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re h2
      rw [Complex.re_sum, Complex.one_re] at hre
      simpa only [Matrix.conjTranspose_apply, mul_star_self_re] using hre
    have hle : ‖M k k‖ ^ 2 + ‖M k c‖ ^ 2 ≤ ∑ j : Fin N, ‖M k j‖ ^ 2 := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := {k, c}) (t := Finset.univ)
        (Finset.subset_univ _) (fun j _ _ => sq_nonneg ‖M k j‖)
      rwa [Finset.sum_pair hc.symm] at hsub
    have hc0 : ‖M k c‖ ^ 2 = 0 := by nlinarith only [hle, hsum_re, hnorm_sq, sq_nonneg ‖M k c‖]
    exact norm_eq_zero.mp (by nlinarith only [hc0, norm_nonneg (M k c)])
  · intro r _ hr; simp [hcol r hr]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Zero all entries `(j, k)` with `k < j < m` without disturbing rows/columns `< k`. -/
private lemma givens_zero_col_prefix {N : ℕ} (k : Fin N) :
    ∀ (m : ℕ) (_hm : m ≤ N) (M : Matrix (Fin N) (Fin N) ℂ)
      (_hM : M ∈ Matrix.unitaryGroup (Fin N) ℂ)
      (_hprev_col : ∀ r c : Fin N, c.val < k.val → r ≠ c → M r c = 0)
      (_hprev_row : ∀ r c : Fin N, r.val < k.val → r ≠ c → M r c = 0),
      ∃ l : List (TwoLevelSpec (Fin N)),
        l.length ≤ m ∧
        (∀ r c : Fin N, c.val < k.val → r ≠ c → (evalTwoLevelList l * M) r c = 0) ∧
        (∀ r c : Fin N, r.val < k.val → r ≠ c → (evalTwoLevelList l * M) r c = 0) ∧
        (∀ j : Fin N, k.val < j.val → j.val < m → (evalTwoLevelList l * M) j k = 0) := by
  intro m
  induction m with
  | zero =>
      intro _ M _ hpc hpr
      exact ⟨[], le_rfl, by simpa [evalTwoLevelList] using hpc,
        by simpa [evalTwoLevelList] using hpr, fun j _ hj => by omega⟩
  | succ m ih =>
      intro hm M hM hpc hpr
      obtain ⟨l, hlen, hpc', hpr', hz'⟩ := ih (Nat.le_of_succ_le hm) M hM hpc hpr
      by_cases hkm : k.val < m
      · let j : Fin N := ⟨m, hm⟩
        have hkj : k ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [j] at this; omega
        let M' := evalTwoLevelList l * M
        obtain ⟨V, hVu, hzero⟩ := givens_zero_entry M' k j hkj
        let s : TwoLevelSpec (Fin N) := ⟨k, j, hkj, V, hVu⟩
        refine ⟨s :: l, by simp; omega, ?_, ?_, ?_⟩
        · intro r c hc hrc
          rw [evalTwoLevelList, Matrix.mul_assoc]
          change (twoLevelUnitary k j hkj V * M') r c = 0
          rw [twoLevelUnitary_mul_left]
          have hkc : k ≠ c := fun h => by subst h; omega
          have hjc : j ≠ c := fun h => by subst h; dsimp only [j] at hc; omega
          by_cases hrk : r = k
          · simp [M', hrk, hpc' k c hc hkc, hpc' j c hc hjc]
          · by_cases hrj : r = j
            · simp [M', hrj, hkj.symm, hpc' k c hc hkc, hpc' j c hc hjc]
            · simp [M', hrk, hrj, hpc' r c hc hrc]
        · intro r c hr hrc
          rw [evalTwoLevelList, Matrix.mul_assoc]
          change (twoLevelUnitary k j hkj V * M') r c = 0
          rw [twoLevelUnitary_mul_left]
          have hrk : r ≠ k := fun h => by subst h; omega
          have hrj : r ≠ j := fun h => by subst h; dsimp only [j] at hr; omega
          simp [M', hrk, hrj, hpr' r c hr hrc]
        · intro j' hkj' hj'm
          rw [evalTwoLevelList, Matrix.mul_assoc]
          change (twoLevelUnitary k j hkj V * M') j' k = 0
          by_cases hjm : j'.val = m
          · have hjeq : j' = j := Fin.ext hjm
            rw [hjeq]; exact hzero
          · have hj'lt : j'.val < m := by omega
            have hj'k : j' ≠ k := fun h => by subst h; omega
            have hj'j : j' ≠ j := fun h => hjm (congrArg Fin.val h)
            rw [twoLevelUnitary_mul_left]
            simp [M', hj'k, hj'j, hz' j' hkj' hj'lt]
      · refine ⟨l, by omega, hpc', hpr', fun j hkj hjm => hz' j hkj (by omega)⟩

/-- Reduce ANY unitary `U ∈ U(N)` to a diagonal unitary via `≤ N * (N - 1)` two-level unitaries. -/
private lemma givens_to_diagonal {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∀ (k : ℕ) (_hk : k ≤ N),
      ∃ l : List (TwoLevelSpec (Fin N)),
        l.length ≤ k * N ∧
        (∀ r c : Fin N, c.val < k → r ≠ c → (evalTwoLevelList l * U) r c = 0) ∧
        (∀ r c : Fin N, r.val < k → r ≠ c → (evalTwoLevelList l * U) r c = 0) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨[], by simp, fun _ _ h => by omega, fun _ _ h => by omega⟩
  | succ k ih =>
      intro hk
      obtain ⟨l, hlen, hpc, hpr⟩ := ih (Nat.le_of_succ_le hk)
      let kf : Fin N := ⟨k, hk⟩
      let M := evalTwoLevelList l * U
      have hMu : M ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        Submonoid.mul_mem _ (evalTwoLevelList_mem_unitary l) hU
      obtain ⟨l_c, hlen_c, hpc', hpr', hz'⟩ := givens_zero_col_prefix kf N le_rfl M hMu hpc hpr
      let M' := evalTwoLevelList l_c * M
      have hM'u : M' ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        Submonoid.mul_mem _ (evalTwoLevelList_mem_unitary l_c) hMu
      have hcol_kf : ∀ r : Fin N, r ≠ kf → M' r kf = 0 := fun r hr => by
        by_cases hlt : r.val < k
        · exact hpr' r kf hlt hr
        · have hgt : k < r.val := by
            have hne : r.val ≠ k := fun h => hr (Fin.ext h)
            omega
          exact hz' r hgt r.isLt
      have hrow_kf : ∀ c : Fin N, c ≠ kf → M' kf c = 0 :=
        (unitary_zero_col_implies_zero_row hM'u kf hcol_kf).2
      refine ⟨l_c ++ l, ?_, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul]; omega
      · intro r c hc hrc
        rw [evalTwoLevelList_append, Matrix.mul_assoc]
        by_cases hck : c.val = k
        · have hceq : c = kf := Fin.ext hck
          rw [hceq] at hrc ⊢; exact hcol_kf r hrc
        · have hclt : c.val < kf.val := by dsimp only [kf]; omega
          exact hpc' r c hclt hrc
      · intro r c hr hrc
        rw [evalTwoLevelList_append, Matrix.mul_assoc]
        by_cases hrk : r.val = k
        · have hreq : r = kf := Fin.ext hrk
          rw [hreq] at hrc ⊢; exact hrow_kf c hrc.symm
        · have hrlt : r.val < kf.val := by dsimp only [kf]; omega
          exact hpr' r c hrlt hrc

/-- Reduce any diagonal unitary on `Fin N` (`2 ≤ N`) to `1` via `≤ N` two-level unitaries. -/
private lemma diagonal_to_id {N : ℕ} (hN : 2 ≤ N)
    (D : Matrix (Fin N) (Fin N) ℂ) (hDu : D ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hdiag : ∀ r c : Fin N, r ≠ c → D r c = 0) :
    ∀ (k : ℕ) (_hk : k ≤ N),
      ∃ l : List (TwoLevelSpec (Fin N)),
        l.length ≤ k ∧
        (∀ r c : Fin N, r ≠ c → (evalTwoLevelList l * D) r c = 0) ∧
        (∀ r : Fin N, r.val < k → (evalTwoLevelList l * D) r r = 1) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨[], le_rfl, by simpa [evalTwoLevelList] using hdiag, fun _ h => by omega⟩
  | succ k ih =>
      intro hk
      obtain ⟨l, hlen, hdiag', hone'⟩ := ih (Nat.le_of_succ_le hk)
      let kf : Fin N := ⟨k, hk⟩
      let kf' : Fin N := ⟨(k + 1) % N, Nat.mod_lt _ (by omega)⟩
      have hkne : kf ≠ kf' := by
        intro h
        have hv : k = (k + 1) % N := congrArg Fin.val h
        by_cases hlast : k + 1 < N
        · rw [Nat.mod_eq_of_lt hlast] at hv; omega
        · have heq : k + 1 = N := by omega
          rw [heq, Nat.mod_self] at hv; omega
      let M := evalTwoLevelList l * D
      have hMu : M ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        Submonoid.mul_mem _ (evalTwoLevelList_mem_unitary l) hDu
      have hnorm : ‖M kf kf‖ = 1 :=
        (unitary_zero_col_implies_zero_row hMu kf (fun r hr => hdiag' r kf hr)).1
      have hmul1 : star (M kf kf) * M kf kf = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
      let V : Matrix Qubit Qubit ℂ := Matrix.diagonal ![star (M kf kf), 1]
      have hVu : V ∈ Matrix.unitaryGroup Qubit ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        ext p q
        fin_cases p <;> fin_cases q <;>
          simp [V, Matrix.mul_apply, Fin.sum_univ_two]
        rw [mul_comm]; exact hmul1
      let s : TwoLevelSpec (Fin N) := ⟨kf, kf', hkne, V, hVu⟩
      refine ⟨s :: l, by simp; omega, ?_, ?_⟩
      · intro r c hrc
        rw [evalTwoLevelList, Matrix.mul_assoc]
        change (twoLevelUnitary kf kf' hkne V * M) r c = 0
        rw [twoLevelUnitary_mul_left]
        by_cases hrk : r = kf
        · subst hrk; simp [V, M, hdiag' kf c hrc]
        · by_cases hrk' : r = kf'
          · subst hrk'; simp [V, M, hkne.symm, hdiag' kf' c hrc]
          · simp [M, hrk, hrk', hdiag' r c hrc]
      · intro r hr
        rw [evalTwoLevelList, Matrix.mul_assoc]
        change (twoLevelUnitary kf kf' hkne V * M) r r = 1
        rw [twoLevelUnitary_mul_left]
        by_cases hrk : r = kf
        · subst hrk
          have hmul1' : (starRingEnd ℂ) (M kf kf) * M kf kf = 1 := by
            simpa [Complex.star_def] using hmul1
          simp [V, hmul1']
        · have hrlt : r.val < k := by
            have : r.val ≠ k := fun h => hrk (Fin.ext h)
            omega
          by_cases hrk' : r = kf'
          · subst hrk'; simp [V, M, hkne.symm, hone' kf' hrlt]
          · simp [M, hrk, hrk', hone' r hrlt]

/-- **Exact Givens 2-level factorization on `Fin N` (`2 ≤ N`):**
    Every `U ∈ U(N)` equals a product of at most `N^2` two-level unitaries! -/
lemma unitary_twoLevel_decomp_fin {N : ℕ} (hN : 2 ≤ N)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ l : List (TwoLevelSpec (Fin N)), l.length ≤ N * N ∧ evalTwoLevelList l = U := by
  obtain ⟨l1, hlen1, hcol, _⟩ := givens_to_diagonal U hU (N - 1) (Nat.sub_le N 1)
  let D := evalTwoLevelList l1 * U
  have hDu : D ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    Submonoid.mul_mem _ (evalTwoLevelList_mem_unitary l1) hU
  have hdiag : ∀ r c : Fin N, r ≠ c → D r c = 0 := fun r c hrc => by
    by_cases hclt : c.val < N - 1
    · exact hcol r c hclt hrc
    · have hceq : c.val = N - 1 := by omega
      -- All rows `r < N - 1` already have zero in column `c` because columns `r < N - 1` have zero off-diag
      have hrlt : r.val < N - 1 := by
        have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
        omega
      exact (unitary_zero_col_implies_zero_row hDu r (fun r' hr' => hcol r' r hrlt hr')).2 c hrc.symm
  obtain ⟨l2, hlen2, hdiag2, hone2⟩ := diagonal_to_id hN D hDu hdiag N le_rfl
  have hid : evalTwoLevelList (l2 ++ l1) * U = 1 := by
    rw [evalTwoLevelList_append, Matrix.mul_assoc]
    ext r c
    rw [Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simpa [D] using hone2 r r.isLt
    · simp only [hrc, ↓reduceIte]; exact hdiag2 r c hrc
  let l_tot := adjTwoLevelList (l2 ++ l1)
  refine ⟨l_tot, ?_, ?_⟩
  · rw [adjTwoLevelList_length, List.length_append]
    have hmul : (N - 1) * N + N = N * N := by
      cases N with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    omega
  · rw [evalTwoLevelList_adj]
    have hG' : (evalTwoLevelList (l2 ++ l1))ᴴ * evalTwoLevelList (l2 ++ l1) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (evalTwoLevelList_mem_unitary (l2 ++ l1))
    calc (evalTwoLevelList (l2 ++ l1))ᴴ
        = (evalTwoLevelList (l2 ++ l1))ᴴ * (evalTwoLevelList (l2 ++ l1) * U) := by
            rw [hid, Matrix.mul_one]
      _ = ((evalTwoLevelList (l2 ++ l1))ᴴ * evalTwoLevelList (l2 ++ l1)) * U := by
            rw [Matrix.mul_assoc]
      _ = U := by rw [hG', Matrix.one_mul]

/-- **Exact multi-qubit elementary-gate decomposition:**
    For EVERY `q ≥ 1` and EVERY `U ∈ U(2^q)`, there exists `w : List (ElemGate q)` of length
    `≤ 10 * 12 ^ q` whose exact evaluation is `U` (ZERO extra ancillas, ZERO approximation error). -/
theorem unitary_elemWord_decomp {q : ℕ} (hq : 1 ≤ q)
    (U : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ) :
    ∃ w : List (ElemGate q), w.length ≤ 10 * 12 ^ q ∧ evalElemWord w = U := by
  let e : Fin (2 ^ q) ≃ (Fin q → Qubit) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])).symm
  let U_fin : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ := Matrix.reindex e.symm e.symm U
  have hU_fin : U_fin ∈ Matrix.unitaryGroup (Fin (2 ^ q)) ℂ := by
    have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    simp only [U_fin, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm]
    rw [Equiv.sum_comp e (fun z => star (U z (e i)) * U z (e j))]
    have h1 := congrFun (congrFun hU' (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
    rw [h1, Matrix.one_apply]
    simp only [e.injective.eq_iff]
  have hN2 : 2 ≤ 2 ^ q := by
    have : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    simpa using this
  obtain ⟨l_fin, hlen_fin, heq_fin⟩ := unitary_twoLevel_decomp_fin hN2 U_fin hU_fin
  -- Transport each 2-level spec from `Fin (2^q)` to `Fin q → Qubit` via `e`
  let l_q : List (TwoLevelSpec (Fin q → Qubit)) :=
    l_fin.map fun s => ⟨e s.a, e s.b, e.injective.ne s.hab, s.V, s.hV⟩
  have htransport : ∀ l : List (TwoLevelSpec (Fin (2 ^ q))),
      evalTwoLevelList (l.map fun s => ⟨e s.a, e s.b, e.injective.ne s.hab, s.V, s.hV⟩) =
        Matrix.reindex e e (evalTwoLevelList l) := by
    intro l
    induction l with
    | nil =>
        ext x y
        simp [evalTwoLevelList, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    | cons s ss ih =>
        simp only [List.map_cons, evalTwoLevelList, ih]
        ext x y
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun z _ => ?_
        congr 1
        simp only [twoLevelUnitary]
        have hxa : x = e s.a ↔ e.symm x = s.a :=
          ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
        have hxb : x = e s.b ↔ e.symm x = s.b :=
          ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
        have hza : z = e s.a ↔ e.symm z = s.a :=
          ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
        have hzb : z = e s.b ↔ e.symm z = s.b :=
          ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
        have hxz : x = z ↔ e.symm x = e.symm z := e.symm.injective.eq_iff.symm
        simp only [ne_eq, hxa, hxb, hza, hzb, hxz]
  have heq_q : evalTwoLevelList l_q = U := by
    rw [htransport l_fin, heq_fin]
    ext x y
    simp [U_fin, Matrix.reindex_apply, Matrix.submatrix_apply]
  -- Compile each 2-level unitary in `l_q` into `≤ 10 * 3 ^ q` elementary gates
  have hcomp : ∀ l : List (TwoLevelSpec (Fin q → Qubit)),
      ∃ w : List (ElemGate q), w.length ≤ l.length * (10 * 3 ^ q) ∧
        evalElemWord w = evalTwoLevelList l := by
    intro l
    induction l with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons s ss ih =>
        obtain ⟨ws, hws_len, hws_eq⟩ := twoLevel_elemWord hq s.a s.b s.hab s.hV
        obtain ⟨wss, hwss_len, hwss_eq⟩ := ih
        refine ⟨ws ++ wss, ?_, ?_⟩
        · calc (ws ++ wss).length = ws.length + wss.length := List.length_append
            _ ≤ 10 * 3 ^ q + ss.length * (10 * 3 ^ q) := Nat.add_le_add hws_len hwss_len
            _ = (s :: ss).length * (10 * 3 ^ q) := by
                rw [List.length_cons, add_mul, one_mul, add_comm]
        · rw [evalElemWord_append, hws_eq, hwss_eq, evalTwoLevelList]
  obtain ⟨w, hw_len, hw_eq⟩ := hcomp l_q
  refine ⟨w, ?_, hw_eq.trans heq_q⟩
  have hlq_len : l_q.length ≤ 4 ^ q := by
    have h4 : 2 ^ q * 2 ^ q = 4 ^ q := by
      rw [← mul_pow]; norm_num
    simpa [l_q, h4] using hlen_fin
  calc w.length ≤ l_q.length * (10 * 3 ^ q) := hw_len
    _ ≤ 4 ^ q * (10 * 3 ^ q) := Nat.mul_le_mul_right _ hlq_len
    _ = 10 * (4 ^ q * 3 ^ q) := by ring
    _ = 10 * 12 ^ q := by rw [← mul_pow]; norm_num

end GivensDecomposition

/-! ## Section 5: Clifford+T Compilation, Telescoping Error, & `solovayKitaevOfSU2` -/

section MultiQubitCompilation

/-- Lift a single-qubit `CliffordTGate 1` to qubit `i : Fin q` of a `q`-qubit register. -/
def liftCliffordTGate {q : ℕ} (i : Fin q) : CliffordTGate 1 → CliffordTGate q
  | .H _ => .H i
  | .T _ => .T i
  | .Tdag _ => .Tdag i
  | .CNOT c t hne => absurd (Subsingleton.elim c t) hne

/-- Lift a single-qubit Clifford+T word to qubit `i : Fin q`. -/
def liftCliffordTWord {q : ℕ} (i : Fin q) (w : List (CliffordTGate 1)) : List (CliffordTGate q) :=
  w.map (liftCliffordTGate i)

lemma liftCliffordTWord_length {q : ℕ} (i : Fin q) (w : List (CliffordTGate 1)) :
    (liftCliffordTWord i w).length = w.length :=
  List.length_map _

lemma evalCliffordTWord_append {q : ℕ} (w₁ w₂ : List (CliffordTGate q)) :
    evalCliffordTWord (w₁ ++ w₂) = evalCliffordTWord w₁ * evalCliffordTWord w₂ := by
  induction w₁ with
  | nil => simp [evalCliffordTWord]
  | cons g gs ih => simp [evalCliffordTWord, ih, Matrix.mul_assoc]

/-- Equivalence `(Fin 1 → Qubit) ≃ Qubit`. -/
def qubit1Equiv : (Fin 1 → Qubit) ≃ Qubit :=
  Equiv.funUnique (Fin 1) Qubit

lemma liftSingleQubitGate_reindex_qubit1 (G : Matrix Qubit Qubit ℂ) :
    Matrix.reindex qubit1Equiv qubit1Equiv (liftSingleQubitGate (0 : Fin 1) G) = G := by
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, liftSingleQubitGate, qubit1Equiv]
  simp

lemma evalCliffordTWord_lift {q : ℕ} (i : Fin q) (w : List (CliffordTGate 1)) :
    evalCliffordTWord (liftCliffordTWord i w) =
      liftSingleQubitGate i (Matrix.reindex qubit1Equiv qubit1Equiv (evalCliffordTWord w)) := by
  induction w with
  | nil =>
      simp only [liftCliffordTWord, List.map_nil, evalCliffordTWord]
      have h1 : Matrix.reindex qubit1Equiv qubit1Equiv (1 : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ) = 1 := by
        ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      rw [h1, liftSingleQubitGate_one]
  | cons g gs ih =>
      simp only [liftCliffordTWord, List.map_cons, evalCliffordTWord]
      rw [show List.map (liftCliffordTGate i) gs = liftCliffordTWord i gs from rfl, ih]
      have hreind_mul : Matrix.reindex qubit1Equiv qubit1Equiv (evalCliffordTGate g * evalCliffordTWord gs) =
          Matrix.reindex qubit1Equiv qubit1Equiv (evalCliffordTGate g) *
          Matrix.reindex qubit1Equiv qubit1Equiv (evalCliffordTWord gs) := by
        ext a b
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
        exact (Equiv.sum_comp qubit1Equiv.symm _).symm
      rw [hreind_mul, ← liftSingleQubitGate_mul]
      congr 1
      cases g with
      | H c =>
          have hc : c = 0 := Subsingleton.elim c 0
          subst hc
          rw [liftCliffordTGate, evalCliffordTGate, evalCliffordTGate,
            liftSingleQubitGate_reindex_qubit1]
      | T c =>
          have hc : c = 0 := Subsingleton.elim c 0
          subst hc
          rw [liftCliffordTGate, evalCliffordTGate, evalCliffordTGate,
            liftSingleQubitGate_reindex_qubit1]
      | Tdag c =>
          have hc : c = 0 := Subsingleton.elim c 0
          subst hc
          rw [liftCliffordTGate, evalCliffordTGate, evalCliffordTGate,
            liftSingleQubitGate_reindex_qubit1]
      | CNOT c t hne => exact absurd (Subsingleton.elim c t) hne

/-- Matrix reindexing by an equivalence preserves L2 operator norm. -/
lemma reindex_l2_opNorm_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex e e A) v‖ ≤
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖
  let v' : EuclideanSpace ℂ α := WithLp.toLp 2 (fun x => v.ofLp (e x))
  have hv'_norm : ‖v'‖ = ‖v‖ := by
    have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e (fun y => ‖v.ofLp y‖ ^ 2)
    nlinarith only [hsq, norm_nonneg v', norm_nonneg v]
  have hout_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex e e A) v‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v'‖ := by
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex e e A) v‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, v']
      exact (Equiv.sum_comp e (fun y => A x (e.symm y) * v.ofLp y)).symm.trans
        (Finset.sum_congr rfl fun z _ => by simp)
    nlinarith only [hsq, norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex e e A) v),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A v')]
  rw [hout_norm, ← hv'_norm]
  exact ContinuousLinearMap.le_opNorm _ v'

/-- Lifting a 2×2 matrix to qubit `i` of a `q`-qubit register does not increase L2 operator norm. -/
lemma liftSingleQubitGate_l2_opNorm_le {q : ℕ} (i : Fin q) (A : Matrix Qubit Qubit ℂ) :
    ‖liftSingleQubitGate i A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSingleQubitGate i A) v‖ ≤
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖
  let e : ({j : Fin q // j ≠ i} → Qubit) × Qubit ≃ (Fin q → Qubit) :=
    { toFun := fun p j => if h : j = i then p.2 else p.1 ⟨j, h⟩
      invFun := fun x => (fun j => x j.1, x i)
      left_inv := fun ⟨r, b⟩ => Prod.ext (funext fun ⟨j, hj⟩ => by simp [hj]) (by simp)
      right_inv := fun x => funext fun j => by by_cases h : j = i <;> simp [h] }
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSingleQubitGate i A) v‖ ^ 2 ≤
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    let vr : EuclideanSpace ℂ Qubit := WithLp.toLp 2 (fun b => v.ofLp (e (r, b)))
    have hvr : ∑ b : Qubit, ‖v.ofLp (e (r, b))‖ ^ 2 = ‖vr‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have hslice : ∑ b : Qubit, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSingleQubitGate i A) v).ofLp (e (r, b))‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A vr‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 2
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, vr]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun b' _ => ?_
        have ho : ∀ j, j ≠ i → e (r, b) j = e (r, b') j := fun j hj => by simp [e, hj]
        rw [liftSingleQubitGate, ite_of_pos ho]
        simp [e]
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun b' _ => ?_
        have hnot : ¬ ∀ j, j ≠ i → e (r, b) j = e (r', b') j := by
          intro hall
          apply hr'
          funext ⟨j, hj⟩
          have := hall j hj
          simpa [e, hj] using this.symm
        rw [liftSingleQubitGate, ite_of_neg hnot, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hslice, hvr, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ vr) 2
  have hnn1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSingleQubitGate i A) v‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith only [hsq, hnn1, hnn2]

lemma liftSingleQubitGate_sub {q : ℕ} (i : Fin q) (A B : Matrix Qubit Qubit ℂ) :
    liftSingleQubitGate i A - liftSingleQubitGate i B = liftSingleQubitGate i (A - B) := by
  ext x y
  simp only [Matrix.sub_apply, liftSingleQubitGate]
  split_ifs <;> simp

lemma liftSingleQubitGate_smul {q : ℕ} (i : Fin q) (c : ℂ) (A : Matrix Qubit Qubit ℂ) :
    c • liftSingleQubitGate i A = liftSingleQubitGate i (c • A) := by
  ext x y
  simp only [Matrix.smul_apply, liftSingleQubitGate, smul_eq_mul]
  split_ifs <;> simp

/-- Unitary product telescoping in L2 operator norm:
    `‖(A₁ * A₂) - (B₁ * B₂)‖ ≤ ‖A₁ - B₁‖ + ‖A₂ - B₂‖` whenever `A₁, B₂` are unitary. -/
lemma unitary_mul_sub_l2_opNorm_le {d : Type} [Fintype d] [DecidableEq d]
    {A₁ A₂ B₁ B₂ : Matrix d d ℂ}
    (hA₁ : A₁ ∈ Matrix.unitaryGroup d ℂ) (hB₂ : B₂ ∈ Matrix.unitaryGroup d ℂ) :
    ‖A₁ * A₂ - B₁ * B₂‖ ≤ ‖A₁ - B₁‖ + ‖A₂ - B₂‖ := by
  have hsplit : A₁ * A₂ - B₁ * B₂ = A₁ * (A₂ - B₂) + (A₁ - B₁) * B₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hsplit]
  calc ‖A₁ * (A₂ - B₂) + (A₁ - B₁) * B₂‖
      ≤ ‖A₁ * (A₂ - B₂)‖ + ‖(A₁ - B₁) * B₂‖ := norm_add_le _ _
    _ ≤ ‖A₁‖ * ‖A₂ - B₂‖ + ‖A₁ - B₁‖ * ‖B₂‖ :=
        add_le_add (Matrix.l2_opNorm_mul A₁ (A₂ - B₂)) (Matrix.l2_opNorm_mul (A₁ - B₁) B₂)
    _ ≤ 1 * ‖A₂ - B₂‖ + ‖A₁ - B₁‖ * 1 :=
        add_le_add (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hA₁) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (unitary_l2_opNorm_le_one hB₂) (norm_nonneg _))
    _ = ‖A₁ - B₁‖ + ‖A₂ - B₂‖ := by ring

/-- Compile any word `w : List (ElemGate q)` into a `List (CliffordTGate q)` using a single-qubit
    synthesis oracle `h_su2` at per-gate precision `p_gate ≥ 1`. -/
lemma compile_elemWord_cliffordT {q : ℕ} (C_su2 D_su2 : ℕ)
    (h_su2 : ∀ (U : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ),
      U ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ →
      ∀ p : ℕ, 1 ≤ p →
      ∃ (w : List (CliffordTGate 1)) (φ : ℝ),
        w.length ≤ C_su2 * p ^ D_su2 ∧
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - U‖ ≤ (2 : ℝ) ^ (-(p : ℝ)))
    (p_gate : ℕ) (hp : 1 ≤ p_gate) (w : List (ElemGate q)) :
    ∃ (w_ct : List (CliffordTGate q)) (φ : ℝ),
      w_ct.length ≤ w.length * (C_su2 * p_gate ^ D_su2 + 1) ∧
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ct - evalElemWord w‖ ≤
        (w.length : ℝ) * (2 : ℝ) ^ (-(p_gate : ℝ)) := by
  induction w with
  | nil =>
      refine ⟨[], 0, by simp, ?_⟩
      simp [evalCliffordTWord, evalElemWord]
  | cons g gs ih =>
      obtain ⟨w_tail, φ_tail, hlen_tail, herr_tail⟩ := ih
      -- Compile the head gate `g`
      have hhead : ∃ (w_h : List (CliffordTGate q)) (φ_h : ℝ),
          w_h.length ≤ C_su2 * p_gate ^ D_su2 + 1 ∧
          ‖Complex.exp (Complex.I * (φ_h : ℂ)) • evalCliffordTWord w_h - evalElemGate g‖ ≤
            (2 : ℝ) ^ (-(p_gate : ℝ)) := by
        cases g with
        | cnot c t hne =>
            refine ⟨[.CNOT c t hne], 0, by simp, ?_⟩
            simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
              evalCliffordTWord, evalCliffordTGate, evalElemGate, Matrix.mul_one, sub_self, norm_zero]
            exact Real.rpow_nonneg (by norm_num) _
        | single i G hG =>
            let G1 : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ :=
              Matrix.reindex qubit1Equiv.symm qubit1Equiv.symm G
            have hG1u : G1 ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ := by
              have hG' : Gᴴ * G = 1 := Matrix.mem_unitaryGroup_iff'.mp hG
              rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
              ext x y
              simp only [G1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
                Matrix.submatrix_apply, Equiv.symm_symm]
              rw [Equiv.sum_comp qubit1Equiv (fun z => star (G z (qubit1Equiv x)) * G z (qubit1Equiv y))]
              have h1 := congrFun (congrFun hG' (qubit1Equiv x)) (qubit1Equiv y)
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
              rw [h1, Matrix.one_apply]
              simp only [qubit1Equiv.injective.eq_iff]
            obtain ⟨w1, φ1, hw1_len, hw1_err⟩ := h_su2 G1 hG1u p_gate hp
            refine ⟨liftCliffordTWord i w1, φ1, by rw [liftCliffordTWord_length]; omega, ?_⟩
            rw [evalCliffordTWord_lift, liftSingleQubitGate_smul]
            have hGeq : G = Matrix.reindex qubit1Equiv qubit1Equiv G1 := by
              ext a b; simp [G1, Matrix.reindex_apply, Matrix.submatrix_apply]
            change ‖liftSingleQubitGate i (Complex.exp (Complex.I * (φ1 : ℂ)) •
              Matrix.reindex qubit1Equiv qubit1Equiv (evalCliffordTWord w1)) -
              liftSingleQubitGate i G‖ ≤ _
            rw [liftSingleQubitGate_sub]
            have hdiff_eq : Complex.exp (Complex.I * (φ1 : ℂ)) •
                Matrix.reindex qubit1Equiv qubit1Equiv (evalCliffordTWord w1) - G =
                Matrix.reindex qubit1Equiv qubit1Equiv
                  (Complex.exp (Complex.I * (φ1 : ℂ)) • evalCliffordTWord w1 - G1) := by
              ext a b
              simp [G1, Matrix.reindex_apply, Matrix.submatrix_apply]
            rw [hdiff_eq]
            exact (liftSingleQubitGate_l2_opNorm_le i _).trans
              ((reindex_l2_opNorm_le qubit1Equiv _).trans hw1_err)
      obtain ⟨w_h, φ_h, hlen_h, herr_h⟩ := hhead
      refine ⟨w_h ++ w_tail, φ_h + φ_tail, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, Nat.succ_mul]
        omega
      · rw [evalCliffordTWord_append, evalElemWord]
        have hphase_mul : Complex.exp (Complex.I * ((φ_h + φ_tail : ℝ) : ℂ)) •
            (evalCliffordTWord w_h * evalCliffordTWord w_tail) =
            (Complex.exp (Complex.I * (φ_h : ℂ)) • evalCliffordTWord w_h) *
            (Complex.exp (Complex.I * (φ_tail : ℂ)) • evalCliffordTWord w_tail) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [hphase_mul]
        have hAu : Complex.exp (Complex.I * (φ_h : ℂ)) • evalCliffordTWord w_h ∈
            Matrix.unitaryGroup (Fin q → Qubit) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            star_exp_I_mul_ofReal, ← Complex.exp_add]
          have h0 : -Complex.I * (φ_h : ℂ) + Complex.I * (φ_h : ℂ) = 0 := by ring
          have hw_h' : (evalCliffordTWord w_h)ᴴ * evalCliffordTWord w_h = 1 :=
            Matrix.mem_unitaryGroup_iff'.mp (evalCliffordTWord_mem_unitary w_h)
          rw [h0, Complex.exp_zero, one_smul, hw_h']
        have hBu := evalElemWord_mem_unitary gs
        calc ‖(Complex.exp (Complex.I * (φ_h : ℂ)) • evalCliffordTWord w_h) *
                (Complex.exp (Complex.I * (φ_tail : ℂ)) • evalCliffordTWord w_tail) -
                evalElemGate g * evalElemWord gs‖
            ≤ ‖Complex.exp (Complex.I * (φ_h : ℂ)) • evalCliffordTWord w_h - evalElemGate g‖ +
              ‖Complex.exp (Complex.I * (φ_tail : ℂ)) • evalCliffordTWord w_tail - evalElemWord gs‖ :=
                unitary_mul_sub_l2_opNorm_le hAu hBu
          _ ≤ (2 : ℝ) ^ (-(p_gate : ℝ)) + (gs.length : ℝ) * (2 : ℝ) ^ (-(p_gate : ℝ)) :=
                add_le_add herr_h herr_tail
          _ = ((List.length (g :: gs) : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_gate : ℝ)) := by
                simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- Operator norm is bounded by `2^q` times the max entrywise magnitude. -/
lemma l2_opNorm_le_card_mul_entry {q : ℕ} (A : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hA : ∀ x y, ‖A x y‖ ≤ ε) :
    ‖A‖ ≤ ((2 ^ q : ℕ) : ℝ) * ε := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ((2 ^ q : ℕ) : ℝ) * ε * ‖v‖
  have hcard : (Fintype.card (Fin q → Qubit) : ℝ) = ((2 ^ q : ℕ) : ℝ) := by
    simp [Fintype.card_pi, Fintype.card_fin]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ^ 2 ≤
      (((2 ^ q : ℕ) : ℝ) * ε * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ x : Fin q → Qubit,
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x‖ ^ 2 ≤ ((2 ^ q : ℕ) : ℝ) * ε ^ 2 * ‖v‖ ^ 2 := fun x => by
      have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x‖ ≤ ∑ y, ε * ‖v.ofLp y‖ := by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hA x y) (norm_nonneg _)
      have h2 : ∑ y, ε * ‖v.ofLp y‖ = ε * ∑ y, ‖v.ofLp y‖ := (Finset.mul_sum _ _ _).symm
      rw [h2] at h1
      have hcs : (∑ y : Fin q → Qubit, ‖v.ofLp y‖) ^ 2 ≤ ((2 ^ q : ℕ) : ℝ) * ‖v‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q → Qubit))
          (fun _ => (1 : ℝ)) (fun y => ‖v.ofLp y‖)
        simpa [EuclideanSpace.norm_sq_eq, hcard] using h
      calc ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x‖ ^ 2
          ≤ (ε * ∑ y, ‖v.ofLp y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ε ^ 2 * (∑ y, ‖v.ofLp y‖) ^ 2 := mul_pow _ _ 2
        _ ≤ ε ^ 2 * (((2 ^ q : ℕ) : ℝ) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg ε)
        _ = ((2 ^ q : ℕ) : ℝ) * ε ^ 2 * ‖v‖ ^ 2 := by ring
    calc ∑ x : Fin q → Qubit, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x‖ ^ 2
        ≤ ∑ _x : Fin q → Qubit, (((2 ^ q : ℕ) : ℝ) * ε ^ 2 * ‖v‖ ^ 2) :=
          Finset.sum_le_sum fun x _ => hrow x
      _ = ((2 ^ q : ℕ) : ℝ) * (((2 ^ q : ℕ) : ℝ) * ε ^ 2 * ‖v‖ ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (((2 ^ q : ℕ) : ℝ) * ε * ‖v‖) ^ 2 := by ring
  have hnn1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ := norm_nonneg _
  have hnn2 : 0 ≤ ((2 ^ q : ℕ) : ℝ) * ε * ‖v‖ := by positivity
  nlinarith only [hsq, hnn1, hnn2]

private lemma sk_gateCount_poly_bound (C_su2 D_su2 : ℕ) (hC : 1 ≤ C_su2) (q p : ℕ) (hp : 1 ≤ p) :
    ((10 * 12 ^ q * (C_su2 * (p + 4 * q + 4) ^ D_su2 + 1) : ℕ) : ℝ) ≤
      ((20 * (C_su2 : ℝ) * (9 : ℝ) ^ D_su2) + 16) *
        ((2 : ℝ) ^ q) ^ (4 + D_su2) * (p : ℝ) ^ (4 + D_su2) := by
  have hq_le : (q : ℝ) ≤ (2 : ℝ) ^ q := by
    exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
  have h2q1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hbase : ((p + 4 * q + 4 : ℕ) : ℝ) ≤ 9 * (2 : ℝ) ^ q * (p : ℝ) := by
    push_cast
    have h1 : (q : ℝ) ≤ (2 : ℝ) ^ q * (p : ℝ) := by nlinarith only [hq_le, hp1]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ q * (p : ℝ) := by nlinarith only [h2q1, hp1]
    have h3 : (p : ℝ) ≤ (2 : ℝ) ^ q * (p : ℝ) := by nlinarith only [h2q1, hp1]
    linarith only [h1, h2, h3]
  have hpow : (((p + 4 * q + 4 : ℕ) : ℝ)) ^ D_su2 ≤ (9 : ℝ) ^ D_su2 * ((2 : ℝ) ^ q) ^ D_su2 * (p : ℝ) ^ D_su2 := by
    calc (((p + 4 * q + 4 : ℕ) : ℝ)) ^ D_su2
        ≤ (9 * (2 : ℝ) ^ q * (p : ℝ)) ^ D_su2 := pow_le_pow_left₀ (by positivity) hbase D_su2
      _ = (9 : ℝ) ^ D_su2 * ((2 : ℝ) ^ q) ^ D_su2 * (p : ℝ) ^ D_su2 := by rw [mul_pow, mul_pow]
  have h12 : (12 : ℝ) ^ q ≤ ((2 : ℝ) ^ q) ^ 4 := by
    rw [← pow_mul, mul_comm q 4, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (12 : ℝ) ≤ 2 ^ 4) q
  have hC1 : (1 : ℝ) ≤ (C_su2 : ℝ) := by exact_mod_cast hC
  have hinner : (C_su2 : ℝ) * (((p + 4 * q + 4 : ℕ) : ℝ)) ^ D_su2 + 1 ≤
      2 * (C_su2 : ℝ) * (9 : ℝ) ^ D_su2 * ((2 : ℝ) ^ q) ^ D_su2 * (p : ℝ) ^ D_su2 := by
    have hge1 : (1 : ℝ) ≤ (C_su2 : ℝ) * (9 : ℝ) ^ D_su2 * ((2 : ℝ) ^ q) ^ D_su2 * (p : ℝ) ^ D_su2 := by
      have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ D_su2 := one_le_pow₀ (by norm_num)
      have h2d : (1 : ℝ) ≤ ((2 : ℝ) ^ q) ^ D_su2 := one_le_pow₀ h2q1
      have hpd : (1 : ℝ) ≤ (p : ℝ) ^ D_su2 := one_le_pow₀ hp1
      have ha : (1 : ℝ) ≤ (C_su2 : ℝ) * (9 : ℝ) ^ D_su2 := by nlinarith only [hC1, h9]
      have hb : (1 : ℝ) ≤ ((2 : ℝ) ^ q) ^ D_su2 * (p : ℝ) ^ D_su2 := by nlinarith only [h2d, hpd]
      nlinarith only [ha, hb]
    have hterm := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (C_su2 : ℝ))
    linarith only [hterm, hge1]
  have hp_mono : (p : ℝ) ^ D_su2 ≤ (p : ℝ) ^ (4 + D_su2) :=
    pow_le_pow_right₀ hp1 (by omega)
  have hcast : ((10 * 12 ^ q * (C_su2 * (p + 4 * q + 4) ^ D_su2 + 1) : ℕ) : ℝ) =
      10 * (12 : ℝ) ^ q * ((C_su2 : ℝ) * (((p + 4 * q + 4 : ℕ) : ℝ)) ^ D_su2 + 1) := by
    push_cast; ring
  rw [hcast]
  calc 10 * (12 : ℝ) ^ q * ((C_su2 : ℝ) * (((p + 4 * q + 4 : ℕ) : ℝ)) ^ D_su2 + 1)
      ≤ 10 * ((2 : ℝ) ^ q) ^ 4 * (2 * (C_su2 : ℝ) * (9 : ℝ) ^ D_su2 * ((2 : ℝ) ^ q) ^ D_su2 * (p : ℝ) ^ D_su2) := by
        gcongr
    _ = (20 * (C_su2 : ℝ) * (9 : ℝ) ^ D_su2) * (((2 : ℝ) ^ q) ^ (4 + D_su2)) * (p : ℝ) ^ D_su2 := by
        rw [pow_add]; ring
    _ ≤ ((20 * (C_su2 : ℝ) * (9 : ℝ) ^ D_su2) + 16) * (((2 : ℝ) ^ q) ^ (4 + D_su2)) * (p : ℝ) ^ (4 + D_su2) := by
        have h1 : (20 * (C_su2 : ℝ) * (9 : ℝ) ^ D_su2) ≤ (20 * (C_su2 : ℝ) * (9 : ℝ) ^ D_su2) + 16 := by linarith
        gcongr

/-- **Multi-qubit ancilla-free Solovay–Kitaev constructor (`solovayKitaevOfSU2`):**
    Given ANY single-qubit `U(2)` synthesis theorem (`w.length ≤ C_su2 * p ^ D_su2` with
    `1 ≤ C_su2`, `1 ≤ D_su2`), builds a complete `SolovayKitaevSpec` covering ALL `q ≥ 0`
    and `p ≥ 1`, with zero extra ancillas and `gateCount q p ≤ bitOps q p`. -/
def solovayKitaevOfSU2 (C_su2 D_su2 : ℕ) (hC : 1 ≤ C_su2) (hD : 1 ≤ D_su2)
    (h_su2 : ∀ (U : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ),
      U ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ →
      ∀ p : ℕ, 1 ≤ p →
      ∃ (w : List (CliffordTGate 1)) (φ : ℝ),
        w.length ≤ C_su2 * p ^ D_su2 ∧
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - U‖ ≤ (2 : ℝ) ^ (-(p : ℝ))) :
    SolovayKitaevSpec where
  polyDeg := 4 + D_su2
  constC := (20 * (C_su2 : ℝ) * (9 : ℝ) ^ D_su2) + 16
  constC_pos := by positivity
  gateCount := fun q p => 10 * 12 ^ q * (C_su2 * (p + 4 * q + 4) ^ D_su2 + 1)
  gateCount_poly := fun q p hp => sk_gateCount_poly_bound C_su2 D_su2 hC q p hp
  entryBits := fun q p => p + 2 * q + 4
  entryBits_linear := fun q p hp => by
    have hq_le : (q : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
    have h2q1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h2pow : (2 : ℝ) ^ q ≤ ((2 : ℝ) ^ q) ^ (4 + D_su2) :=
      le_self_pow₀ h2q1 (by omega)
    have h1 : ((p + 2 * q + 4 : ℕ) : ℝ) ≤ 7 * (2 : ℝ) ^ q * (p : ℝ) := by
      push_cast
      have ha : (q : ℝ) ≤ (2 : ℝ) ^ q * (p : ℝ) := by nlinarith only [hq_le, hp1]
      have hb : (1 : ℝ) ≤ (2 : ℝ) ^ q * (p : ℝ) := by nlinarith only [h2q1, hp1]
      have hc : (p : ℝ) ≤ (2 : ℝ) ^ q * (p : ℝ) := by nlinarith only [h2q1, hp1]
      linarith only [ha, hb, hc]
    have hconst : (7 : ℝ) ≤ (20 * (C_su2 : ℝ) * (9 : ℝ) ^ D_su2) + 16 := by
      have : (0 : ℝ) ≤ 20 * (C_su2 : ℝ) * (9 : ℝ) ^ D_su2 := by positivity
      linarith only [this]
    calc ((p + 2 * q + 4 : ℕ) : ℝ) ≤ 7 * (2 : ℝ) ^ q * (p : ℝ) := h1
      _ ≤ ((20 * (C_su2 : ℝ) * (9 : ℝ) ^ D_su2) + 16) * ((2 : ℝ) ^ q) ^ (4 + D_su2) * (p : ℝ) := by
          gcongr
  bitOps := fun q p => 10 * 12 ^ q * (C_su2 * (p + 4 * q + 4) ^ D_su2 + 1)
  bitOps_poly := fun q p hp => sk_gateCount_poly_bound C_su2 D_su2 hC q p hp
  synth_approx := fun q p U _U_hat hU hp _hhat => by
    by_cases hq0 : q = 0
    · subst hq0
      let d0 : Fin 0 → Qubit := Fin.elim0
      have hU_entry : ‖U d0 d0‖ = 1 := by
        have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
        have h1 : (Uᴴ * U) d0 d0 = 1 := by rw [hU', Matrix.one_apply_eq]
        rw [Matrix.mul_apply, Finset.sum_eq_single d0] at h1
        · rw [Matrix.conjTranspose_apply] at h1
          have hre := congrArg Complex.re h1
          rw [star_mul_self_re, Complex.one_re] at hre
          nlinarith only [hre, norm_nonneg (U d0 d0)]
        · intro x _ hx; exact False.elim (hx (Subsingleton.elim x d0))
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      let φ : ℝ := Complex.arg (U d0 d0)
      refine ⟨[], φ, Nat.zero_le _, ?_⟩
      have hmat : Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord ([] : List (CliffordTGate 0)) = U := by
        ext x y
        have hx : x = d0 := Subsingleton.elim x d0
        have hy : y = d0 := Subsingleton.elim y d0
        subst hx; subst hy
        simp only [evalCliffordTWord, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
        have harg := Complex.norm_mul_exp_arg_mul_I (U d0 d0)
        rw [hU_entry, Complex.ofReal_one, one_mul, mul_comm] at harg
        exact harg
      rw [hmat, sub_self, norm_zero]
      exact Real.rpow_nonneg (by norm_num) _
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      obtain ⟨w_elem, hw_len, hw_eq⟩ := unitary_elemWord_decomp hq1 U hU
      let p_gate : ℕ := p + 4 * q + 4
      have hpg1 : 1 ≤ p_gate := by omega
      obtain ⟨w_ct, φ, hct_len, hct_err⟩ := compile_elemWord_cliffordT C_su2 D_su2 h_su2 p_gate hpg1 w_elem
      refine ⟨w_ct, φ, hct_len.trans (Nat.mul_le_mul_right _ hw_len), ?_⟩
      rw [← hw_eq]
      refine hct_err.trans ?_
      have hw_r : (w_elem.length : ℝ) ≤ 10 * (12 : ℝ) ^ q := by exact_mod_cast hw_len
      have h12_16 : (12 : ℝ) ^ q ≤ (16 : ℝ) ^ q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
      have h16_eq : (16 : ℝ) ^ q = (2 : ℝ) ^ (4 * q) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_mul]
      have hsplit : (2 : ℝ) ^ (-(p_gate : ℝ)) = (2 : ℝ) ^ (-(p : ℝ)) * ((2 : ℝ) ^ (4 * q + 4))⁻¹ := by
        have h1 : -(p_gate : ℝ) = -(p : ℝ) + -((4 * q + 4 : ℕ) : ℝ) := by
          dsimp only [p_gate]; push_cast; ring
        rw [h1, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [hsplit]
      have hle_one : (w_elem.length : ℝ) * ((2 : ℝ) ^ (4 * q + 4))⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (by positivity)]
        calc (w_elem.length : ℝ) ≤ 10 * (12 : ℝ) ^ q := hw_r
          _ ≤ 10 * (16 : ℝ) ^ q := mul_le_mul_of_nonneg_left h12_16 (by norm_num)
          _ = 10 * (2 : ℝ) ^ (4 * q) := by rw [h16_eq]
          _ ≤ 16 * (2 : ℝ) ^ (4 * q) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 1 * (2 : ℝ) ^ (4 * q + 4) := by rw [pow_add]; norm_num; ring
      calc (w_elem.length : ℝ) * ((2 : ℝ) ^ (-(p : ℝ)) * ((2 : ℝ) ^ (4 * q + 4))⁻¹)
          = ((w_elem.length : ℝ) * ((2 : ℝ) ^ (4 * q + 4))⁻¹) * (2 : ℝ) ^ (-(p : ℝ)) := by ring
        _ ≤ 1 * (2 : ℝ) ^ (-(p : ℝ)) :=
            mul_le_mul_of_nonneg_right hle_one (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (-(p : ℝ)) := one_mul _

lemma solovayKitaevOfSU2_gateCount_le_bitOps (C_su2 D_su2 : ℕ) (hC : 1 ≤ C_su2) (hD : 1 ≤ D_su2)
    (h_su2 : ∀ (U : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ),
      U ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ →
      ∀ p : ℕ, 1 ≤ p →
      ∃ (w : List (CliffordTGate 1)) (φ : ℝ),
        w.length ≤ C_su2 * p ^ D_su2 ∧
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - U‖ ≤ (2 : ℝ) ^ (-(p : ℝ)))
    (q p : ℕ) :
    (solovayKitaevOfSU2 C_su2 D_su2 hC hD h_su2).gateCount q p ≤
      (solovayKitaevOfSU2 C_su2 D_su2 hC hD h_su2).bitOps q p :=
  le_rfl

/-- **Unconditional multi-qubit ancilla-free Solovay–Kitaev theorem (`[vMW12, Thm. 4.3]`):**
    Instantiates `SolovayKitaevSpec` for ALL `q ≥ 0` and `p ≥ 1` from the scratch single-qubit
    Dawson–Nielsen theorem `sk_su2_synth` in `WUP.Foundations.SolovayKitaevSU2`, with ZERO extra
    ancillas and ZERO external axioms. -/
def solovayKitaevInstance : SolovayKitaevSpec :=
  solovayKitaevOfSU2 skSU2Const 4 skSU2Const_pos (by omega) sk_su2_synth

lemma solovayKitaevInstance_gateCount_le_bitOps (q p : ℕ) :
    solovayKitaevInstance.gateCount q p ≤ solovayKitaevInstance.bitOps q p :=
  solovayKitaevOfSU2_gateCount_le_bitOps skSU2Const 4 skSU2Const_pos (by omega) sk_su2_synth q p

end MultiQubitCompilation

end WUP.Foundations

end
