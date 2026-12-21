import WUP.InfoGain.Core

/-!
# Information Gain & Lemma D.2 (WUP.InfoGain)

Re-exports WUP.InfoGain.Core (Sections 1–4 and Subsections 5.1–5.3: prop_reuse,
affine_path_unified_bound, circular_rotation_schedule, uniform_interval_noise_coupling,

n_spin_subgaussian_mgf, adjoint_pair_normal_eq, two_kernels_pgm_identity,
controlled_entropy_deriv) and completes Subsections 5.4–5.5:
- 
record_h_derivative_immsse, 
record_h_bridge_bound (sec_information.tex:372–409),
- lem_gain_quad_form, lem_gain_information_rademacher, lem_gain_holevo_bound,
  lem_gain_entropy_prediction, lem_gain_target_update_discrete,
  lem_gain_target_update_uniform, and master lem_gain (sec_information.tex:155–184, 393–463).
-/

noncomputable section

namespace WUP.InfoGain

open BigOperators Matrix Finset
open WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

section LemGainCore

/-! ### Subsection 5.4: Record Channel Derivative & `record_h_derivative_immsse` (`sec_information.tex:372–409`) -/

/-- Binary sign strings `χ ∈ {±1}^k` represented as `Fin k → Bool`. -/
abbrev SignVec (k : ℕ) := Fin k → Bool

/-- Sign value `±1` for a Boolean bit. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

lemma signVal_sq (b : Bool) : (signVal b) ^ 2 = 1 := by
  cases b <;> norm_num [signVal]

/-- Coordinate `χ_a ∈ {±1}` of a binary sign vector `χ`. -/
def signCoord {k : ℕ} (a : Fin k) (s : SignVec k) : ℝ := signVal (s a)

lemma signCoord_sq {k : ℕ} (a : Fin k) (s : SignVec k) : (signCoord a s) ^ 2 = 1 :=
  signVal_sq (s a)

/-- Uniform prior over `SignVec k`. -/
noncomputable def uniformSigns (k : ℕ) : ProbDistribution (SignVec k) :=
  ProbDistribution.mk' (fun _ => ((2 : ℝ) ^ k)⁻¹) (fun _ => by positivity) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity))

private lemma kronecker_sub_left {m n p q : Type}
    (A B : Matrix m n ℂ) (C : Matrix p q ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext i j; simp [Matrix.kroneckerMap_apply, sub_mul]

private lemma kronecker_neg_left {m n p q : Type}
    (A : Matrix m n ℂ) (C : Matrix p q ℂ) :
    (-A) ⊗ₖ C = -(A ⊗ₖ C) := by
  ext i j; simp [Matrix.kroneckerMap_apply]

private lemma kronecker_sum_left {ι m n p q : Type}
    (s : Finset ι) (A : ι → Matrix m n ℂ) (C : Matrix p q ℂ) :
    (∑ a ∈ s, A a) ⊗ₖ C = ∑ a ∈ s, (A a ⊗ₖ C) := by
  ext i j; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Record-channel amplitudes `c(h) = √((1 + e^{-2h}) / 2)` and `d(h) = √((1 - e^{-2h}) / 2)`
    extended continuously to `h ≤ 0` via `max h 0`. -/
noncomputable def recC (h : ℝ) : ℝ := Real.sqrt ((1 + Real.exp (-2 * max h 0)) / 2)
noncomputable def recD (h : ℝ) : ℝ := Real.sqrt ((1 - Real.exp (-2 * max h 0)) / 2)

lemma recC_pos (h : ℝ) : 0 < recC h := by
  unfold recC
  exact Real.sqrt_pos.mpr (by positivity)

lemma recD_pos {h : ℝ} (hh : 0 < h) : 0 < recD h := by
  unfold recD
  rw [max_eq_left hh.le]
  have hexp : Real.exp (-2 * h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact Real.sqrt_pos.mpr (by linarith)

lemma recC_sq (h : ℝ) : (recC h) ^ 2 = (1 + Real.exp (-2 * max h 0)) / 2 :=
  Real.sq_sqrt (by positivity)

lemma recD_sq (h : ℝ) : (recD h) ^ 2 = (1 - Real.exp (-2 * max h 0)) / 2 := by
  unfold recD
  have hle : Real.exp (-2 * max h 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [le_max_right h 0])
  exact Real.sq_sqrt (by linarith)

lemma recC_sq_add_recD_sq (h : ℝ) : (recC h) ^ 2 + (recD h) ^ 2 = 1 := by
  rw [recC_sq, recD_sq]; ring

lemma recC_sq_sub_recD_sq {h : ℝ} (hh : 0 ≤ h) : (recC h) ^ 2 - (recD h) ^ 2 = Real.exp (-2 * h) := by
  rw [recC_sq, recD_sq, max_eq_left hh]; ring

lemma two_mul_recC_mul_recD {h : ℝ} (hh : 0 ≤ h) :
    2 * recC h * recD h = Real.sqrt (1 - Real.exp (-4 * h)) := by
  have hc_nn : 0 ≤ recC h := (recC_pos h).le
  have hd_nn : 0 ≤ recD h := Real.sqrt_nonneg _
  have hsq : (2 * recC h * recD h) ^ 2 = 1 - Real.exp (-4 * h) := by
    have h1 : (2 * recC h * recD h) ^ 2 = 4 * (recC h) ^ 2 * (recD h) ^ 2 := by ring
    rw [h1, recC_sq, recD_sq, max_eq_left hh]
    have hexp : Real.exp (-2 * h) * Real.exp (-2 * h) = Real.exp (-4 * h) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [hexp]
  rw [← hsq, Real.sqrt_sq (by positivity)]

lemma continuous_recC : Continuous recC :=
  Real.continuous_sqrt.comp
    ((continuous_const.add (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const)))).div_const 2)

lemma continuous_recD : Continuous recD :=
  Real.continuous_sqrt.comp
    ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const)))).div_const 2)

lemma hasDerivAt_recC {h₀ : ℝ} (hh₀ : 0 < h₀) :
    HasDerivAt recC (-Real.exp (-2 * h₀) / (2 * recC h₀)) h₀ := by
  have hev : recC =ᶠ[nhds h₀] fun h => Real.sqrt ((1 + Real.exp (-2 * h)) / 2) := by
    filter_upwards [Ioi_mem_nhds hh₀] with h hh
    simp only [recC, max_eq_left (le_of_lt (Set.mem_Ioi.mp hh))]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hlin : HasDerivAt (fun h : ℝ => -2 * h) (-2) h₀ := by
    simpa using (hasDerivAt_id h₀).const_mul (-2 : ℝ)
  have hexp : HasDerivAt (fun h : ℝ => Real.exp (-2 * h)) (Real.exp (-2 * h₀) * (-2)) h₀ :=
    hlin.exp
  have hnum : HasDerivAt (fun h : ℝ => (1 + Real.exp (-2 * h)) / 2)
      ((Real.exp (-2 * h₀) * (-2)) / 2) h₀ :=
    (hexp.const_add 1).div_const 2
  have hpos : (1 + Real.exp (-2 * h₀)) / 2 ≠ 0 := by positivity
  have hsq := hnum.sqrt hpos
  refine hsq.congr_deriv ?_
  have hrc : Real.sqrt ((1 + Real.exp (-2 * h₀)) / 2) = recC h₀ := by
    simp only [recC, max_eq_left hh₀.le]
  rw [hrc]
  field_simp [(recC_pos h₀).ne']

lemma hasDerivAt_recD {h₀ : ℝ} (hh₀ : 0 < h₀) :
    HasDerivAt recD (Real.exp (-2 * h₀) / (2 * recD h₀)) h₀ := by
  have hev : recD =ᶠ[nhds h₀] fun h => Real.sqrt ((1 - Real.exp (-2 * h)) / 2) := by
    filter_upwards [Ioi_mem_nhds hh₀] with h hh
    simp only [recD, max_eq_left (le_of_lt (Set.mem_Ioi.mp hh))]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hlin : HasDerivAt (fun h : ℝ => -2 * h) (-2) h₀ := by
    simpa using (hasDerivAt_id h₀).const_mul (-2 : ℝ)
  have hexp : HasDerivAt (fun h : ℝ => Real.exp (-2 * h)) (Real.exp (-2 * h₀) * (-2)) h₀ :=
    hlin.exp
  have hnum : HasDerivAt (fun h : ℝ => (1 - Real.exp (-2 * h)) / 2)
      ((-(Real.exp (-2 * h₀) * (-2))) / 2) h₀ :=
    (hexp.const_sub 1).div_const 2
  have hexp_lt : Real.exp (-2 * h₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : (1 - Real.exp (-2 * h₀)) / 2 ≠ 0 := by linarith
  have hsq := hnum.sqrt hpos
  refine hsq.congr_deriv ?_
  have hrd : Real.sqrt ((1 - Real.exp (-2 * h₀)) / 2) = recD h₀ := by
    simp only [recD, max_eq_left hh₀.le]
  rw [hrd]
  field_simp [(recD_pos hh₀).ne']

/-- Single-qubit record pure state `|ψ_{h, b}⟩ = (c(h), b · d(h))ᵀ`. -/
noncomputable def recKet1 (h : ℝ) (b : Bool) : Ket Qubit where
  vec := fun q => if q = 0 then (recC h : ℂ) else ((signVal b * recD h : ℝ) : ℂ)
  normalized' := by
    simp only [Fin.sum_univ_two, ↓reduceIte, show (1 : Qubit) ≠ 0 by decide,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, signVal_sq, one_mul]
    exact recC_sq_add_recD_sq h

/-- `k`-qubit product record pure state `|ψ_h(χ)⟩ = ⊗_{a < k} |ψ_{h, χ_a}⟩`. -/
noncomputable def recKetN (k : ℕ) (h : ℝ) (s : SignVec k) : Ket (QubitVec k) where
  vec := fun x => ∏ a : Fin k, (recKet1 h (s a)).vec (x a)
  normalized' := by
    have hnorm : ∀ x : QubitVec k, ‖∏ a : Fin k, (recKet1 h (s a)).vec (x a)‖ ^ 2 =
        ∏ a : Fin k, ‖(recKet1 h (s a)).vec (x a)‖ ^ 2 := by
      intro x
      rw [Finset.prod_pow]
      congr 1
      exact Complex.norm_prod _ _
    simp_rw [hnorm]
    have hps := Fintype.prod_sum (fun a : Fin k => fun q : Qubit => ‖(recKet1 h (s a)).vec q‖ ^ 2)
    rw [← hps]
    exact Finset.prod_eq_one fun a _ => (recKet1 h (s a)).normalized'

/-- `k`-qubit record mixed state `σ_h(χ) = |ψ_h(χ)⟩⟨ψ_h(χ)|`. -/
noncomputable def recState (k : ℕ) (h : ℝ) (s : SignVec k) : MState (QubitVec k) :=
  MState.pure (recKetN k h s)

lemma continuous_recState_mat (k : ℕ) (s : SignVec k) :
    Continuous (fun h : ℝ => (recState k h s).m) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  have h1 : ∀ a : Fin k, Continuous (fun h : ℝ => (recKet1 h (s a)).vec (x a)) := by
    intro a
    unfold recKet1
    dsimp only
    split_ifs
    · exact Complex.continuous_ofReal.comp continuous_recC
    · exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_recD)
  have h2 : ∀ a : Fin k, Continuous (fun h : ℝ => (recKet1 h (s a)).vec (y a)) := by
    intro a
    unfold recKet1
    dsimp only
    split_ifs
    · exact Complex.continuous_ofReal.comp continuous_recC
    · exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_recD)
  have hx : Continuous (fun h : ℝ => (recKetN k h s).vec x) :=
    continuous_finsetProd Finset.univ fun a _ => h1 a
  have hy : Continuous (fun h : ℝ => (recKetN k h s).vec y) :=
    continuous_finsetProd Finset.univ fun a _ => h2 a
  change Continuous (fun h : ℝ => (recKetN k h s).vec x * star ((recKetN k h s).vec y))
  exact hx.mul (Complex.continuous_conj.comp hy)

/-- Single-qubit `h`-congruence diagonal matrix `diag(c(h)/c(h₀), d(h)/d(h₀))`. -/
noncomputable def recDiag1 (h h₀ : ℝ) : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal fun q =>
    if q = 0 then ((recC h / recC h₀ : ℝ) : ℂ) else ((recD h / recD h₀ : ℝ) : ℂ)

/-- Derivative of `recDiag1 · h₀` at `h₀ > 0`. -/
noncomputable def recDiag1' (h₀ : ℝ) : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal fun q =>
    if q = 0 then ((-Real.exp (-2 * h₀) / (2 * (recC h₀) ^ 2) : ℝ) : ℂ)
    else ((Real.exp (-2 * h₀) / (2 * (recD h₀) ^ 2) : ℝ) : ℂ)

/-- `k`-qubit `s`-independent `h`-congruence matrix `G_rec(h; h₀)`. -/
noncomputable def recDiagN (k : ℕ) (h h₀ : ℝ) : Matrix (QubitVec k) (QubitVec k) ℂ :=
  Matrix.diagonal fun x => ∏ a : Fin k, recDiag1 h h₀ (x a) (x a)

/-- Single-qubit operator embedded on site `a : Fin k` of `QubitVec k`. -/
def siteOp {k : ℕ} (a : Fin k) (A : Matrix Qubit Qubit ℂ) : Matrix (QubitVec k) (QubitVec k) ℂ :=
  Matrix.of fun x y => if (∀ b : Fin k, b ≠ a → x b = y b) then A (x a) (y a) else 0

/-- Derivative of `recDiagN k · h₀` at `h₀ > 0`. -/
noncomputable def recDiagN' (k : ℕ) (h₀ : ℝ) : Matrix (QubitVec k) (QubitVec k) ℂ :=
  ∑ a : Fin k, siteOp a (recDiag1' h₀)

/-- Single-qubit ladder predictor `L₁(h₀) = [[0, c/d], [d/c, 0]]` (`sec_information.tex:380`). -/
noncomputable def recL1 (h₀ : ℝ) : Matrix Qubit Qubit ℂ :=
  !![0, ((recC h₀ / recD h₀ : ℝ) : ℂ); ((recD h₀ / recC h₀ : ℝ) : ℂ), 0]

/-- Single-qubit skew-Hermitian record generator `K₁(h₀) = (1/2) (L₁ᴴ - L₁)`. -/
noncomputable def recK1 (h₀ : ℝ) : Matrix Qubit Qubit ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ((recL1 h₀)ᴴ - recL1 h₀)

lemma siteOp_conjTranspose {k : ℕ} (a : Fin k) (A : Matrix Qubit Qubit ℂ) :
    (siteOp a A)ᴴ = siteOp a Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, siteOp, Matrix.of_apply]
  have hiff : (∀ b : Fin k, b ≠ a → y b = x b) ↔ (∀ b : Fin k, b ≠ a → x b = y b) :=
    ⟨fun h b hb => (h b hb).symm, fun h b hb => (h b hb).symm⟩
  by_cases h : ∀ b : Fin k, b ≠ a → x b = y b
  · have h' : ∀ b : Fin k, b ≠ a → y b = x b := hiff.mpr h
    rw [ite_eq_left_iff.mpr fun hc => (hc h').elim, ite_eq_left_iff.mpr fun hc => (hc h).elim]
  · have h' : ¬(∀ b : Fin k, b ≠ a → y b = x b) := fun hc => h (hiff.mp hc)
    rw [ite_eq_right_iff.mpr fun hc => (h' hc).elim, ite_eq_right_iff.mpr fun hc => (h hc).elim,
      star_zero]

lemma recK1_skew (h₀ : ℝ) : (recK1 h₀)ᴴ = -recK1 h₀ := by
  unfold recK1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_ofReal, ← neg_sub, smul_neg]

lemma siteOp_recK1_skew {k : ℕ} (h₀ : ℝ) (a : Fin k) :
    (siteOp a (recK1 h₀))ᴴ = -siteOp a (recK1 h₀) := by
  rw [siteOp_conjTranspose, recK1_skew]
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.neg_apply]
  split_ifs <;> simp

lemma recDiagN_self (k : ℕ) {h₀ : ℝ} (hh₀ : 0 < h₀) : recDiagN k h₀ h₀ = 1 := by
  unfold recDiagN
  ext x y
  by_cases h : x = y
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    refine Finset.prod_eq_one fun a _ => ?_
    unfold recDiag1
    simp only [Matrix.diagonal_apply_eq]
    split_ifs
    · rw [div_self (recC_pos h₀).ne', Complex.ofReal_one]
    · rw [div_self (recD_pos hh₀).ne', Complex.ofReal_one]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

lemma recDiagN_det_ne_zero (k : ℕ) {h h₀ : ℝ} (hh : 0 < h) (hh₀ : 0 < h₀) :
    (recDiagN k h h₀).det ≠ 0 := by
  unfold recDiagN
  rw [Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun x _ => Finset.prod_ne_zero_iff.mpr fun a _ => ?_
  unfold recDiag1
  simp only [Matrix.diagonal_apply_eq]
  split_ifs
  · exact Complex.ofReal_ne_zero.mpr (div_pos (recC_pos h) (recC_pos h₀)).ne'
  · exact Complex.ofReal_ne_zero.mpr (div_pos (recD_pos hh) (recD_pos hh₀)).ne'

lemma continuous_recDiagN (k : ℕ) (h₀ : ℝ) : Continuous (fun h : ℝ => recDiagN k h h₀) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  by_cases hxy : x = y
  · subst hxy
    simp only [recDiagN, Matrix.diagonal_apply_eq]
    refine continuous_finsetProd Finset.univ fun a _ => ?_
    unfold recDiag1
    simp only [Matrix.diagonal_apply_eq]
    split_ifs
    · exact Complex.continuous_ofReal.comp (continuous_recC.div_const _)
    · exact Complex.continuous_ofReal.comp (continuous_recD.div_const _)
  · simp only [recDiagN, Matrix.diagonal_apply_ne _ hxy]
    exact continuous_const

lemma recDiagN_congruence (k : ℕ) {h₀ : ℝ} (hh₀ : 0 < h₀) (h : ℝ) (s : SignVec k) :
    (recState k h s).m = recDiagN k h h₀ * (recState k h₀ s).m * (recDiagN k h h₀)ᴴ := by
  have h1 : ∀ (a : Fin k) (q : Qubit),
      recDiag1 h h₀ q q * (recKet1 h₀ (s a)).vec q = (recKet1 h (s a)).vec q := by
    intro a q
    unfold recDiag1 recKet1
    simp only [Matrix.diagonal_apply_eq]
    split_ifs
    · rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (recC_pos h₀).ne']
    · rw [← Complex.ofReal_mul]
      congr 1
      have hne := (recD_pos hh₀).ne'
      field_simp [hne]
  ext x y
  change (recKetN k h s).vec x * star ((recKetN k h s).vec y) =
    (recDiagN k h h₀ * (recState k h₀ s).m * (recDiagN k h h₀)ᴴ) x y
  unfold recDiagN
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (∏ a : Fin k, (recKet1 h (s a)).vec (x a)) *
      star (∏ a : Fin k, (recKet1 h (s a)).vec (y a)) =
    (∏ a : Fin k, recDiag1 h h₀ (x a) (x a)) *
      ((∏ a : Fin k, (recKet1 h₀ (s a)).vec (x a)) *
        star (∏ a : Fin k, (recKet1 h₀ (s a)).vec (y a))) *
      star (∏ a : Fin k, recDiag1 h h₀ (y a) (y a))
  have hprod_x : (∏ a : Fin k, recDiag1 h h₀ (x a) (x a)) *
      (∏ a : Fin k, (recKet1 h₀ (s a)).vec (x a)) =
      ∏ a : Fin k, (recKet1 h (s a)).vec (x a) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => h1 a (x a)
  have hprod_y : star (∏ a : Fin k, (recKet1 h₀ (s a)).vec (y a)) *
      star (∏ a : Fin k, recDiag1 h h₀ (y a) (y a)) =
      star (∏ a : Fin k, (recKet1 h (s a)).vec (y a)) := by
    rw [← star_mul, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun a _ => h1 a (y a)
  calc (∏ a : Fin k, (recKet1 h (s a)).vec (x a)) *
        star (∏ a : Fin k, (recKet1 h (s a)).vec (y a))
      = ((∏ a : Fin k, recDiag1 h h₀ (x a) (x a)) *
          (∏ a : Fin k, (recKet1 h₀ (s a)).vec (x a))) *
        (star (∏ a : Fin k, (recKet1 h₀ (s a)).vec (y a)) *
          star (∏ a : Fin k, recDiag1 h h₀ (y a) (y a))) := by rw [hprod_x, hprod_y]
    _ = _ := by ring

lemma hasDerivAt_recDiagN (k : ℕ) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    HasDerivAt (fun h => recDiagN k h h₀) (recDiagN' k h₀) h₀ := by
  refine hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun y => ?_
  by_cases hxy : x = y
  · subst hxy
    have hfn : (fun h => recDiagN k h h₀ x x) = fun h => ∏ a : Fin k, recDiag1 h h₀ (x a) (x a) := by
      funext h; simp [recDiagN]
    rw [hfn]
    have hfactor : ∀ a : Fin k,
        HasDerivAt (fun h => recDiag1 h h₀ (x a) (x a)) (recDiag1' h₀ (x a) (x a)) h₀ := by
      intro a
      unfold recDiag1 recDiag1'
      simp only [Matrix.diagonal_apply_eq]
      split_ifs
      · have hd := ((hasDerivAt_recC hh₀).div_const (recC h₀))
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt h₀ hd
        refine hcomp.congr_deriv ?_
        change (((-Real.exp (-2 * h₀) / (2 * recC h₀)) / recC h₀ : ℝ) : ℂ) = _
        congr 1
        have hne := (recC_pos h₀).ne'
        field_simp [hne]
      · have hd := ((hasDerivAt_recD hh₀).div_const (recD h₀))
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt h₀ hd
        refine hcomp.congr_deriv ?_
        change (((Real.exp (-2 * h₀) / (2 * recD h₀)) / recD h₀ : ℝ) : ℂ) = _
        congr 1
        have hne := (recD_pos hh₀).ne'
        field_simp [hne]
    have hprod := HasDerivAt.finsetProd (u := Finset.univ) (f := fun a h => recDiag1 h h₀ (x a) (x a))
      fun a _ => hfactor a
    have hprod_fn : (∏ a : Fin k, fun h => recDiag1 h h₀ (x a) (x a)) =
        fun h => ∏ a : Fin k, recDiag1 h h₀ (x a) (x a) := by
      funext h; exact Finset.prod_apply h Finset.univ _
    rw [hprod_fn] at hprod
    refine hprod.congr_deriv ?_
    have hval1 : ∀ b : Fin k, recDiag1 h₀ h₀ (x b) (x b) = 1 := by
      intro b
      unfold recDiag1
      simp only [Matrix.diagonal_apply_eq]
      split_ifs
      · rw [div_self (recC_pos h₀).ne', Complex.ofReal_one]
      · rw [div_self (recD_pos hh₀).ne', Complex.ofReal_one]
    unfold recDiagN'
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hp1 : ∏ b ∈ Finset.univ.erase a, recDiag1 h₀ h₀ (x b) (x b) = 1 :=
      Finset.prod_eq_one fun b _ => hval1 b
    simp [hp1, siteOp]
  · have hfn : (fun h => recDiagN k h h₀ x y) = fun _ => (0 : ℂ) := by
      funext h; simp [recDiagN, Matrix.diagonal_apply_ne _ hxy]
    have h0 : recDiagN' k h₀ x y = 0 := by
      unfold recDiagN'
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [siteOp, Matrix.of_apply]
      split_ifs with hall
      · have hxa_ne : x a ≠ y a := by
          intro heq
          apply hxy
          funext b
          by_cases hba : b = a
          · subst hba; exact heq
          · exact hall b hba
        simp [recDiag1', Matrix.diagonal_apply_ne _ hxa_ne]
      · rfl
    rw [hfn, h0]
    exact hasDerivAt_const h₀ (0 : ℂ)

lemma recL1_eigen_pure {h₀ : ℝ} (hh₀ : 0 < h₀) (b : Bool) :
    (recL1 h₀ - (signVal b : ℂ) • (1 : Matrix Qubit Qubit ℂ)) *
      (MState.pure (recKet1 h₀ b)).m = 0 := by
  have hc := (recC_pos h₀).ne'
  have hd := (recD_pos hh₀).ne'
  ext i j
  change ∑ q : Qubit, (recL1 h₀ i q - (signVal b : ℂ) * (1 : Matrix Qubit Qubit ℂ) i q) *
      ((recKet1 h₀ b).vec q * star ((recKet1 h₀ b).vec j)) = 0
  rw [Fin.sum_univ_two]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [recL1, recKet1, signVal, Matrix.one_apply] <;>
    field_simp [hc, hd] <;> ring

lemma recDiag1'_comm_pure {h₀ : ℝ} (hh₀ : 0 < h₀) (b : Bool) :
    recDiag1' h₀ * (MState.pure (recKet1 h₀ b)).m +
      (MState.pure (recKet1 h₀ b)).m * (recDiag1' h₀)ᴴ =
    (signVal b : ℂ) • (recK1 h₀ * (MState.pure (recKet1 h₀ b)).m -
      (MState.pure (recKet1 h₀ b)).m * recK1 h₀) := by
  have hc : (recC h₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (recC_pos h₀).ne'
  have hd : (recD h₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (recD_pos hh₀).ne'
  have hsub : (recC h₀) ^ 2 - (recD h₀) ^ 2 = Real.exp (-2 * h₀) := recC_sq_sub_recD_sq hh₀.le
  have hexp_eq : Complex.exp (-(2 * (h₀ : ℂ))) = (recC h₀ : ℂ) ^ 2 - (recD h₀ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      show -(2 * h₀) = -2 * h₀ by ring, ← hsub]
    push_cast; ring
  have hconj_exp : (starRingEnd ℂ) (Complex.exp (-(2 * (h₀ : ℂ)))) = (recC h₀ : ℂ) ^ 2 - (recD h₀ : ℂ) ^ 2 := by
    rw [hexp_eq, map_sub, map_pow, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
  have hpure_m : ∀ (q₁ q₂ : Qubit),
      (MState.pure (recKet1 h₀ b)).m q₁ q₂ = (recKet1 h₀ b).vec q₁ * star ((recKet1 h₀ b).vec q₂) :=
    fun _ _ => rfl
  have hK1 : recK1 h₀ = !![0, (((recD h₀ / recC h₀ - recC h₀ / recD h₀) / 2 : ℝ) : ℂ);
      (((recC h₀ / recD h₀ - recD h₀ / recC h₀) / 2 : ℝ) : ℂ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [recK1, recL1, Matrix.conjTranspose_apply] <;> ring
  rw [hK1]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, smul_eq_mul, hpure_m]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [recDiag1', recKet1, signVal] <;>
    simp only [hexp_eq, map_sub, map_pow, Complex.conj_ofReal] <;>
    field_simp [hc, hd] <;> ring

/-- Action of a single-site operator `siteOp a A` on a product pure state `recState k h s`
    factors out the remaining `k - 1` qubits. -/
private lemma siteOp_mul_recState {k : ℕ} (h : ℝ) (s : SignVec k) (a : Fin k)
    (A : Matrix Qubit Qubit ℂ) (x y : QubitVec k) :
    (siteOp a A * (recState k h s).m) x y =
      (∏ b ∈ Finset.univ.erase a, (recKet1 h (s b)).vec (x b) * star ((recKet1 h (s b)).vec (y b))) *
        (A * (MState.pure (recKet1 h (s a))).m) (x a) (y a) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ z : QubitVec k,
      siteOp a A x z * (recState k h s).m z y =
        if (∀ b : Fin k, b ≠ a → x b = z b) then
          A (x a) (z a) * ((∏ b ∈ Finset.univ.erase a,
            (recKet1 h (s b)).vec (x b) * star ((recKet1 h (s b)).vec (y b))) *
            ((recKet1 h (s a)).vec (z a) * star ((recKet1 h (s a)).vec (y a))))
        else 0 := by
    intro z
    simp only [siteOp, Matrix.of_apply]
    split_ifs with hz
    · congr 1
      change (∏ b : Fin k, (recKet1 h (s b)).vec (z b)) *
          star (∏ b : Fin k, (recKet1 h (s b)).vec (y b)) = _
      simp_rw [Complex.star_def]
      rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      have hrest : ∏ b ∈ Finset.univ.erase a,
            (recKet1 h (s b)).vec (z b) * (starRingEnd ℂ) ((recKet1 h (s b)).vec (y b)) =
          ∏ b ∈ Finset.univ.erase a,
            (recKet1 h (s b)).vec (x b) * (starRingEnd ℂ) ((recKet1 h (s b)).vec (y b)) := by
        refine Finset.prod_congr rfl fun b hb => ?_
        rw [hz b (Finset.ne_of_mem_erase hb)]
      rw [hrest]; ring
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  -- Sum over z agreeing with x off a equals sum over q : Qubit via Function.update x a q
  have hbij : ∑ z ∈ Finset.univ.filter (fun z : QubitVec k => ∀ b : Fin k, b ≠ a → x b = z b),
        A (x a) (z a) * ((∏ b ∈ Finset.univ.erase a,
          (recKet1 h (s b)).vec (x b) * star ((recKet1 h (s b)).vec (y b))) *
          ((recKet1 h (s a)).vec (z a) * star ((recKet1 h (s a)).vec (y a)))) =
      ∑ q : Qubit,
        A (x a) q * ((∏ b ∈ Finset.univ.erase a,
          (recKet1 h (s b)).vec (x b) * star ((recKet1 h (s b)).vec (y b))) *
          ((recKet1 h (s a)).vec q * star ((recKet1 h (s a)).vec (y a)))) := by
    symm
    refine Finset.sum_bij (fun q _ => Function.update x a q) ?_ ?_ ?_ ?_
    · intro q _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩
      rw [Function.update_of_ne hb]
    · intro q₁ _ q₂ _ heq
      have h1 := congrFun heq a
      simpa using h1
    · intro z hz
      refine ⟨z a, Finset.mem_univ _, ?_⟩
      funext b
      by_cases hba : b = a
      · subst hba; simp
      · rw [Function.update_of_ne hba, (Finset.mem_filter.mp hz).2 b hba]
    · intro q _; simp
  rw [hbij]
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change _ = (∏ b ∈ Finset.univ.erase a, (recKet1 h (s b)).vec (x b) * star ((recKet1 h (s b)).vec (y b))) *
    (A (x a) q * ((recKet1 h (s a)).vec q * star ((recKet1 h (s a)).vec (y a))))
  ring

private lemma recState_mul_siteOp {k : ℕ} (h : ℝ) (s : SignVec k) (a : Fin k)
    (A : Matrix Qubit Qubit ℂ) (x y : QubitVec k) :
    ((recState k h s).m * siteOp a A) x y =
      (∏ b ∈ Finset.univ.erase a, (recKet1 h (s b)).vec (x b) * star ((recKet1 h (s b)).vec (y b))) *
        ((MState.pure (recKet1 h (s a))).m * A) (x a) (y a) := by
  have h1 := congrArg star (siteOp_mul_recState h s a Aᴴ y x)
  have hρH : (recState k h s).mᴴ = (recState k h s).m := (recState k h s).M.H
  have h1H : (MState.pure (recKet1 h (s a))).mᴴ = (MState.pure (recKet1 h (s a))).m :=
    (MState.pure (recKet1 h (s a))).M.H
  have hL : star ((siteOp a Aᴴ * (recState k h s).m) y x) = ((recState k h s).m * siteOp a A) x y := by
    rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, hρH,
      siteOp_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hR' : star ((Aᴴ * (MState.pure (recKet1 h (s a))).m) (y a) (x a)) =
      ((MState.pure (recKet1 h (s a))).m * A) (x a) (y a) := by
    rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, h1H, Matrix.conjTranspose_conjTranspose]
  have hprod : star (∏ b ∈ Finset.univ.erase a,
      (recKet1 h (s b)).vec (y b) * star ((recKet1 h (s b)).vec (x b))) =
      ∏ b ∈ Finset.univ.erase a,
      (recKet1 h (s b)).vec (x b) * star ((recKet1 h (s b)).vec (y b)) := by
    simp_rw [Complex.star_def]
    rw [map_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [hL, star_mul, hprod, hR'] at h1
  rw [mul_comm] at h1
  exact h1

lemma siteOp_recL1_eigen {k : ℕ} {h₀ : ℝ} (hh₀ : 0 < h₀) (s : SignVec k) (a : Fin k) :
    (siteOp a (recL1 h₀) - (signCoord a s : ℂ) • (1 : Matrix (QubitVec k) (QubitVec k) ℂ)) *
      (recState k h₀ s).m = 0 := by
  have h1 : siteOp a (1 : Matrix Qubit Qubit ℂ) = 1 := by
    ext x y
    simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · split_ifs with hall hxa
      · exfalso; apply h; funext b
        by_cases hba : b = a
        · subst hba; exact hxa
        · exact hall b hba
      · rfl
      · rfl
  have hlin : siteOp a (recL1 h₀) - (signCoord a s : ℂ) • (1 : Matrix (QubitVec k) (QubitVec k) ℂ) =
      siteOp a (recL1 h₀ - (signVal (s a) : ℂ) • (1 : Matrix Qubit Qubit ℂ)) := by
    rw [← h1]
    ext x y
    simp only [siteOp, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, signCoord, smul_eq_mul]
    split_ifs <;> simp
  rw [hlin]
  ext x y
  rw [siteOp_mul_recState, recL1_eigen_pure hh₀ (s a), Matrix.zero_apply, mul_zero, Matrix.zero_apply]

lemma recDiagN'_comm {k : ℕ} {h₀ : ℝ} (hh₀ : 0 < h₀) (s : SignVec k) :
    recDiagN' k h₀ * (recState k h₀ s).m + (recState k h₀ s).m * (recDiagN' k h₀)ᴴ =
      ∑ a : Fin k, (signCoord a s : ℂ) •
        (siteOp a (recK1 h₀) * (recState k h₀ s).m - (recState k h₀ s).m * siteOp a (recK1 h₀)) := by
  unfold recDiagN'
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [siteOp_conjTranspose]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    siteOp_mul_recState, recState_mul_siteOp]
  have h1 := congrFun₂ (recDiag1'_comm_pure hh₀ (s a)) (x a) (y a)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at h1
  rw [← mul_add, h1]
  unfold signCoord; ring

/-- Von Neumann entropy additivity on tensor product states `Sᵥₙ (ρ₁ ⊗ᴹ ρ₂) = Sᵥₙ ρ₁ + Sᵥₙ ρ₂`. -/
lemma Sᵥₙ_prod {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (ρ₁ : MState d₁) (ρ₂ : MState d₂) :
    Sᵥₙ (ρ₁ ⊗ᴹ ρ₂) = Sᵥₙ ρ₁ + Sᵥₙ ρ₂ := by
  let U₁ : Matrix d₁ d₁ ℂ := ρ₁.M.H.eigenvectorUnitary.val
  let U₂ : Matrix d₂ d₂ ℂ := ρ₂.M.H.eigenvectorUnitary.val
  let q₁ : d₁ → ℝ := ρ₁.M.H.eigenvalues
  let q₂ : d₂ → ℝ := ρ₂.M.H.eigenvalues
  have hU₁ : U₁ᴴ * U₁ = 1 := (Matrix.mem_unitaryGroup_iff' (A := U₁)).mp ρ₁.M.H.eigenvectorUnitary.2
  have hU₁' : U₁ * U₁ᴴ = 1 := (Matrix.mem_unitaryGroup_iff (A := U₁)).mp ρ₁.M.H.eigenvectorUnitary.2
  have hU₂ : U₂ᴴ * U₂ = 1 := (Matrix.mem_unitaryGroup_iff' (A := U₂)).mp ρ₂.M.H.eigenvectorUnitary.2
  have hU₂' : U₂ * U₂ᴴ = 1 := (Matrix.mem_unitaryGroup_iff (A := U₂)).mp ρ₂.M.H.eigenvectorUnitary.2
  have hU_mem : (U₁ᴴ ⊗ₖ U₂ᴴ) ∈ Matrix.unitaryGroup (d₁ × d₂) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, hU₁, hU₂,
      Matrix.one_kronecker_one]
  let U : Matrix.unitaryGroup (d₁ × d₂) ℂ := ⟨U₁ᴴ ⊗ₖ U₂ᴴ, hU_mem⟩
  have hspec₁ : U₁ᴴ * ρ₁.m * U₁ = Matrix.diagonal (fun i => (q₁ i : ℂ)) := by
    have hs : ρ₁.m = U₁ * Matrix.diagonal (fun i => (q₁ i : ℂ)) * U₁ᴴ := by
      simpa [U₁, q₁, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        ρ₁.M.H.spectral_theorem
    rw [hs]
    calc U₁ᴴ * (U₁ * Matrix.diagonal (fun i => (q₁ i : ℂ)) * U₁ᴴ) * U₁
        = (U₁ᴴ * U₁) * Matrix.diagonal (fun i => (q₁ i : ℂ)) * (U₁ᴴ * U₁) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (q₁ i : ℂ)) := by rw [hU₁, Matrix.one_mul, Matrix.mul_one]
  have hspec₂ : U₂ᴴ * ρ₂.m * U₂ = Matrix.diagonal (fun j => (q₂ j : ℂ)) := by
    have hs : ρ₂.m = U₂ * Matrix.diagonal (fun j => (q₂ j : ℂ)) * U₂ᴴ := by
      simpa [U₂, q₂, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
        ρ₂.M.H.spectral_theorem
    rw [hs]
    calc U₂ᴴ * (U₂ * Matrix.diagonal (fun j => (q₂ j : ℂ)) * U₂ᴴ) * U₂
        = (U₂ᴴ * U₂) * Matrix.diagonal (fun j => (q₂ j : ℂ)) * (U₂ᴴ * U₂) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (q₂ j : ℂ)) := by rw [hU₂, Matrix.one_mul, Matrix.mul_one]
  have hdiag : ((ρ₁ ⊗ᴹ ρ₂).uConj U).M = HermitianMat.diagonal ℂ (fun p : d₁ × d₂ => q₁ p.1 * q₂ p.2) := by
    ext p r
    have hmat : ((ρ₁ ⊗ᴹ ρ₂).uConj U).m =
        (U₁ᴴ * ρ₁.m * U₁) ⊗ₖ (U₂ᴴ * ρ₂.m * U₂) := by
      change (U₁ᴴ ⊗ₖ U₂ᴴ) * (ρ₁.m ⊗ₖ ρ₂.m) * (U₁ᴴ ⊗ₖ U₂ᴴ)ᴴ = _
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    change ((ρ₁ ⊗ᴹ ρ₂).uConj U).m p r = _
    rw [hmat, hspec₁, hspec₂]
    simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, HermitianMat.diagonal_mat]
    by_cases h1 : p.1 = r.1
    · by_cases h2 : p.2 = r.2
      · have hp : p = r := Prod.ext h1 h2
        simp [hp]
      · have hp : p ≠ r := fun hc => h2 (congrArg Prod.snd hc)
        simp [h2, hp]
    · have hp : p ≠ r := fun hc => h1 (congrArg Prod.fst hc)
      simp [h1, hp]
  rw [← Sᵥₙ_uConj (ρ₁ ⊗ᴹ ρ₂) U, Sᵥₙ_eq_trace_cfc_negMulLog, hdiag, HermitianMat.cfc_diagonal]
  have htr_diag : (HermitianMat.diagonal ℂ (Real.negMulLog ∘ fun p : d₁ × d₂ => q₁ p.1 * q₂ p.2)).trace =
      ∑ p : d₁ × d₂, Real.negMulLog (q₁ p.1 * q₂ p.2) := by
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.diagonal_mat, Matrix.trace_diagonal,
      RCLike.re_to_complex, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => by simp
  rw [htr_diag, Fintype.sum_prod_type]
  have hmul_log : ∀ i : d₁, ∀ j : d₂,
      Real.negMulLog (q₁ i * q₂ j) = q₂ j * Real.negMulLog (q₁ i) + q₁ i * Real.negMulLog (q₂ j) := by
    intro i j
    by_cases h1 : q₁ i = 0
    · simp [h1]
    · by_cases h2 : q₂ j = 0
      · simp [h2]
      · unfold Real.negMulLog
        rw [Real.log_mul h1 h2]; ring
  simp_rw [hmul_log, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum1 : ∑ i : d₁, q₁ i = 1 := by
    rw [HermitianMat.sum_eigenvalues_eq_trace ρ₁.M]; exact ρ₁.tr
  have hsum2 : ∑ j : d₂, q₂ j = 1 := by
    rw [HermitianMat.sum_eigenvalues_eq_trace ρ₂.M]; exact ρ₂.tr
  rw [← Finset.sum_mul, hsum1, hsum2, one_mul, one_mul]
  have hS : ∀ {d : Type} [Fintype d] [DecidableEq d] (σ : MState d),
      Sᵥₙ σ = ∑ i : d, Real.negMulLog (σ.M.H.eigenvalues i) := fun σ => rfl
  rw [hS ρ₁, hS ρ₂]

/-- Classical-quantum block-diagonal state `∑_s p_s |s⟩⟨s| ⊗ σ_s` on `S × d`. -/
def blockDiagState {S d : Type} [Fintype S] [DecidableEq S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (σ_s : S → MState d) : MState (S × d) where
  M := ⟨Matrix.of fun a b => if a.1 = b.1 then ((p a.1 : ℝ) : ℂ) * (σ_s a.1).m a.2 b.2 else 0, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : a.1 = b.1
    · simp only [h, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hH : (starRingEnd ℂ) ((σ_s b.1).m b.2 a.2) = (σ_s b.1).m a.2 b.2 := by
        change (σ_s b.1).M.matᴴ a.2 b.2 = (σ_s b.1).M.mat a.2 b.2
        rw [(σ_s b.1).M.H]
      rw [hH]
    · have h' : b.1 ≠ a.1 := fun hc => h hc.symm
      simp only [h, h', ↓reduceIte, star_zero]⟩
  nonneg := by
    refine HermitianMat.zero_le_iff.mpr ?_
    let B : Matrix (S × d) (S × d) ℂ :=
      Matrix.of fun a b => if a.1 = b.1 then ((Real.sqrt (p a.1 : ℝ) : ℂ) * (σ_s a.1).M.sqrt.mat a.2 b.2) else 0
    have heq : (Matrix.of fun a b : S × d =>
        if a.1 = b.1 then ((p a.1 : ℝ) : ℂ) * (σ_s a.1).m a.2 b.2 else 0) = Bᴴ * B := by
      ext a b
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hab : a.1 = b.1
      · simp only [Matrix.of_apply, hab, ↓reduceIte]
        rw [Finset.sum_eq_single b.1]
        · have hterm : ∀ k : d, Bᴴ a (b.1, k) * B (b.1, k) b =
              ((p b.1 : ℝ) : ℂ) * ((σ_s b.1).M.sqrt.mat a.2 k * (σ_s b.1).M.sqrt.mat k b.2) := by
            intro k
            simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply, hab, ↓reduceIte,
              star_mul', Complex.star_def, Complex.conj_ofReal]
            have hH : (starRingEnd ℂ) ((σ_s b.1).M.sqrt.mat k a.2) = (σ_s b.1).M.sqrt.mat a.2 k := by
              rw [← Complex.star_def, ← Matrix.conjTranspose_apply, (σ_s b.1).M.sqrt.H]
            have hsq : (Real.sqrt (p b.1 : ℝ) : ℂ) * (Real.sqrt (p b.1 : ℝ) : ℂ) = ((p b.1 : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (prob_nonneg p b.1)]
            rw [hH]
            calc (Real.sqrt (p b.1 : ℝ) : ℂ) * (σ_s b.1).M.sqrt.mat a.2 k *
                  ((Real.sqrt (p b.1 : ℝ) : ℂ) * (σ_s b.1).M.sqrt.mat k b.2)
                = ((Real.sqrt (p b.1 : ℝ) : ℂ) * (Real.sqrt (p b.1 : ℝ) : ℂ)) *
                  ((σ_s b.1).M.sqrt.mat a.2 k * (σ_s b.1).M.sqrt.mat k b.2) := by ring
              _ = _ := by rw [hsq]
          simp_rw [hterm, ← Finset.mul_sum, ← Matrix.mul_apply]
          have hsq : (σ_s b.1).M.sqrt.mat * (σ_s b.1).M.sqrt.mat = (σ_s b.1).m :=
            HermitianMat.sqrt_sq (σ_s b.1).nonneg
          rw [hsq]
        · intro s _ hs
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [B, Matrix.conjTranspose_apply, hs]
        · simp
      · simp only [Matrix.of_apply, hab, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases hs : s = b.1
        · subst hs; simp [B, Matrix.conjTranspose_apply, Ne.symm hab]
        · simp [B, hs]
    change (Matrix.of _).PosSemidef
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  tr := by
    refine (HermitianMat.trace_eq_re_trace _).trans ?_
    rw [RCLike.re_to_complex]
    change (∑ a : S × d, (if a.1 = a.1 then ((p a.1 : ℝ) : ℂ) * (σ_s a.1).m a.2 a.2 else 0)).re = 1
    simp only [↓reduceIte, Fintype.sum_prod_type]
    have hinner : ∀ s : S, ∑ i : d, ((p s : ℝ) : ℂ) * (σ_s s).m i i = ((p s : ℝ) : ℂ) := by
      intro s
      rw [← Finset.mul_sum]
      change ((p s : ℝ) : ℂ) * (σ_s s).m.trace = ((p s : ℝ) : ℂ)
      rw [(σ_s s).tr', mul_one]
    simp_rw [hinner, ← Complex.ofReal_sum, Complex.ofReal_re]
    exact p.normalized

lemma blockDiagState_traceLeft {S d : Type} [Fintype S] [DecidableEq S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (σ_s : S → MState d) :
    (blockDiagState p σ_s).traceLeft = mixState p σ_s := by
  ext i j
  change ∑ s : S, (if s = s then ((p s : ℝ) : ℂ) * (σ_s s).m i j else 0) = (mixState p σ_s).m i j
  rw [mixState_mat]
  simp [Matrix.sum_apply, Matrix.smul_apply]

lemma Sᵥₙ_blockDiag {S d : Type} [Fintype S] [DecidableEq S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (σ_s : S → MState d) :
    Sᵥₙ (blockDiagState p σ_s) = Hₛ p + ∑ s : S, (p s : ℝ) * Sᵥₙ (σ_s s) := by
  let Ublk : Matrix (S × d) (S × d) ℂ :=
    Matrix.of fun a b => if a.1 = b.1 then ((σ_s a.1).M.H.eigenvectorUnitary.valᴴ) a.2 b.2 else 0
  have hU_mem : Ublk ∈ Matrix.unitaryGroup (S × d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    by_cases hab : a.1 = b.1
    · rw [Finset.sum_eq_single b.1]
      · have h1 : ∀ k : d, Ublk a (b.1, k) * Ublkᴴ (b.1, k) b =
            ((σ_s b.1).M.H.eigenvectorUnitary.valᴴ) a.2 k *
              ((σ_s b.1).M.H.eigenvectorUnitary.val) k b.2 := by
          intro k
          simp only [Ublk, Matrix.conjTranspose_apply, Matrix.of_apply, hab, ↓reduceIte, star_star]
        rw [Finset.sum_congr rfl fun k _ => h1 k, ← Matrix.mul_apply]
        have hunit : (σ_s b.1).M.H.eigenvectorUnitary.valᴴ * (σ_s b.1).M.H.eigenvectorUnitary.val = 1 :=
          (Matrix.mem_unitaryGroup_iff' (A := (σ_s b.1).M.H.eigenvectorUnitary.val)).mp
            (σ_s b.1).M.H.eigenvectorUnitary.2
        rw [hunit, Matrix.one_apply]
        by_cases h2 : a.2 = b.2
        · have hp : a = b := Prod.ext hab h2
          simp [hp]
        · have hp : a ≠ b := fun hc => h2 (congrArg Prod.snd hc)
          simp [h2, hp]
      · intro s _ hs
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [Ublk, Matrix.conjTranspose_apply, hs.symm]
      · simp
    · have hp : a ≠ b := fun hc => hab (congrArg Prod.fst hc)
      simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hs : s = b.1
      · subst hs; simp [Ublk, Matrix.conjTranspose_apply, hab]
      · simp [Ublk, Matrix.conjTranspose_apply, Ne.symm hs]
  let U : Matrix.unitaryGroup (S × d) ℂ := ⟨Ublk, hU_mem⟩
  have hdiag : ((blockDiagState p σ_s).uConj U).M =
      HermitianMat.diagonal ℂ (fun a : S × d => (p a.1 : ℝ) * (σ_s a.1).M.H.eigenvalues a.2) := by
    ext a b
    change (Ublk * (blockDiagState p σ_s).m * Ublkᴴ) a b = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ x : S × d, (Ublk * (blockDiagState p σ_s).m) a x =
        if a.1 = x.1 then ((p a.1 : ℝ) : ℂ) *
          ((σ_s a.1).M.H.eigenvectorUnitary.valᴴ * (σ_s a.1).m) a.2 x.2 else 0 := by
      intro x
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hax : a.1 = x.1
      · simp only [hax, ↓reduceIte]
        rw [Finset.sum_eq_single x.1]
        · have ht : ∀ k : d, Ublk a (x.1, k) * (blockDiagState p σ_s).m (x.1, k) x =
              ((p x.1 : ℝ) : ℂ) *
                ((σ_s x.1).M.H.eigenvectorUnitary.valᴴ a.2 k * (σ_s x.1).m k x.2) := by
            intro k
            change (if a.1 = x.1 then _ else 0) * (if x.1 = x.1 then _ else 0) = _
            simp only [hax, ↓reduceIte]; ring
          simp_rw [ht, ← Finset.mul_sum, ← Matrix.mul_apply]
        · intro s _ hs
          refine Finset.sum_eq_zero fun k _ => ?_
          change (if a.1 = s then _ else 0) * (if s = x.1 then _ else 0) = 0
          simp [hs]
        · simp
      · simp only [hax, ↓reduceIte]
        refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => ?_
        change (if a.1 = s then _ else 0) * (if s = x.1 then _ else 0) = 0
        by_cases hs : s = x.1
        · subst hs; simp [hax]
        · simp [hs]
    simp_rw [hinner]
    by_cases hab : a.1 = b.1
    · rw [Finset.sum_eq_single b.1]
      · have ht : ∀ k : d, (if a.1 = b.1 then ((p a.1 : ℝ) : ℂ) *
              ((σ_s a.1).M.H.eigenvectorUnitary.valᴴ * (σ_s a.1).m) a.2 k else 0) *
            Ublkᴴ (b.1, k) b =
            ((p b.1 : ℝ) : ℂ) *
              (((σ_s b.1).M.H.eigenvectorUnitary.valᴴ * (σ_s b.1).m) a.2 k *
                (σ_s b.1).M.H.eigenvectorUnitary.val k b.2) := by
          intro k
          simp only [Ublk, Matrix.conjTranspose_apply, Matrix.of_apply, hab, ↓reduceIte, star_star]
          ring
        rw [Finset.sum_congr rfl fun k _ => ht k, ← Finset.mul_sum, ← Matrix.mul_apply]
        have hspec : (σ_s b.1).M.H.eigenvectorUnitary.valᴴ * (σ_s b.1).m *
            (σ_s b.1).M.H.eigenvectorUnitary.val =
            Matrix.diagonal (fun i => ((σ_s b.1).M.H.eigenvalues i : ℂ)) := by
          have hs : (σ_s b.1).m = (σ_s b.1).M.H.eigenvectorUnitary.val *
              Matrix.diagonal (fun i => ((σ_s b.1).M.H.eigenvalues i : ℂ)) *
              (σ_s b.1).M.H.eigenvectorUnitary.valᴴ := by
            simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
              (σ_s b.1).M.H.spectral_theorem
          have hu : (σ_s b.1).M.H.eigenvectorUnitary.valᴴ * (σ_s b.1).M.H.eigenvectorUnitary.val = 1 :=
            (Matrix.mem_unitaryGroup_iff' (A := (σ_s b.1).M.H.eigenvectorUnitary.val)).mp
              (σ_s b.1).M.H.eigenvectorUnitary.2
          rw [hs]
          calc _ = ((σ_s b.1).M.H.eigenvectorUnitary.valᴴ * (σ_s b.1).M.H.eigenvectorUnitary.val) *
                  Matrix.diagonal (fun i => ((σ_s b.1).M.H.eigenvalues i : ℂ)) *
                  ((σ_s b.1).M.H.eigenvectorUnitary.valᴴ * (σ_s b.1).M.H.eigenvectorUnitary.val) := by
                    simp only [Matrix.mul_assoc]
            _ = _ := by rw [hu, Matrix.one_mul, Matrix.mul_one]
        rw [hspec, HermitianMat.diagonal_mat, Matrix.diagonal_apply, Matrix.diagonal_apply]
        by_cases h2 : a.2 = b.2
        · have hp : a = b := Prod.ext hab h2
          simp [hp]
        · have hp : a ≠ b := fun hc => h2 (congrArg Prod.snd hc)
          simp [h2, hp]
      · intro s _ hs
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [Ublk, Matrix.conjTranspose_apply, hs.symm]
      · simp
    · have hp : a ≠ b := fun hc => hab (congrArg Prod.fst hc)
      rw [HermitianMat.diagonal_mat, Matrix.diagonal_apply_ne _ hp]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hs : s = b.1
      · subst hs; simp [hab]
      · simp [Ublk, Matrix.conjTranspose_apply, Ne.symm hs]
  rw [← Sᵥₙ_uConj (blockDiagState p σ_s) U, Sᵥₙ_eq_trace_cfc_negMulLog, hdiag, HermitianMat.cfc_diagonal]
  have htr_diag : (HermitianMat.diagonal ℂ (Real.negMulLog ∘
        fun a : S × d => (p a.1 : ℝ) * (σ_s a.1).M.H.eigenvalues a.2)).trace =
      ∑ a : S × d, Real.negMulLog ((p a.1 : ℝ) * (σ_s a.1).M.H.eigenvalues a.2) := by
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.diagonal_mat, Matrix.trace_diagonal,
      RCLike.re_to_complex, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => by simp
  rw [htr_diag, Fintype.sum_prod_type]
  have hmul : ∀ s : S, ∀ i : d,
      Real.negMulLog ((p s : ℝ) * (σ_s s).M.H.eigenvalues i) =
        (σ_s s).M.H.eigenvalues i * Real.negMulLog (p s : ℝ) +
          (p s : ℝ) * Real.negMulLog ((σ_s s).M.H.eigenvalues i) := by
    intro s i
    by_cases h1 : (p s : ℝ) = 0
    · rw [h1]; simp
    · by_cases h2 : (σ_s s).M.H.eigenvalues i = 0
      · rw [h2]; simp
      · unfold Real.negMulLog
        rw [Real.log_mul h1 h2]; ring
  simp_rw [hmul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have htr_s : ∀ s : S, ∑ i : d, (σ_s s).M.H.eigenvalues i = 1 := fun s => by
    rw [HermitianMat.sum_eigenvalues_eq_trace (σ_s s).M]; exact (σ_s s).tr
  simp_rw [htr_s, one_mul]
  rfl

/-- Holevo information `χ({p_s, τ_B(s)}) = S(∑_s p_s τ_B(s)) - ∑_s p_s S(τ_B(s))`. -/
noncomputable def holevoInfo {S dB : Type} [Fintype S] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (τ_B : S → MState dB) : ℝ :=
  Sᵥₙ (mixState p τ_B) - ∑ s : S, (p s : ℝ) * Sᵥₙ (τ_B s)

/-- Conditional quantum mutual information `I(χ : B | A) = S(ρ_{AB}) - S(ρ_A) - ∑_s p_s S(τ_B(s))`
    for conditionally independent registers `ρ_s = oldState s ⊗ τ_B s` (`sec_information.tex:162`). -/
noncomputable def condInfoJ {S d_old dB : Type} [Fintype S] [Fintype d_old] [DecidableEq d_old]
    [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (oldState : S → MState d_old) (τ_B : S → MState dB) : ℝ :=
  Sᵥₙ (mixState p (fun s => oldState s ⊗ᴹ τ_B s)) -
    Sᵥₙ (mixState p oldState) -
    ∑ s : S, (p s : ℝ) * Sᵥₙ (τ_B s)

lemma condInfoJ_le_holevoInfo {S d_old dB : Type} [Fintype S] [Fintype d_old] [DecidableEq d_old]
    [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (oldState : S → MState d_old) (τ_B : S → MState dB) :
    condInfoJ p oldState τ_B ≤ holevoInfo p τ_B := by
  have hsub := Sᵥₙ_subadditivity (mixState p (fun s => oldState s ⊗ᴹ τ_B s))
  have hR : (mixState p (fun s => oldState s ⊗ᴹ τ_B s)).traceRight = mixState p oldState := by
    rw [mixState_traceRight]
    congr 1; funext s; exact MState.traceRight_prod_eq (oldState s) (τ_B s)
  have hL : (mixState p (fun s => oldState s ⊗ᴹ τ_B s)).traceLeft = mixState p τ_B := by
    rw [mixState_traceLeft]
    congr 1; funext s; exact MState.traceLeft_prod_eq (oldState s) (τ_B s)
  rw [hR, hL] at hsub
  unfold condInfoJ holevoInfo
  linarith

lemma condInfoJ_nonneg {S d_old dB : Type} [Fintype S] [DecidableEq S]
    [Fintype d_old] [DecidableEq d_old] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (oldState : S → MState d_old) (τ_B : S → MState dB) :
    0 ≤ condInfoJ p oldState τ_B := by
  let σ : MState (S × (d_old × dB)) := blockDiagState p (fun s => oldState s ⊗ᴹ τ_B s)
  have hssa := Sᵥₙ_strong_subadditivity σ
  have h123 : Sᵥₙ σ = Hₛ p + ∑ s : S, (p s : ℝ) * (Sᵥₙ (oldState s) + Sᵥₙ (τ_B s)) := by
    rw [Sᵥₙ_blockDiag]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by rw [Sᵥₙ_prod]
  have h12 : σ.assoc'.traceRight = blockDiagState p oldState := by
    ext a b
    change ∑ c : dB, σ.m (a.1, (a.2, c)) (b.1, (b.2, c)) = (blockDiagState p oldState).m a b
    by_cases hab : a.1 = b.1
    · have hterm : ∀ c : dB, σ.m (a.1, (a.2, c)) (b.1, (b.2, c)) =
          ((p a.1 : ℝ) : ℂ) * ((oldState a.1).m a.2 b.2 * (τ_B a.1).m c c) := by
        intro c
        change (if a.1 = b.1 then ((p a.1 : ℝ) : ℂ) * ((oldState a.1).m a.2 b.2 * (τ_B a.1).m c c) else 0) = _
        simp [hab]
      simp_rw [hterm, ← Finset.mul_sum]
      change ((p a.1 : ℝ) : ℂ) * ((oldState a.1).m a.2 b.2 * (τ_B a.1).m.trace) =
        if a.1 = b.1 then ((p a.1 : ℝ) : ℂ) * (oldState a.1).m a.2 b.2 else 0
      rw [(τ_B a.1).tr', mul_one]
      simp [hab]
    · have hterm : ∀ c : dB, σ.m (a.1, (a.2, c)) (b.1, (b.2, c)) = 0 := fun c => by
        change (if a.1 = b.1 then _ else 0) = 0; simp [hab]
      simp_rw [hterm, Finset.sum_const_zero]
      change 0 = if a.1 = b.1 then _ else 0
      simp [hab]
  have h23 : σ.traceLeft = mixState p (fun s => oldState s ⊗ᴹ τ_B s) :=
    blockDiagState_traceLeft p _
  have h2 : σ.traceLeft.traceRight = mixState p oldState := by
    rw [h23, mixState_traceRight]
    congr 1; funext s; exact MState.traceRight_prod_eq (oldState s) (τ_B s)
  dsimp only at hssa
  rw [h123, h12, Sᵥₙ_blockDiag, h2, h23] at hssa
  simp_rw [mul_add, Finset.sum_add_distrib] at hssa
  unfold condInfoJ
  linarith

/-- Gram factorization formula for `invSqrtMat`: if `ρ.m = M Mᴴ` and `C = Mᴴ M` is positive definite,
    then `invSqrtMat ρ = M * (C.cfc (fun t => (√t)⁻¹ ^ 3)).mat * Mᴴ`. -/
lemma invSqrtMat_eq_of_gram_factor {d m : Type} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    (ρ : MState d) (M : Matrix d m ℂ) (C : HermitianMat m ℂ)
    (hρ : ρ.m = M * Mᴴ) (hC : C.mat = Mᴴ * M) (_hC_pos : C.mat.PosDef) :
    invSqrtMat ρ = M * (C.cfc (fun t => (Real.sqrt t)⁻¹ ^ 3)).mat * Mᴴ := by
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  let q : d → ℝ := ρ.M.H.eigenvalues
  have hU_mul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff' (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  have hU_mul' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  have hspec : ρ.m = U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ := by
    simpa [U, q, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      ρ.M.H.spectral_theorem
  let f : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹ ^ 3
  -- Compare action on every column v_i of U
  have hcol : ∀ i : d,
      (invSqrtMat ρ * U) = fun a j => (invSqrtMat ρ * U) a j := fun _ => rfl
  have hmulU : invSqrtMat ρ * U = (M * (C.cfc f).mat * Mᴴ) * U := by
    ext a i
    let v : d → ℂ := fun b => U b i
    have hρv : ρ.m.mulVec v = (q i : ℂ) • v := by
      have h1 : ρ.m * U = U * Matrix.diagonal (fun j => (q j : ℂ)) := by
        rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, hU_mul, Matrix.mul_one]
      ext b
      have hb := congrFun₂ h1 b i
      rw [Matrix.mul_diagonal] at hb
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, v, mul_comm] using hb
    have hL : (invSqrtMat ρ * U) a i = (if q i = 0 then (0 : ℂ) else ((Real.sqrt (q i))⁻¹ : ℂ)) * v a := by
      unfold invSqrtMat
      have h1 : (U * Matrix.diagonal (fun j => if q j = 0 then (0 : ℂ) else ((Real.sqrt (q j))⁻¹ : ℂ)) * Uᴴ) * U =
          U * Matrix.diagonal (fun j => if q j = 0 then (0 : ℂ) else ((Real.sqrt (q j))⁻¹ : ℂ)) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hU_mul, Matrix.mul_one]
      change ((U * Matrix.diagonal (fun j => if q j = 0 then (0 : ℂ) else ((Real.sqrt (q j))⁻¹ : ℂ)) * Uᴴ) * U) a i = _
      rw [h1, Matrix.mul_diagonal]
      dsimp [v]; ring
    have hR : ((M * (C.cfc f).mat * Mᴴ) * U) a i =
        ((M * (C.cfc f).mat * Mᴴ).mulVec v) a := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
    rw [hL, hR]
    by_cases hqi : q i = 0
    · simp only [hqi, ↓reduceIte, zero_mul]
      have hMHv : Mᴴ.mulVec v = 0 := by
        have hdot : star v ⬝ᵥ (M * Mᴴ).mulVec v = 0 := by
          rw [← hρ, hρv, hqi, Complex.ofReal_zero, zero_smul, dotProduct_zero]
        have hsum : ∑ j : m, ‖(Mᴴ.mulVec v) j‖ ^ 2 = 0 := by
          have h2 : star v ⬝ᵥ (M * Mᴴ).mulVec v = ∑ j : m, ((‖(Mᴴ.mulVec v) j‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            have hvt : Matrix.vecMul (star v) M = star (Mᴴ.mulVec v) := by
              ext j
              simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
                Matrix.conjTranspose_apply, Complex.star_def, map_sum, map_mul, Complex.conj_conj]
              refine Finset.sum_congr rfl fun b _ => mul_comm _ _
            rw [hvt]
            simp only [dotProduct, Pi.star_apply]
            refine Finset.sum_congr rfl fun j _ => by
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          have h3 := congrArg Complex.re (h2.symm.trans hdot)
          rw [Complex.re_sum, Complex.zero_re] at h3
          simpa only [Complex.ofReal_re] using h3
        ext j
        have hj : ‖(Mᴴ.mulVec v) j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hsum j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMHv, Matrix.mulVec_zero,
        Matrix.mulVec_zero, Pi.zero_apply]
    · simp only [hqi, ↓reduceIte]
      have hq_pos : 0 < q i := lt_of_le_of_ne (ρ.psd.eigenvalues_nonneg i) (Ne.symm hqi)
      let w : m → ℂ := Mᴴ.mulVec v
      have hCw : C.mat.mulVec w = (q i : ℂ) • w := by
        dsimp only [w]
        rw [hC, ← Matrix.mulVec_mulVec,
          show M.mulVec (Mᴴ.mulVec v) = (M * Mᴴ).mulVec v from Matrix.mulVec_mulVec v M Mᴴ,
          ← hρ, hρv, Matrix.mulVec_smul]
      -- Eigenvector property for C.cfc f
      have hcfcw : (C.cfc f).mat.mulVec w = (f (q i) : ℂ) • w := by
        let UC : Matrix m m ℂ := C.H.eigenvectorUnitary.val
        let lamC : m → ℝ := C.H.eigenvalues
        have hUC_mul : UCᴴ * UC = 1 := (Matrix.mem_unitaryGroup_iff' (A := UC)).mp C.H.eigenvectorUnitary.2
        have hUC_mul' : UC * UCᴴ = 1 := (Matrix.mem_unitaryGroup_iff (A := UC)).mp C.H.eigenvectorUnitary.2
        have hspecC : C.mat = UC * Matrix.diagonal (fun j => (lamC j : ℂ)) * UCᴴ := by
          simpa [UC, lamC, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
            C.H.spectral_theorem
        have hcfcC : (C.cfc f).mat = UC * Matrix.diagonal (fun j => (f (lamC j) : ℂ)) * UCᴴ :=
          cfc_toMat_spectral C f
        have hcoord : ∀ j : m, lamC j ≠ q i → (UCᴴ.mulVec w) j = 0 := by
          intro j hne
          have h1 : (UCᴴ.mulVec (C.mat.mulVec w)) j = (lamC j : ℂ) * (UCᴴ.mulVec w) j := by
            rw [Matrix.mulVec_mulVec, hspecC]
            have h2 : UCᴴ * (UC * Matrix.diagonal (fun k => (lamC k : ℂ)) * UCᴴ) =
                Matrix.diagonal (fun k => (lamC k : ℂ)) * UCᴴ := by
              calc UCᴴ * (UC * Matrix.diagonal (fun k => (lamC k : ℂ)) * UCᴴ)
                  = (UCᴴ * UC) * Matrix.diagonal (fun k => (lamC k : ℂ)) * UCᴴ := by simp only [Matrix.mul_assoc]
                _ = _ := by rw [hUC_mul, Matrix.one_mul]
            rw [h2, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
          have h2 : (UCᴴ.mulVec (C.mat.mulVec w)) j = (q i : ℂ) * (UCᴴ.mulVec w) j := by
            rw [hCw, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have hdiff : ((lamC j - q i : ℝ) : ℂ) * (UCᴴ.mulVec w) j = 0 := by
            push_cast; linear_combination h1.symm.trans h2
          exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
        have hdiag_w : (Matrix.diagonal (fun j => (f (lamC j) : ℂ))).mulVec (UCᴴ.mulVec w) =
            (f (q i) : ℂ) • (UCᴴ.mulVec w) := by
          ext j
          simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
          by_cases hj : lamC j = q i
          · rw [hj]
          · rw [hcoord j hj, mul_zero, mul_zero]
        rw [hcfcC, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hdiag_w, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUC_mul', Matrix.one_mulVec]
      have hMw : M.mulVec w = (q i : ℂ) • v := by
        dsimp [w]; rw [Matrix.mulVec_mulVec, ← hρ, hρv]
        ext b; simp [Complex.real_smul]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change ((Real.sqrt (q i))⁻¹ : ℂ) * v a = (M.mulVec ((C.cfc f).mat.mulVec w)) a
      rw [hcfcw, Matrix.mulVec_smul, hMw, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hsq : (Real.sqrt (q i) : ℂ) * (Real.sqrt (q i) : ℂ) = (q i : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq_pos.le]
      have hsq_ne : (Real.sqrt (q i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq_pos).ne'
      dsimp [f]
      rw [Complex.ofReal_pow, Complex.ofReal_inv, ← hsq]
      field_simp [hsq_ne]
  calc invSqrtMat ρ = invSqrtMat ρ * (U * Uᴴ) := by rw [hU_mul', Matrix.mul_one]
    _ = (invSqrtMat ρ * U) * Uᴴ := by rw [Matrix.mul_assoc]
    _ = (M * (C.cfc f).mat * Mᴴ * U) * Uᴴ := by rw [hmulU]
    _ = M * (C.cfc f).mat * Mᴴ * (U * Uᴴ) := by rw [Matrix.mul_assoc]
    _ = M * (C.cfc f).mat * Mᴴ := by rw [hU_mul', Matrix.mul_one]

private lemma continuousOn_matrix_mul {α : Type*} [TopologicalSpace α]
    {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    {I : Set α} {A : α → Matrix a b ℂ} {B : α → Matrix b c ℂ}
    (hA : ContinuousOn A I) (hB : ContinuousOn B I) :
    ContinuousOn (fun u => A u * B u) I := by
  intro u hu
  refine continuousWithinAt_pi.mpr fun i => continuousWithinAt_pi.mpr fun j => ?_
  have hfn : (fun v => (A v * B v) i j) = fun v => ∑ k : b, A v i k * B v k j := by
    funext v; exact Matrix.mul_apply
  rw [hfn]
  exact tendsto_finsetSum Finset.univ fun k _ =>
    (((continuous_apply k).comp (continuous_apply i : Continuous fun X : Matrix a b ℂ => X i)).continuousAt.comp_continuousWithinAt (hA u hu)).mul
      (((continuous_apply j).comp (continuous_apply k : Continuous fun X : Matrix b c ℂ => X k)).continuousAt.comp_continuousWithinAt (hB u hu))

private lemma continuousOn_matrix_trace {α : Type*} [TopologicalSpace α]
    {a : Type} [Fintype a]
    {I : Set α} {A : α → Matrix a a ℂ} (hA : ContinuousOn A I) :
    ContinuousOn (fun u => (A u).trace) I := by
  have hfn : (fun u => (A u).trace) = fun u => ∑ i : a, A u i i := by
    funext u; rfl
  rw [hfn]
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    ((continuous_apply i).comp (continuous_apply i : Continuous fun X : Matrix a a ℂ => X i)).comp_continuousOn hA

private lemma continuous_matrix_smul_const {α : Type*} [TopologicalSpace α]
    {a b : Type} (c : ℂ)
    {A : α → Matrix a b ℂ} (hA : Continuous A) :
    Continuous (fun u => c • A u) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hA))

private lemma continuous_kronecker_const_right {α : Type*} [TopologicalSpace α]
    {a b c d : Type}
    {A : α → Matrix a b ℂ} (B : Matrix c d ℂ) (hA : Continuous A) :
    Continuous (fun u => A u ⊗ₖ B) :=
  continuous_pi fun i => continuous_pi fun j =>
    (((continuous_apply j.1).comp ((continuous_apply i.1).comp hA)).mul continuous_const)

/-- Continuity of `u ↦ invSqrtMat (ρ u)` on any set `I` where `ρ u` obeys an invertible continuous congruence. -/
lemma continuousOn_invSqrtMat_of_congruence {α : Type*} [TopologicalSpace α]
    {d : Type} [Fintype d] [DecidableEq d]
    (ρ : α → MState d) (G : α → Matrix d d ℂ) (I : Set α) (u₀ : α)
    (_hG0 : G u₀ = 1) (hG_cont : ContinuousOn G I)
    (hG_det : ∀ u ∈ I, (G u).det ≠ 0)
    (hρ_cong : ∀ u ∈ I, (ρ u).m = G u * (ρ u₀).m * (G u)ᴴ) :
    ContinuousOn (fun u => invSqrtMat (ρ u)) I := by
  let U : Matrix d d ℂ := (ρ u₀).M.H.eigenvectorUnitary.val
  let q : d → ℝ := (ρ u₀).M.H.eigenvalues
  let d_pos : Type := {i : d // 0 < q i}
  let V₀ : Matrix d d_pos ℂ := Matrix.of fun a j => U a j.1
  let S₀ : Matrix d_pos d_pos ℂ := Matrix.diagonal fun j => (Real.sqrt (q j.1) : ℂ)
  have hU_mul : Uᴴ * U = 1 :=
    (Matrix.mem_unitaryGroup_iff' (A := U)).mp (ρ u₀).M.H.eigenvectorUnitary.2
  have hV0_iso : V₀ᴴ * V₀ = 1 := by
    ext i j
    have h1 := congrFun₂ hU_mul i.1 j.1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V₀, Matrix.of_apply, Matrix.one_apply] at h1 ⊢
    by_cases h : i = j
    · subst h; simpa using h1
    · have hne : i.1 ≠ j.1 := fun hc => h (Subtype.ext hc)
      simpa [h, hne] using h1
  have hspec0 : (ρ u₀).m = U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ := by
    simpa [U, q, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      (ρ u₀).M.H.spectral_theorem
  have hρ0_fact : (ρ u₀).m = (V₀ * S₀) * (V₀ * S₀)ᴴ := by
    have hS0_H : S₀ᴴ = S₀ := by
      ext i j; simp only [S₀, Matrix.diagonal_conjTranspose]
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [Matrix.conjTranspose_mul, hS0_H, hspec0]
    ext a b
    have hinner : ∀ x : d_pos, U a x.1 * (Real.sqrt (q x.1) : ℂ) * ((Real.sqrt (q x.1) : ℂ) * star (U b x.1)) =
        U a x.1 * (q x.1 : ℂ) * star (U b x.1) := by
      intro x
      have hsq : (Real.sqrt (q x.1) : ℂ) * (Real.sqrt (q x.1) : ℂ) = (q x.1 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt x.2.le]
      calc U a x.1 * (Real.sqrt (q x.1) : ℂ) * ((Real.sqrt (q x.1) : ℂ) * star (U b x.1))
          = U a x.1 * ((Real.sqrt (q x.1) : ℂ) * (Real.sqrt (q x.1) : ℂ)) * star (U b x.1) := by ring
        _ = U a x.1 * (q x.1 : ℂ) * star (U b x.1) := by rw [hsq]
    have hL : (U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ) a b =
        ∑ x : d, U a x * (q x : ℂ) * star (U b x) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => by rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have hR : (V₀ * S₀ * (S₀ * V₀ᴴ)) a b =
        ∑ j : d_pos, U a j.1 * (q j.1 : ℂ) * star (U b j.1) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
        simp only [V₀, Matrix.of_apply]
        exact hinner j
    rw [hL, hR]
    have hlhs : ∑ x : d, U a x * (q x : ℂ) * star (U b x) =
        ∑ x ∈ Finset.univ.filter (fun i : d => 0 < q i), U a x * (q x : ℂ) * star (U b x) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      have hx0 : q x = 0 := le_antisymm hx ((ρ u₀).psd.eigenvalues_nonneg x)
      simp [hx0]
    rw [hlhs]; symm
    exact Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  let M : α → Matrix d d_pos ℂ := fun u => G u * (V₀ * S₀)
  let C_H : α → HermitianMat d_pos ℂ := fun u =>
    ⟨(M u)ᴴ * M u, by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
      exact (Matrix.posSemidef_conjTranspose_mul_self (M u)).isHermitian⟩
  have hC_pos : ∀ u ∈ I, (C_H u).mat.PosDef := by
    intro u hu
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.posSemidef_conjTranspose_mul_self (M u)).isHermitian, fun v hv => ?_⟩
    have hMv_ne : (M u).mulVec v ≠ 0 := by
      intro hzero
      have hS0v : S₀.mulVec v ≠ 0 := by
        intro hs0; apply hv; ext i
        have hi := congrFun hs0 i
        simp only [S₀, Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hi
        exact hi.resolve_left (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr i.2).ne')
      have hV0v : (V₀ * S₀).mulVec v ≠ 0 := by
        intro hv0; apply hS0v
        have h1 : V₀ᴴ.mulVec ((V₀ * S₀).mulVec v) = 0 := by rw [hv0, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hV0_iso, Matrix.one_mul] at h1
        exact h1
      have hGu_inv : (G u)⁻¹ * G u = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hG_det u hu))
      have h1 : (G u)⁻¹.mulVec ((M u).mulVec v) = 0 := by rw [hzero, Matrix.mulVec_zero]
      dsimp [M] at h1
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hGu_inv, Matrix.one_mul] at h1
      exact hV0v h1
    have hform : star v ⬝ᵥ ((M u)ᴴ * M u).mulVec v = ∑ a : d, ((‖(M u).mulVec v a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
      simp only [dotProduct, Pi.star_apply, star_star]
      refine Finset.sum_congr rfl fun a _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    change 0 < star v ⬝ᵥ ((M u)ᴴ * M u).mulVec v
    rw [hform]
    have hpos_r : 0 < ∑ a : d, ‖(M u).mulVec v a‖ ^ 2 := by
      obtain ⟨a, ha⟩ : ∃ a : d, (M u).mulVec v a ≠ 0 := Function.ne_iff.mp hMv_ne
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr ha))
        (Finset.single_le_sum (f := fun b : d => ‖(M u).mulVec v b‖ ^ 2)
          (fun b _ => sq_nonneg _) (Finset.mem_univ a))
    rw [← Complex.ofReal_sum]
    exact Complex.zero_lt_real.mpr hpos_r
  have hM_cont : ContinuousOn M I := continuousOn_matrix_mul hG_cont continuousOn_const
  have hMH_cont : ContinuousOn (fun u => (M u)ᴴ) I := by
    intro u hu
    refine continuousWithinAt_pi.mpr fun i => continuousWithinAt_pi.mpr fun j => ?_
    have hfn : (fun v => (M v)ᴴ i j) = fun v => star (M v j i) := by
      funext v; rfl
    rw [hfn]
    exact Complex.continuous_conj.continuousAt.comp_continuousWithinAt
      (((continuous_apply i).comp (continuous_apply j : Continuous fun X : Matrix d d_pos ℂ => X j)).continuousAt.comp_continuousWithinAt (hM_cont u hu))
  have hC_cont : ContinuousOn C_H I := by
    rw [HermitianMat.continuousOn_iff_coe]
    exact continuousOn_matrix_mul hMH_cont hM_cont
  let f : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹ ^ 3
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    ((Real.continuous_sqrt.continuousOn.inv₀ fun t ht => (Real.sqrt_pos.mpr ht).ne').pow 3)
  have hcfc_cont : ContinuousOn (fun u => ((C_H u).cfc f).mat) I := by
    intro u hu
    have h1 : ContinuousAt (fun X : HermitianMat d_pos ℂ => X.cfc f) (C_H u) :=
      continuousAt_cfc_posDef hf_cont (hC_pos u hu)
    exact HermitianMat.continuous_mat.continuousAt.comp_continuousWithinAt
      (h1.comp_continuousWithinAt (hC_cont u hu))
  have hfull_cont : ContinuousOn (fun u => M u * ((C_H u).cfc f).mat * (M u)ᴴ) I :=
    continuousOn_matrix_mul (continuousOn_matrix_mul hM_cont hcfc_cont) hMH_cont
  refine hfull_cont.congr fun u hu => ?_
  refine invSqrtMat_eq_of_gram_factor (ρ u) (M u) (C_H u) ?_ rfl (hC_pos u hu)
  dsimp [M]
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V₀ * S₀),
    ← hρ0_fact, ← Matrix.mul_assoc, hρ_cong u hu]

lemma pgmRisk_nonneg {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (x : S → ℝ) :
    0 ≤ pgmRisk p ρ_s x := by
  unfold pgmRisk
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ =>
    mul_nonneg (prob_nonneg p s) (Finset.sum_nonneg fun t _ =>
      mul_nonneg (prob_nonneg _ t) (sq_nonneg _)))

lemma pgmRisk_le_expect_sq {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (x : S → ℝ) :
    pgmRisk p ρ_s x ≤ probExpect p (fun s => (x s) ^ 2) := by
  rw [(two_kernels_pgm_identity p ρ_s x).2]
  have hle : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      pairNormSq p ρ_s
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p ρ_s θ x) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (optPred p ρ_s θ x) s).2)) ≤
      probExpect p (fun s => (x s) ^ 2) := by
    intro θ _
    have hpyth := (adjoint_pair_normal_eq p ρ_s θ x).2.2.2 0
    have h0 : (fun s => ((J_theta_target θ x s).1 - (J_theta θ (0 : Matrix d d ℂ) s).1,
                         (J_theta_target θ x s).2 - (J_theta θ (0 : Matrix d d ℂ) s).2)) =
        J_theta_target θ x := by
      funext s; simp [J_theta]
    rw [h0, pairNormSq_J_theta_target] at hpyth
    linarith [pairNormSq_nonneg p ρ_s (J_theta θ (optPred p ρ_s θ x - 0))]
  have hcont : Continuous (fun θ : ℝ => pairNormSq p ρ_s
      (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p ρ_s θ x) s).1,
                 (J_theta_target θ x s).2 - (J_theta θ (optPred p ρ_s θ x) s).2))) := by
    have heq : (fun θ : ℝ => pairNormSq p ρ_s
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p ρ_s θ x) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (optPred p ρ_s θ x) s).2))) =
        fun θ => probExpect p (fun s => (x s) ^ 2) -
          ((weightedMoment p ρ_s x).mat * optPred p ρ_s θ x).trace.re :=
      funext fun θ => (adjoint_pair_normal_eq p ρ_s θ x).2.2.1
    rw [heq]
    exact continuous_const.sub (Complex.continuous_re.comp
      ((continuous_const.mul (optPred_continuous p ρ_s x)).matrix_trace))
  have hint := intervalIntegral.integral_mono_on (half_pos Real.pi_pos).le
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2)) intervalIntegrable_const hle
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have hmul := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ 2 / Real.pi)
  have hconst : (2 / Real.pi) * (Real.pi / 2 * probExpect p (fun s => (x s) ^ 2)) =
      probExpect p (fun s => (x s) ^ 2) := by field_simp [Real.pi_pos.ne']
  linarith

/-- Helper: a bounded function continuous on `(0, 1]` is `IntervalIntegrable` on `[0, 1]`. -/
lemma intervalIntegrable_of_continuousOn_Ioc_bounded {f : ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn f (Set.Ioc 0 1)) (hbound : ∀ x ∈ Set.Ioc 0 1, ‖f x‖ ≤ C) :
    IntervalIntegrable f MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine MeasureTheory.IntegrableOn.of_bound (by simp [Real.volume_Ioc])
    (hcont.aestronglyMeasurable measurableSet_Ioc) C ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hbound)

/-- Predictor increment `D_j(x) = J_θ(P_new(x)) - J_θ(P_old(x) ⊗ 1)` (`sec_information.tex:374`). -/
noncomputable def predDiff {S d_old dB : Type} [Fintype S]
    [Fintype d_old] [DecidableEq d_old] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (oldState : S → MState d_old) (τ_B : S → MState dB)
    (θ : ℝ) (x : S → ℝ) :
    S → Matrix (d_old × dB) (d_old × dB) ℂ × Matrix (d_old × dB) (d_old × dB) ℂ :=
  J_theta θ (optPred p (fun s => oldState s ⊗ᴹ τ_B s) θ x -
    optPred p oldState θ x ⊗ₖ (1 : Matrix dB dB ℂ))

lemma pairNormSq_predDiff_eq_sub {S d_old dB : Type} [Fintype S]
    [Fintype d_old] [DecidableEq d_old] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (oldState : S → MState d_old) (τ_B : S → MState dB)
    (θ : ℝ) (x : S → ℝ) :
    pairNormSq p (fun s => oldState s ⊗ᴹ τ_B s) (predDiff p oldState τ_B θ x) =
      pairNormSq p oldState
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p oldState θ x) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (optPred p oldState θ x) s).2)) -
      pairNormSq p (fun s => oldState s ⊗ᴹ τ_B s)
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p (fun s => oldState s ⊗ᴹ τ_B s) θ x) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (optPred p (fun s => oldState s ⊗ᴹ τ_B s) θ x) s).2)) := by
  have hpyth := (adjoint_pair_normal_eq p (fun s => oldState s ⊗ᴹ τ_B s) θ x).2.2.2
    (optPred p oldState θ x ⊗ₖ (1 : Matrix dB dB ℂ))
  have hlift : pairNormSq p (fun s => oldState s ⊗ᴹ τ_B s)
      (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p oldState θ x ⊗ₖ (1 : Matrix dB dB ℂ)) s).1,
                 (J_theta_target θ x s).2 - (J_theta θ (optPred p oldState θ x ⊗ₖ (1 : Matrix dB dB ℂ)) s).2)) =
      pairNormSq p oldState
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p oldState θ x) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (optPred p oldState θ x) s).2)) := by
    let U : S → Matrix d_old d_old ℂ × Matrix d_old d_old ℂ :=
      fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p oldState θ x) s).1,
                (J_theta_target θ x s).2 - (J_theta θ (optPred p oldState θ x) s).2)
    have heq : (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p oldState θ x ⊗ₖ (1 : Matrix dB dB ℂ)) s).1,
                          (J_theta_target θ x s).2 - (J_theta θ (optPred p oldState θ x ⊗ₖ (1 : Matrix dB dB ℂ)) s).2)) =
        fun s => ((U s).1 ⊗ₖ (1 : Matrix dB dB ℂ), (U s).2 ⊗ₖ (1 : Matrix dB dB ℂ)) := by
      funext s
      simp only [U, J_theta_target, J_theta, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        kronecker_sub_left, Matrix.smul_kronecker, Matrix.one_kronecker_one]
    rw [heq]
    unfold pairNormSq
    rw [pairInner_tensor_right]
    congr 1; funext s; exact MState.traceRight_prod_eq (oldState s) (τ_B s)
  rw [hlift] at hpyth
  unfold predDiff
  linarith

lemma two_kernels_predDiff_eq_sub_pgmRisk {S d_old dB : Type} [Fintype S]
    [Fintype d_old] [DecidableEq d_old] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (oldState : S → MState d_old) (τ_B : S → MState dB)
    (x : S → ℝ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        pairNormSq p (fun s => oldState s ⊗ᴹ τ_B s) (predDiff p oldState τ_B θ x) =
      pgmRisk p oldState x - pgmRisk p (fun s => oldState s ⊗ᴹ τ_B s) x := by
  simp_rw [pairNormSq_predDiff_eq_sub]
  have hcont : ∀ {d : Type} [Fintype d] [DecidableEq d] (ρ_s : S → MState d),
      IntervalIntegrable (fun θ : ℝ => pairNormSq p ρ_s
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p ρ_s θ x) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (optPred p ρ_s θ x) s).2)))
        MeasureTheory.volume 0 (Real.pi / 2) := by
    intro d _ _ ρ_s
    have heq : (fun θ : ℝ => pairNormSq p ρ_s
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p ρ_s θ x) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (optPred p ρ_s θ x) s).2))) =
        fun θ => probExpect p (fun s => (x s) ^ 2) -
          ((weightedMoment p ρ_s x).mat * optPred p ρ_s θ x).trace.re :=
      funext fun θ => (adjoint_pair_normal_eq p ρ_s θ x).2.2.1
    rw [heq]
    exact (continuous_const.sub (Complex.continuous_re.comp
      ((continuous_const.mul (optPred_continuous p ρ_s x)).matrix_trace))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hcont oldState) (hcont (fun s => oldState s ⊗ᴹ τ_B s)),
    mul_sub, ← (two_kernels_pgm_identity p oldState x).2,
    ← (two_kernels_pgm_identity p (fun s => oldState s ⊗ᴹ τ_B s) x).2]

lemma pairInner_predDiff_old_eq_zero {S d_old dB : Type} [Fintype S]
    [Fintype d_old] [DecidableEq d_old] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (oldState : S → MState d_old) (τ_B : S → MState dB)
    (θ : ℝ) (x : S → ℝ) (Q : Matrix d_old d_old ℂ) :
    pairInner p (fun s => oldState s ⊗ᴹ τ_B s)
      (predDiff p oldState τ_B θ x) (J_theta θ (Q ⊗ₖ (1 : Matrix dB dB ℂ))) = 0 := by
  let newState : S → MState (d_old × dB) := fun s => oldState s ⊗ᴹ τ_B s
  let Pnew := optPred p newState θ x
  let Pold := optPred p oldState θ x
  have hrew : predDiff p oldState τ_B θ x =
      fun s => (((J_theta_target θ x s).1 - (J_theta θ (Pold ⊗ₖ (1 : Matrix dB dB ℂ)) s).1) -
                  ((J_theta_target θ x s).1 - (J_theta θ Pnew s).1),
                ((J_theta_target θ x s).2 - (J_theta θ (Pold ⊗ₖ (1 : Matrix dB dB ℂ)) s).2) -
                  ((J_theta_target θ x s).2 - (J_theta θ Pnew s).2)) := by
    funext s
    simp only [predDiff, J_theta, Pnew, Pold, newState, Matrix.conjTranspose_sub, smul_sub]
    ext <;> simp
  let U1 : S → Matrix (d_old × dB) (d_old × dB) ℂ × Matrix (d_old × dB) (d_old × dB) ℂ :=
    fun s => ((J_theta_target θ x s).1 - (J_theta θ (Pold ⊗ₖ (1 : Matrix dB dB ℂ)) s).1,
              (J_theta_target θ x s).2 - (J_theta θ (Pold ⊗ₖ (1 : Matrix dB dB ℂ)) s).2)
  let U2 : S → Matrix (d_old × dB) (d_old × dB) ℂ × Matrix (d_old × dB) (d_old × dB) ℂ :=
    fun s => ((J_theta_target θ x s).1 - (J_theta θ Pnew s).1,
              (J_theta_target θ x s).2 - (J_theta θ Pnew s).2)
  change pairInner p newState (predDiff p oldState τ_B θ x) _ = 0
  rw [show predDiff p oldState τ_B θ x = fun s => ((U1 s).1 - (U2 s).1, (U1 s).2 - (U2 s).2) from hrew,
    pairInner_sub_left]
  have h2 : pairInner p newState U2 (J_theta θ (Q ⊗ₖ (1 : Matrix dB dB ℂ))) = 0 :=
    (adjoint_pair_normal_eq p newState θ x).2.1 (Q ⊗ₖ (1 : Matrix dB dB ℂ))
  have h1 : pairInner p newState U1 (J_theta θ (Q ⊗ₖ (1 : Matrix dB dB ℂ))) = 0 := by
    let U1_old : S → Matrix d_old d_old ℂ × Matrix d_old d_old ℂ :=
      fun s => ((J_theta_target θ x s).1 - (J_theta θ Pold s).1,
                (J_theta_target θ x s).2 - (J_theta θ Pold s).2)
    have hU1 : U1 = fun s => ((U1_old s).1 ⊗ₖ (1 : Matrix dB dB ℂ), (U1_old s).2 ⊗ₖ (1 : Matrix dB dB ℂ)) := by
      funext s
      simp only [U1, U1_old, J_theta_target, J_theta, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, kronecker_sub_left, Matrix.smul_kronecker, Matrix.one_kronecker_one]
    have hQ : J_theta θ (Q ⊗ₖ (1 : Matrix dB dB ℂ)) =
        fun s : S => ((J_theta θ Q s).1 ⊗ₖ (1 : Matrix dB dB ℂ), (J_theta θ Q s).2 ⊗ₖ (1 : Matrix dB dB ℂ)) := by
      funext s
      simp only [J_theta, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.smul_kronecker]
    rw [hU1, hQ, pairInner_tensor_right]
    have htr : (fun s => (newState s).traceRight) = oldState :=
      funext fun s => MState.traceRight_prod_eq (oldState s) (τ_B s)
    rw [htr]
    exact (adjoint_pair_normal_eq p oldState θ x).2.1 Q
  rw [h1, h2, sub_self]

/-- **Record `h`-Derivative I-MMSE Lower Bound (`sec_information.tex:372–402`)**:
    For `oldState h s = recState k h s ⊗ᴹ τ_prev s` and `newState h s = oldState h s ⊗ᴹ τ_B s`,
    at every `h₀ > 0`, `I_j(h) = condInfoJ p (oldState h) τ_B` is differentiable at `h₀` with
    `-I'_j(h₀) ≥ π E_θ [∑_a ‖D_j(χ_a)‖²] = π ∑_a (pgmRisk_old(χ_a) - pgmRisk_new(χ_a))`. -/
theorem record_h_derivative_immsse {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k))
    (τ_prev : SignVec k → MState d_prev) (τ_B : SignVec k → MState dB)
    {h₀ : ℝ} (hh₀ : 0 < h₀) :
    let oldState : ℝ → SignVec k → MState (QubitVec k × d_prev) :=
      fun h s => recState k h s ⊗ᴹ τ_prev s
    let newState : ℝ → SignVec k → MState ((QubitVec k × d_prev) × dB) :=
      fun h s => oldState h s ⊗ᴹ τ_B s
    ∃ I' : ℝ,
      HasDerivAt (fun h => condInfoJ p (oldState h) τ_B) I' h₀ ∧
      Real.pi * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∑ a : Fin k, pairNormSq p (newState h₀) (predDiff p (oldState h₀) τ_B θ (signCoord a))) ≤ -I' ∧
      Real.pi * ∑ a : Fin k,
        (pgmRisk p (oldState h₀) (signCoord a) - pgmRisk p (newState h₀) (signCoord a)) ≤ -I' := by
  intro oldState newState
  -- Congruence matrices on old and new spaces
  let G_old : ℝ → Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ :=
    fun h => recDiagN k h h₀ ⊗ₖ (1 : Matrix d_prev d_prev ℂ)
  let G_old' : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ :=
    recDiagN' k h₀ ⊗ₖ (1 : Matrix d_prev d_prev ℂ)
  let G_new : ℝ → Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
    fun h => G_old h ⊗ₖ (1 : Matrix dB dB ℂ)
  let G_new' : Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
    G_old' ⊗ₖ (1 : Matrix dB dB ℂ)
  let K_old : Fin k → Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ :=
    fun a => siteOp a (recK1 h₀) ⊗ₖ (1 : Matrix d_prev d_prev ℂ)
  let K_new : Fin k → Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
    fun a => K_old a ⊗ₖ (1 : Matrix dB dB ℂ)
  have hG_old_0 : G_old h₀ = 1 := by
    dsimp [G_old]; rw [recDiagN_self k hh₀, Matrix.one_kronecker_one]
  have hG_new_0 : G_new h₀ = 1 := by
    dsimp [G_new]; rw [hG_old_0, Matrix.one_kronecker_one]
  have hG_old_deriv : HasDerivAt G_old G_old' h₀ := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simp only [G_old, G_old', Matrix.kroneckerMap_apply]
    exact (matrix_hasDerivAt_entry (hasDerivAt_recDiagN k hh₀) i.1 j.1).mul_const _
  have hG_new_deriv : HasDerivAt G_new G_new' h₀ := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simp only [G_new, G_new', Matrix.kroneckerMap_apply]
    exact (matrix_hasDerivAt_entry hG_old_deriv i.1 j.1).mul_const _
  have hold_cong : ∀ h : ℝ, (mixState p (oldState h)).m =
      G_old h * (mixState p (oldState h₀)).m * (G_old h)ᴴ := by
    intro h
    rw [mixState_mat, mixState_mat, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    change (recState k h s).m ⊗ₖ (τ_prev s).m =
      (recDiagN k h h₀ ⊗ₖ 1) * ((recState k h₀ s).m ⊗ₖ (τ_prev s).m) * (recDiagN k h h₀ ⊗ₖ 1)ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← recDiagN_congruence k hh₀ h s]
  have hnew_cong : ∀ h : ℝ, (mixState p (newState h)).m =
      G_new h * (mixState p (newState h₀)).m * (G_new h)ᴴ := by
    intro h
    rw [mixState_mat, mixState_mat, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    change ((recState k h s).m ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B s).m =
      (G_old h ⊗ₖ 1) * (((recState k h₀ s).m ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B s).m) * (G_old h ⊗ₖ 1)ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    congr 1
    dsimp [G_old]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← recDiagN_congruence k hh₀ h s]
  have hK_old_skew : ∀ a : Fin k, (K_old a)ᴴ = -K_old a := fun a => by
    dsimp [K_old]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, siteOp_recK1_skew h₀ a,
      kronecker_neg_left]
  have hK_new_skew : ∀ a : Fin k, (K_new a)ᴴ = -K_new a := fun a => by
    dsimp [K_new]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hK_old_skew a, kronecker_neg_left]
  have hgen_old : G_old' * (mixState p (oldState h₀)).m + (mixState p (oldState h₀)).m * G_old'ᴴ =
      ∑ a : Fin k, (K_old a * (weightedMoment p (oldState h₀) (signCoord a)).mat -
        (weightedMoment p (oldState h₀) (signCoord a)).mat * K_old a) := by
    rw [mixState_mat, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
    have hstep : ∀ s : SignVec k,
        G_old' * (((p s : ℝ) : ℂ) • (oldState h₀ s).m) +
          (((p s : ℝ) : ℂ) • (oldState h₀ s).m) * G_old'ᴴ =
        ∑ a : Fin k, (K_old a * ((((p s : ℝ) * signCoord a s : ℝ) : ℂ) • (oldState h₀ s).m) -
          ((((p s : ℝ) * signCoord a s : ℝ) : ℂ) • (oldState h₀ s).m) * K_old a) := by
      intro s
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
      have hcomm := recDiagN'_comm hh₀ s
      have hkron : G_old' * (oldState h₀ s).m + (oldState h₀ s).m * G_old'ᴴ =
          ∑ a : Fin k, (signCoord a s : ℂ) •
            (K_old a * (oldState h₀ s).m - (oldState h₀ s).m * K_old a) := by
        dsimp only [G_old', K_old]
        change (recDiagN' k h₀ ⊗ₖ 1) * ((recState k h₀ s).m ⊗ₖ (τ_prev s).m) +
            ((recState k h₀ s).m ⊗ₖ (τ_prev s).m) * (recDiagN' k h₀ ⊗ₖ 1)ᴴ =
          ∑ a : Fin k, (signCoord a s : ℂ) •
            ((siteOp a (recK1 h₀) ⊗ₖ 1) * ((recState k h₀ s).m ⊗ₖ (τ_prev s).m) -
              ((recState k h₀ s).m ⊗ₖ (τ_prev s).m) * (siteOp a (recK1 h₀) ⊗ₖ 1))
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.add_kronecker, hcomm,
          kronecker_sum_left]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.smul_kronecker, kronecker_sub_left, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hkron, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, Complex.ofReal_mul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weightedMoment_mat, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
  have hgen_new : G_new' * (mixState p (newState h₀)).m + (mixState p (newState h₀)).m * G_new'ᴴ =
      ∑ a : Fin k, (K_new a * (weightedMoment p (newState h₀) (signCoord a)).mat -
        (weightedMoment p (newState h₀) (signCoord a)).mat * K_new a) := by
    rw [mixState_mat, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
    have hstep : ∀ s : SignVec k,
        G_new' * (((p s : ℝ) : ℂ) • (newState h₀ s).m) +
          (((p s : ℝ) : ℂ) • (newState h₀ s).m) * G_new'ᴴ =
        ∑ a : Fin k, (K_new a * ((((p s : ℝ) * signCoord a s : ℝ) : ℂ) • (newState h₀ s).m) -
          ((((p s : ℝ) * signCoord a s : ℝ) : ℂ) • (newState h₀ s).m) * K_new a) := by
      intro s
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
      have hcomm := recDiagN'_comm hh₀ s
      have hkron : G_new' * (newState h₀ s).m + (newState h₀ s).m * G_new'ᴴ =
          ∑ a : Fin k, (signCoord a s : ℂ) •
            (K_new a * (newState h₀ s).m - (newState h₀ s).m * K_new a) := by
        dsimp only [G_new', G_old', K_new, K_old]
        change ((recDiagN' k h₀ ⊗ₖ 1) ⊗ₖ 1) * (((recState k h₀ s).m ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B s).m) +
            (((recState k h₀ s).m ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B s).m) * ((recDiagN' k h₀ ⊗ₖ 1) ⊗ₖ 1)ᴴ =
          ∑ a : Fin k, (signCoord a s : ℂ) •
            (((siteOp a (recK1 h₀) ⊗ₖ 1) ⊗ₖ 1) * (((recState k h₀ s).m ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B s).m) -
              (((recState k h₀ s).m ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B s).m) * ((siteOp a (recK1 h₀) ⊗ₖ 1) ⊗ₖ 1))
        simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, ← Matrix.add_kronecker, hcomm, kronecker_sum_left]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Matrix.smul_kronecker, kronecker_sub_left]
      rw [hkron, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, Complex.ofReal_mul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weightedMoment_mat, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
  -- Apply controlled_entropy_deriv_sum to newState and oldState
  have hd_new := controlled_entropy_deriv_sum p newState G_new G_new' h₀ hG_new_0 hG_new_deriv
    (Filter.Eventually.of_forall hnew_cong) signCoord K_new hK_new_skew hgen_new
  have hd_old := controlled_entropy_deriv_sum p oldState G_old G_old' h₀ hG_old_0 hG_old_deriv
    (Filter.Eventually.of_forall hold_cong) signCoord K_old hK_old_skew hgen_old
  have hd_I : HasDerivAt (fun h => condInfoJ p (oldState h) τ_B)
      (Real.pi * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∑ a : Fin k, pairInner p (newState h₀)
          (J_theta θ (optPred p (newState h₀) θ (signCoord a))) (J_theta_prime θ (K_new a))) -
       Real.pi * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∑ a : Fin k, pairInner p (oldState h₀)
          (J_theta θ (optPred p (oldState h₀) θ (signCoord a))) (J_theta_prime θ (K_old a)))) h₀ :=
    (hd_new.sub hd_old).sub_const (∑ s : SignVec k, (p s : ℝ) * Sᵥₙ (τ_B s))
  -- Combine the two integrals into pairInner (predDiff ...) (J'_θ K_new)
  have hcont_new : IntervalIntegrable (fun θ : ℝ => ∑ a : Fin k, pairInner p (newState h₀)
      (J_theta θ (optPred p (newState h₀) θ (signCoord a))) (J_theta_prime θ (K_new a)))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    intervalIntegrable_finsetSum Finset.univ _ fun a _ => by
      simp_rw [pairInner_J_theta_J_theta_prime p (newState h₀) _ _ (K_new a) (hK_new_skew a)]
      exact ((Real.continuous_sin.mul Real.continuous_cos).mul
        (Complex.continuous_re.comp ((continuous_const.mul
          ((continuous_const.mul (optPred_continuous p (newState h₀) (signCoord a))).sub
            ((optPred_continuous p (newState h₀) (signCoord a)).mul continuous_const))).matrix_trace))).intervalIntegrable _ _
  have hcont_old : IntervalIntegrable (fun θ : ℝ => ∑ a : Fin k, pairInner p (oldState h₀)
      (J_theta θ (optPred p (oldState h₀) θ (signCoord a))) (J_theta_prime θ (K_old a)))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    intervalIntegrable_finsetSum Finset.univ _ fun a _ => by
      simp_rw [pairInner_J_theta_J_theta_prime p (oldState h₀) _ _ (K_old a) (hK_old_skew a)]
      exact ((Real.continuous_sin.mul Real.continuous_cos).mul
        (Complex.continuous_re.comp ((continuous_const.mul
          ((continuous_const.mul (optPred_continuous p (oldState h₀) (signCoord a))).sub
            ((optPred_continuous p (oldState h₀) (signCoord a)).mul continuous_const))).matrix_trace))).intervalIntegrable _ _
  have hI'_eq :
      Real.pi * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∑ a : Fin k, pairInner p (newState h₀)
          (J_theta θ (optPred p (newState h₀) θ (signCoord a))) (J_theta_prime θ (K_new a))) -
      Real.pi * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∑ a : Fin k, pairInner p (oldState h₀)
          (J_theta θ (optPred p (oldState h₀) θ (signCoord a))) (J_theta_prime θ (K_old a))) =
      Real.pi * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∑ a : Fin k, pairInner p (newState h₀)
          (predDiff p (oldState h₀) τ_B θ (signCoord a)) (J_theta_prime θ (K_new a))) := by
    rw [← mul_sub, ← mul_sub, ← intervalIntegral.integral_sub hcont_new hcont_old]
    congr 2
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hlift_old : pairInner p (oldState h₀)
        (J_theta θ (optPred p (oldState h₀) θ (signCoord a))) (J_theta_prime θ (K_old a)) =
        pairInner p (newState h₀)
          (J_theta θ (optPred p (oldState h₀) θ (signCoord a) ⊗ₖ (1 : Matrix dB dB ℂ)))
          (J_theta_prime θ (K_new a)) := by
      have h1 : J_theta θ (optPred p (oldState h₀) θ (signCoord a) ⊗ₖ (1 : Matrix dB dB ℂ)) =
          fun s : SignVec k => ((J_theta θ (optPred p (oldState h₀) θ (signCoord a)) s).1 ⊗ₖ (1 : Matrix dB dB ℂ),
                    (J_theta θ (optPred p (oldState h₀) θ (signCoord a)) s).2 ⊗ₖ (1 : Matrix dB dB ℂ)) := by
        funext s; simp [J_theta, Matrix.conjTranspose_kronecker, Matrix.smul_kronecker]
      have h2 : J_theta_prime θ (K_new a) =
          fun s : SignVec k => ((J_theta_prime θ (K_old a) s).1 ⊗ₖ (1 : Matrix dB dB ℂ),
                    (J_theta_prime θ (K_old a) s).2 ⊗ₖ (1 : Matrix dB dB ℂ)) := by
        funext s; simp [J_theta_prime, K_new, Matrix.smul_kronecker]
      rw [h1, h2, pairInner_tensor_right]
      congr 1; funext s; exact (MState.traceRight_prod_eq (oldState h₀ s) (τ_B s)).symm
    rw [hlift_old, ← pairInner_sub_left]
    congr 1
    funext s
    simp only [predDiff, J_theta, Matrix.conjTranspose_sub, smul_sub]
    rfl
  -- Pointwise lower bound for every θ ∈ [0, π/2] and every site a : Fin k
  have hpointwise : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ∀ a : Fin k,
      pairNormSq p (newState h₀) (predDiff p (oldState h₀) τ_B θ (signCoord a)) ≤
        -pairInner p (newState h₀) (predDiff p (oldState h₀) τ_B θ (signCoord a))
          (J_theta_prime θ (K_new a)) := by
    intro θ hθ a
    let L_old : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ :=
      siteOp a (recL1 h₀) ⊗ₖ (1 : Matrix d_prev d_prev ℂ)
    let L_new : Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
      L_old ⊗ₖ (1 : Matrix dB dB ℂ)
    let Z_new : SignVec k → Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ ×
        Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
      fun s => ((Real.sin θ : ℂ) • (L_new - (signCoord a s : ℂ) • 1),
                (Real.cos θ : ℂ) • (L_new - (signCoord a s : ℂ) • 1))
    -- Zero-norm error Z_new on newState h₀
    have hZ_zero : pairNormSq p (newState h₀) Z_new = 0 := by
      have hkill : ∀ s : SignVec k, (L_new - (signCoord a s : ℂ) • 1) * (newState h₀ s).m = 0 := by
        intro s
        dsimp [L_new, L_old, newState, oldState]
        change ((siteOp a (recL1 h₀) ⊗ₖ 1) ⊗ₖ 1 - (signCoord a s : ℂ) • 1) *
            (((recState k h₀ s).m ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B s).m) = 0
        rw [← Matrix.one_kronecker_one (α := ℂ), ← Matrix.one_kronecker_one (α := ℂ),
          ← Matrix.smul_kronecker, ← Matrix.smul_kronecker, ← kronecker_sub_left,
          ← kronecker_sub_left, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          siteOp_recL1_eigen hh₀ s a, Matrix.zero_kronecker, Matrix.zero_kronecker]
      have hterm0 : ∀ (s : SignVec k) (c : ℂ),
          ((newState h₀ s).m * (c • (L_new - (signCoord a s : ℂ) • 1))ᴴ *
            (c • (L_new - (signCoord a s : ℂ) • 1))).trace = (0 : ℂ) := by
        intro s c
        calc ((newState h₀ s).m * (c • (L_new - (signCoord a s : ℂ) • 1))ᴴ *
                (c • (L_new - (signCoord a s : ℂ) • 1))).trace
            = ((c • (L_new - (signCoord a s : ℂ) • 1)) * (newState h₀ s).m *
                (c • (L_new - (signCoord a s : ℂ) • 1))ᴴ).trace := by
                  rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = (0 : ℂ) := by rw [Matrix.smul_mul, hkill s, smul_zero, Matrix.zero_mul, Matrix.trace_zero]
      unfold pairNormSq pairInner
      refine Finset.sum_eq_zero fun s _ => ?_
      change (p s : ℝ) *
        (((newState h₀ s).m * ((Real.sin θ : ℂ) • (L_new - (signCoord a s : ℂ) • 1))ᴴ *
            ((Real.sin θ : ℂ) • (L_new - (signCoord a s : ℂ) • 1))).trace.re +
          ((newState h₀ s).m * ((Real.cos θ : ℂ) • (L_new - (signCoord a s : ℂ) • 1))ᴴ *
            ((Real.cos θ : ℂ) • (L_new - (signCoord a s : ℂ) • 1))).trace.re) = 0
      rw [hterm0 s (Real.sin θ : ℂ), hterm0 s (Real.cos θ : ℂ), Complex.zero_re, add_zero, mul_zero]
    -- Exact identity: 2 sin θ cos θ J'_θ(K_new a) = J_θ(L_new + 2 cos² θ K_new a) - J_θ(χ_a I) - Z_new
    let Q_old : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ :=
      L_old + (((2 * (Real.cos θ) ^ 2 : ℝ) : ℂ) • K_old a)
    have hK_diff : (2 : ℂ) • K_new a = L_newᴴ - L_new := by
      have h2 : (2 : ℂ) • siteOp a (recK1 h₀) = (siteOp a (recL1 h₀))ᴴ - siteOp a (recL1 h₀) := by
        rw [siteOp_conjTranspose]
        ext x y
        simp only [siteOp, recK1, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
        split_ifs
        · push_cast; ring
        · simp
      dsimp [K_new, K_old, L_new, L_old]
      rw [← Matrix.smul_kronecker, ← Matrix.smul_kronecker, h2, kronecker_sub_left,
        kronecker_sub_left, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_one]
    let W_diff : SignVec k → Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ ×
        Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
      fun s => ((J_theta θ (Q_old ⊗ₖ (1 : Matrix dB dB ℂ)) s).1 - (J_theta_target θ (signCoord a) s).1,
                (J_theta θ (Q_old ⊗ₖ (1 : Matrix dB dB ℂ)) s).2 - (J_theta_target θ (signCoord a) s).2)
    have hvec_id :
        (fun s => (((2 * Real.sin θ * Real.cos θ : ℝ) : ℂ) • (J_theta_prime θ (K_new a) s).1,
                   ((2 * Real.sin θ * Real.cos θ : ℝ) : ℂ) • (J_theta_prime θ (K_new a) s).2)) =
        fun s => ((W_diff s).1 - (Z_new s).1, (W_diff s).2 - (Z_new s).2) := by
      funext s
      have hQ_kron : Q_old ⊗ₖ (1 : Matrix dB dB ℂ) =
          L_new + (((2 * (Real.cos θ) ^ 2 : ℝ) : ℂ) • K_new a) := by
        dsimp [Q_old, L_new, K_new]
        rw [Matrix.add_kronecker, Matrix.smul_kronecker]
      ext i j <;>
        simp only [W_diff, J_theta_prime, J_theta, J_theta_target, Z_new, hQ_kron,
          Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hK_new_skew a,
          Complex.star_def, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Complex.ofReal_mul,
          Complex.ofReal_pow, Complex.ofReal_ofNat, map_mul, map_pow, map_ofNat, Complex.conj_ofReal]
      · ring
      · have hKd := congrFun₂ hK_diff i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hKd
        have hsc : ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) = 1 := by
          exact_mod_cast Real.sin_sq_add_cos_sq θ
        linear_combination (Real.cos θ : ℂ) * K_new a i j * 2 * hsc + (Real.cos θ : ℂ) * hKd
    -- Pair with D_j(χ_a) = predDiff
    have h2ab_eq :
        (2 * Real.sin θ * Real.cos θ) *
          pairInner p (newState h₀) (predDiff p (oldState h₀) τ_B θ (signCoord a))
            (J_theta_prime θ (K_new a)) =
        -pairNormSq p (newState h₀) (predDiff p (oldState h₀) τ_B θ (signCoord a)) := by
      rw [← pairInner_smul_right, hvec_id, pairInner_sub_right,
        pairInner_symm _ _ _ Z_new, pairInner_eq_zero_of_normSq_zero p (newState h₀) hZ_zero,
        sub_zero]
      dsimp only [W_diff]
      rw [pairInner_sub_right,
        pairInner_predDiff_old_eq_zero p (oldState h₀) τ_B θ (signCoord a) Q_old, zero_sub]
      -- Show pairInner D_j (J_θ(χ_a I)) = pairNormSq D_j
      let Pnew := optPred p (newState h₀) θ (signCoord a)
      let Pold := optPred p (oldState h₀) θ (signCoord a)
      let Rnew : SignVec k → Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ ×
          Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
        fun s => ((J_theta_target θ (signCoord a) s).1 - (J_theta θ Pnew s).1,
                  (J_theta_target θ (signCoord a) s).2 - (J_theta θ Pnew s).2)
      have htar_decomp : J_theta_target θ (signCoord a) =
          fun s => ((Rnew s).1 + (J_theta θ Pnew s).1, (Rnew s).2 + (J_theta θ Pnew s).2) := by
        funext s; simp [Rnew]
      have hPnew_decomp : J_theta θ Pnew =
          fun s => ((predDiff p (oldState h₀) τ_B θ (signCoord a) s).1 +
                      (J_theta θ (Pold ⊗ₖ (1 : Matrix dB dB ℂ)) s).1,
                    (predDiff p (oldState h₀) τ_B θ (signCoord a) s).2 +
                      (J_theta θ (Pold ⊗ₖ (1 : Matrix dB dB ℂ)) s).2) := by
        funext s
        simp only [predDiff, J_theta, Pnew, Pold, Matrix.conjTranspose_sub, smul_sub]
        ext <;> simp [newState]
      rw [htar_decomp, pairInner_add_right, pairInner_symm _ _ _ Rnew,
        show pairInner p (newState h₀) Rnew (predDiff p (oldState h₀) τ_B θ (signCoord a)) = 0 from
          (adjoint_pair_normal_eq p (newState h₀) θ (signCoord a)).2.1 _,
        zero_add, hPnew_decomp, pairInner_add_right,
        pairInner_predDiff_old_eq_zero p (oldState h₀) τ_B θ (signCoord a) Pold, add_zero]
      rfl
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h2ab_le1 : 2 * Real.sin θ * Real.cos θ ≤ 1 := by
      nlinarith [sq_nonneg (Real.sin θ - Real.cos θ), Real.sin_sq_add_cos_sq θ]
    have h2ab_nn : 0 ≤ 2 * Real.sin θ * Real.cos θ := by positivity
    by_cases h2ab0 : 2 * Real.sin θ * Real.cos θ = 0
    · rw [h2ab0, zero_mul] at h2ab_eq
      have hnorm0 : pairNormSq p (newState h₀) (predDiff p (oldState h₀) τ_B θ (signCoord a)) = 0 := by
        linarith
      rw [hnorm0, pairInner_eq_zero_of_normSq_zero p (newState h₀) hnorm0, neg_zero]
    · have h2ab_pos : 0 < 2 * Real.sin θ * Real.cos θ := lt_of_le_of_ne h2ab_nn (Ne.symm h2ab0)
      have hnn := pairNormSq_nonneg p (newState h₀) (predDiff p (oldState h₀) τ_B θ (signCoord a))
      have hval : -pairInner p (newState h₀) (predDiff p (oldState h₀) τ_B θ (signCoord a))
            (J_theta_prime θ (K_new a)) =
          pairNormSq p (newState h₀) (predDiff p (oldState h₀) τ_B θ (signCoord a)) /
            (2 * Real.sin θ * Real.cos θ) := by
        rw [eq_div_iff h2ab_pos.ne']
        linarith
      rw [hval, le_div_iff₀ h2ab_pos]
      nlinarith
  -- Integrate pointwise bound over [0, π/2]
  have hcont_normSq : IntervalIntegrable (fun θ : ℝ => ∑ a : Fin k,
      pairNormSq p (newState h₀) (predDiff p (oldState h₀) τ_B θ (signCoord a)))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    intervalIntegrable_finsetSum Finset.univ _ fun a _ => by
      dsimp only [newState]
      simp_rw [pairNormSq_predDiff_eq_sub]
      have h1 : Continuous (fun θ : ℝ => pairNormSq p (oldState h₀)
          (fun s => ((J_theta_target θ (signCoord a) s).1 - (J_theta θ (optPred p (oldState h₀) θ (signCoord a)) s).1,
                     (J_theta_target θ (signCoord a) s).2 - (J_theta θ (optPred p (oldState h₀) θ (signCoord a)) s).2))) := by
        have heq := funext fun θ => (adjoint_pair_normal_eq p (oldState h₀) θ (signCoord a)).2.2.1
        rw [heq]
        exact continuous_const.sub (Complex.continuous_re.comp
          ((continuous_const.mul (optPred_continuous p (oldState h₀) (signCoord a))).matrix_trace))
      have h2 : Continuous (fun θ : ℝ => pairNormSq p (newState h₀)
          (fun s => ((J_theta_target θ (signCoord a) s).1 - (J_theta θ (optPred p (newState h₀) θ (signCoord a)) s).1,
                     (J_theta_target θ (signCoord a) s).2 - (J_theta θ (optPred p (newState h₀) θ (signCoord a)) s).2))) := by
        have heq := funext fun θ => (adjoint_pair_normal_eq p (newState h₀) θ (signCoord a)).2.2.1
        rw [heq]
        exact continuous_const.sub (Complex.continuous_re.comp
          ((continuous_const.mul (optPred_continuous p (newState h₀) (signCoord a))).matrix_trace))
      exact (h1.sub h2).intervalIntegrable _ _
  have hcont_neg_inner : IntervalIntegrable (fun θ : ℝ =>
      -∑ a : Fin k, pairInner p (newState h₀)
        (predDiff p (oldState h₀) τ_B θ (signCoord a)) (J_theta_prime θ (K_new a)))
      MeasureTheory.volume 0 (Real.pi / 2) := by
    have heq : (fun θ : ℝ => -∑ a : Fin k, pairInner p (newState h₀)
          (predDiff p (oldState h₀) τ_B θ (signCoord a)) (J_theta_prime θ (K_new a))) =
        fun θ => -(∑ a : Fin k, pairInner p (newState h₀)
            (J_theta θ (optPred p (newState h₀) θ (signCoord a))) (J_theta_prime θ (K_new a)) -
          ∑ a : Fin k, pairInner p (oldState h₀)
            (J_theta θ (optPred p (oldState h₀) θ (signCoord a))) (J_theta_prime θ (K_old a))) := by
      funext θ; congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hlift_old : pairInner p (oldState h₀)
          (J_theta θ (optPred p (oldState h₀) θ (signCoord a))) (J_theta_prime θ (K_old a)) =
          pairInner p (newState h₀)
            (J_theta θ (optPred p (oldState h₀) θ (signCoord a) ⊗ₖ (1 : Matrix dB dB ℂ)))
            (J_theta_prime θ (K_new a)) := by
        have h1 : J_theta θ (optPred p (oldState h₀) θ (signCoord a) ⊗ₖ (1 : Matrix dB dB ℂ)) =
            fun s : SignVec k => ((J_theta θ (optPred p (oldState h₀) θ (signCoord a)) s).1 ⊗ₖ (1 : Matrix dB dB ℂ),
                      (J_theta θ (optPred p (oldState h₀) θ (signCoord a)) s).2 ⊗ₖ (1 : Matrix dB dB ℂ)) := by
          funext s; simp [J_theta, Matrix.conjTranspose_kronecker, Matrix.smul_kronecker]
        have h2 : J_theta_prime θ (K_new a) =
            fun s : SignVec k => ((J_theta_prime θ (K_old a) s).1 ⊗ₖ (1 : Matrix dB dB ℂ),
                      (J_theta_prime θ (K_old a) s).2 ⊗ₖ (1 : Matrix dB dB ℂ)) := by
          funext s; simp [J_theta_prime, K_new, Matrix.smul_kronecker]
        rw [h1, h2, pairInner_tensor_right]
        congr 1; funext s; exact (MState.traceRight_prod_eq (oldState h₀ s) (τ_B s)).symm
      rw [hlift_old, ← pairInner_sub_left]
      congr 1; funext s
      simp only [predDiff, J_theta, Matrix.conjTranspose_sub, smul_sub]
      rfl
    rw [heq]
    exact (hcont_new.sub hcont_old).neg
  have hint_mono := intervalIntegral.integral_mono_on (half_pos Real.pi_pos).le
    hcont_normSq hcont_neg_inner fun θ hθ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun a _ => hpointwise θ hθ a
  rw [intervalIntegral.integral_neg] at hint_mono
  refine ⟨_, hd_I.congr_deriv hI'_eq, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hint_mono (by positivity : 0 ≤ Real.pi * (2 / Real.pi))
    linarith
  · have hsum_eq : (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∑ a : Fin k, pairNormSq p (newState h₀) (predDiff p (oldState h₀) τ_B θ (signCoord a)) =
        ∑ a : Fin k, (pgmRisk p (oldState h₀) (signCoord a) - pgmRisk p (newState h₀) (signCoord a)) := by
      have hterm_int : ∀ a : Fin k, IntervalIntegrable (fun θ : ℝ =>
          pairNormSq p (newState h₀) (predDiff p (oldState h₀) τ_B θ (signCoord a)))
          MeasureTheory.volume 0 (Real.pi / 2) := fun a => by
        dsimp only [newState]
        simp_rw [pairNormSq_predDiff_eq_sub]
        have h1 : Continuous (fun θ : ℝ => pairNormSq p (oldState h₀)
            (fun s => ((J_theta_target θ (signCoord a) s).1 - (J_theta θ (optPred p (oldState h₀) θ (signCoord a)) s).1,
                       (J_theta_target θ (signCoord a) s).2 - (J_theta θ (optPred p (oldState h₀) θ (signCoord a)) s).2))) := by
          have heq := funext fun θ => (adjoint_pair_normal_eq p (oldState h₀) θ (signCoord a)).2.2.1
          rw [heq]
          exact continuous_const.sub (Complex.continuous_re.comp
            ((continuous_const.mul (optPred_continuous p (oldState h₀) (signCoord a))).matrix_trace))
        have h2 : Continuous (fun θ : ℝ => pairNormSq p (newState h₀)
            (fun s => ((J_theta_target θ (signCoord a) s).1 - (J_theta θ (optPred p (newState h₀) θ (signCoord a)) s).1,
                       (J_theta_target θ (signCoord a) s).2 - (J_theta θ (optPred p (newState h₀) θ (signCoord a)) s).2))) := by
          have heq := funext fun θ => (adjoint_pair_normal_eq p (newState h₀) θ (signCoord a)).2.2.1
          rw [heq]
          exact continuous_const.sub (Complex.continuous_re.comp
            ((continuous_const.mul (optPred_continuous p (newState h₀) (signCoord a))).matrix_trace))
        exact (h1.sub h2).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum fun a _ => hterm_int a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => two_kernels_predDiff_eq_sub_pgmRisk p (oldState h₀) τ_B (signCoord a)
    rw [← hsum_eq]
    have hmul := mul_le_mul_of_nonneg_left hint_mono (by positivity : 0 ≤ Real.pi * (2 / Real.pi))
    linarith

/-- **Bridge Integration-by-Parts Bound (`eq:bridge-integral`, `sec_information.tex:404–409`)**:
    Integrating `-I'_j(h) ≥ π ∑_a (V_{old,h}(χ_a) - V_{new,h}(χ_a))` against `3 h² dh` on `(0, 1]`
    gives `π ∑_a Γ_j(χ_a) ≤ 6 ∫_0^1 h I_j(h) dh ≤ 3 holevoInfo p τ_B`. -/
theorem record_h_bridge_bound {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k))
    (τ_prev : SignVec k → MState d_prev) (τ_B : SignVec k → MState dB) :
    let oldState : ℝ → SignVec k → MState (QubitVec k × d_prev) :=
      fun h s => recState k h s ⊗ᴹ τ_prev s
    let newState : ℝ → SignVec k → MState ((QubitVec k × d_prev) × dB) :=
      fun h s => oldState h s ⊗ᴹ τ_B s
    (Real.pi * ∑ a : Fin k, ∫ h in (0 : ℝ)..1,
      3 * h ^ 2 * (pgmRisk p (oldState h) (signCoord a) - pgmRisk p (newState h) (signCoord a)) ≤
      6 * ∫ h in (0 : ℝ)..1, h * condInfoJ p (oldState h) τ_B) ∧
    (6 * ∫ h in (0 : ℝ)..1, h * condInfoJ p (oldState h) τ_B ≤ 3 * holevoInfo p τ_B) := by
  intro oldState newState
  -- Continuity of oldState, newState, mixState, condInfoJ, and pgmRisk on (0, ∞)
  have hcont_old_s : ∀ s : SignVec k, Continuous (fun h : ℝ => (oldState h s).m) := fun s =>
    continuous_kronecker_const_right (τ_prev s).m (continuous_recState_mat k s)
  have hcont_new_s : ∀ s : SignVec k, Continuous (fun h : ℝ => (newState h s).m) := fun s =>
    continuous_kronecker_const_right (τ_B s).m (hcont_old_s s)
  have hcont_M_old : ∀ x : SignVec k → ℝ,
      Continuous (fun h : ℝ => (weightedMoment p (oldState h) x).mat) := fun x => by
    have heq : (fun h : ℝ => (weightedMoment p (oldState h) x).mat) =
        fun h => ∑ s : SignVec k, (((p s : ℝ) * x s : ℝ) : ℂ) • (oldState h s).m :=
      funext fun h => weightedMoment_mat p (oldState h) x
    rw [heq]
    exact continuous_finsetSum Finset.univ fun s _ =>
      continuous_matrix_smul_const (((p s : ℝ) * x s : ℝ) : ℂ) (hcont_old_s s)
  have hcont_M_new : ∀ x : SignVec k → ℝ,
      Continuous (fun h : ℝ => (weightedMoment p (newState h) x).mat) := fun x => by
    have heq : (fun h : ℝ => (weightedMoment p (newState h) x).mat) =
        fun h => ∑ s : SignVec k, (((p s : ℝ) * x s : ℝ) : ℂ) • (newState h s).m :=
      funext fun h => weightedMoment_mat p (newState h) x
    rw [heq]
    exact continuous_finsetSum Finset.univ fun s _ =>
      continuous_matrix_smul_const (((p s : ℝ) * x s : ℝ) : ℂ) (hcont_new_s s)
  have hcont_inv_old : ContinuousOn (fun h => invSqrtMat (mixState p (oldState h))) (Set.Ioi 0) := by
    let G : ℝ → Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ :=
      fun h => recDiagN k h 1 ⊗ₖ (1 : Matrix d_prev d_prev ℂ)
    refine continuousOn_invSqrtMat_of_congruence (fun h => mixState p (oldState h)) G (Set.Ioi 0) 1
      (by dsimp [G]; rw [recDiagN_self k zero_lt_one, Matrix.one_kronecker_one]) ?_ ?_ ?_
    · exact (continuous_kronecker_const_right (1 : Matrix d_prev d_prev ℂ) (continuous_recDiagN k 1)).continuousOn
    · intro h hh
      have hdiag : G h = Matrix.diagonal (fun i : QubitVec k × d_prev => recDiagN k h 1 i.1 i.1) := by
        ext i j
        simp only [G, Matrix.kroneckerMap_apply, recDiagN, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases h1 : i.1 = j.1
        · by_cases h2 : i.2 = j.2
          · have hp : i = j := Prod.ext h1 h2
            simp [hp]
          · have hp : i ≠ j := fun hc => h2 (congrArg Prod.snd hc)
            simp [h2, hp]
        · have hp : i ≠ j := fun hc => h1 (congrArg Prod.fst hc)
          simp [h1, hp]
      rw [hdiag, Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      unfold recDiagN
      rw [Matrix.diagonal_apply_eq]
      refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
      unfold recDiag1; simp only [Matrix.diagonal_apply_eq]
      split_ifs
      · exact Complex.ofReal_ne_zero.mpr (div_pos (recC_pos h) (recC_pos 1)).ne'
      · exact Complex.ofReal_ne_zero.mpr (div_pos (recD_pos hh) (recD_pos zero_lt_one)).ne'
    · intro h _
      rw [mixState_mat, mixState_mat, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      dsimp only [G]
      change (recState k h s).m ⊗ₖ (τ_prev s).m =
        (recDiagN k h 1 ⊗ₖ 1) * ((recState k 1 s).m ⊗ₖ (τ_prev s).m) * (recDiagN k h 1 ⊗ₖ 1)ᴴ
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← recDiagN_congruence k zero_lt_one h s]
  have hcont_inv_new : ContinuousOn (fun h => invSqrtMat (mixState p (newState h))) (Set.Ioi 0) := by
    let G : ℝ → Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
      fun h => (recDiagN k h 1 ⊗ₖ (1 : Matrix d_prev d_prev ℂ)) ⊗ₖ (1 : Matrix dB dB ℂ)
    refine continuousOn_invSqrtMat_of_congruence (fun h => mixState p (newState h)) G (Set.Ioi 0) 1
      (by dsimp [G]; rw [recDiagN_self k zero_lt_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]) ?_ ?_ ?_
    · exact (continuous_kronecker_const_right (1 : Matrix dB dB ℂ)
        (continuous_kronecker_const_right (1 : Matrix d_prev d_prev ℂ) (continuous_recDiagN k 1))).continuousOn
    · intro h hh
      have hdiag : G h = Matrix.diagonal (fun i : (QubitVec k × d_prev) × dB => recDiagN k h 1 i.1.1 i.1.1) := by
        ext i j
        simp only [G, Matrix.kroneckerMap_apply, recDiagN, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases h1 : i.1.1 = j.1.1
        · by_cases h2 : i.1.2 = j.1.2
          · by_cases h3 : i.2 = j.2
            · have hp : i = j := Prod.ext (Prod.ext h1 h2) h3
              simp [hp]
            · have hp : i ≠ j := fun hc => h3 (congrArg Prod.snd hc)
              simp [h3, hp]
          · have hp : i ≠ j := fun hc => h2 (congrArg (fun p => p.1.2) hc)
            simp [h2, hp]
        · have hp : i ≠ j := fun hc => h1 (congrArg (fun p => p.1.1) hc)
          simp [h1, hp]
      rw [hdiag, Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      unfold recDiagN
      rw [Matrix.diagonal_apply_eq]
      refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
      unfold recDiag1; simp only [Matrix.diagonal_apply_eq]
      split_ifs
      · exact Complex.ofReal_ne_zero.mpr (div_pos (recC_pos h) (recC_pos 1)).ne'
      · exact Complex.ofReal_ne_zero.mpr (div_pos (recD_pos hh) (recD_pos zero_lt_one)).ne'
    · intro h _
      rw [mixState_mat, mixState_mat, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      dsimp only [G]
      change ((recState k h s).m ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B s).m =
        ((recDiagN k h 1 ⊗ₖ 1) ⊗ₖ 1) * (((recState k 1 s).m ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B s).m) *
          ((recDiagN k h 1 ⊗ₖ 1) ⊗ₖ 1)ᴴ
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, ← recDiagN_congruence k zero_lt_one h s]
  have hcont_Vold : ∀ x : SignVec k → ℝ, ContinuousOn (fun h => pgmRisk p (oldState h) x) (Set.Ioi 0) := by
    intro x
    have heq : (fun h => pgmRisk p (oldState h) x) = fun h => probExpect p (fun s => (x s) ^ 2) -
        ((weightedMoment p (oldState h) x).mat *
          (invSqrtMat (mixState p (oldState h)) * (weightedMoment p (oldState h) x).mat *
            invSqrtMat (mixState p (oldState h)))).trace.re :=
      funext fun h => pgmRisk_eq_sub_trace p (oldState h) x
    rw [heq]
    exact continuousOn_const.sub (Complex.continuous_re.comp_continuousOn
      (continuousOn_matrix_trace (continuousOn_matrix_mul (hcont_M_old x).continuousOn
        (continuousOn_matrix_mul (continuousOn_matrix_mul hcont_inv_old (hcont_M_old x).continuousOn)
          hcont_inv_old))))
  have hcont_Vnew : ∀ x : SignVec k → ℝ, ContinuousOn (fun h => pgmRisk p (newState h) x) (Set.Ioi 0) := by
    intro x
    have heq : (fun h => pgmRisk p (newState h) x) = fun h => probExpect p (fun s => (x s) ^ 2) -
        ((weightedMoment p (newState h) x).mat *
          (invSqrtMat (mixState p (newState h)) * (weightedMoment p (newState h) x).mat *
            invSqrtMat (mixState p (newState h)))).trace.re :=
      funext fun h => pgmRisk_eq_sub_trace p (newState h) x
    rw [heq]
    exact continuousOn_const.sub (Complex.continuous_re.comp_continuousOn
      (continuousOn_matrix_trace (continuousOn_matrix_mul (hcont_M_new x).continuousOn
        (continuousOn_matrix_mul (continuousOn_matrix_mul hcont_inv_new (hcont_M_new x).continuousOn)
          hcont_inv_new))))
  have hcont_I : Continuous (fun h : ℝ => condInfoJ p (oldState h) τ_B) := by
    unfold condInfoJ
    have hc1 : Continuous (fun h : ℝ => mixState p (newState h)) := by
      rw [MState.toMat_IsEmbedding.continuous_iff]
      refine Continuous.subtype_mk ?_ _
      change Continuous (fun h : ℝ => (mixState p (newState h)).m)
      have heq : (fun h : ℝ => (mixState p (newState h)).m) =
          fun h => ∑ s : SignVec k, ((p s : ℝ) : ℂ) • (newState h s).m :=
        funext fun h => mixState_mat p (newState h)
      rw [heq]
      exact continuous_finsetSum Finset.univ fun s _ =>
        continuous_matrix_smul_const ((p s : ℝ) : ℂ) (hcont_new_s s)
    have hc2 : Continuous (fun h : ℝ => mixState p (oldState h)) := by
      rw [MState.toMat_IsEmbedding.continuous_iff]
      refine Continuous.subtype_mk ?_ _
      change Continuous (fun h : ℝ => (mixState p (oldState h)).m)
      have heq : (fun h : ℝ => (mixState p (oldState h)).m) =
          fun h => ∑ s : SignVec k, ((p s : ℝ) : ℂ) • (oldState h s).m :=
        funext fun h => mixState_mat p (oldState h)
      rw [heq]
      exact continuous_finsetSum Finset.univ fun s _ =>
        continuous_matrix_smul_const ((p s : ℝ) : ℂ) (hcont_old_s s)
    exact ((Sᵥₙ_continuous.comp hc1).sub (Sᵥₙ_continuous.comp hc2)).sub continuous_const
  let g : Fin k → ℝ → ℝ := fun a h =>
    3 * h ^ 2 * (pgmRisk p (oldState h) (signCoord a) - pgmRisk p (newState h) (signCoord a))
  have hg_cont : ∀ a : Fin k, ContinuousOn (g a) (Set.Ioi 0) := fun a =>
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul
      ((hcont_Vold (signCoord a)).sub (hcont_Vnew (signCoord a)))
  have hg_int : ∀ a : Fin k, IntervalIntegrable (g a) MeasureTheory.volume 0 1 := by
    intro a
    refine intervalIntegrable_of_continuousOn_Ioc_bounded
      ((hg_cont a).mono fun h hh => hh.1) (C := 3) fun h hh => ?_
    have hE1 : probExpect p (fun s => (signCoord a s) ^ 2) = 1 := by
      unfold probExpect; simp_rw [signCoord_sq, mul_one]; exact p.normalized
    have hV1_nn := pgmRisk_nonneg p (oldState h) (signCoord a)
    have hV2_nn := pgmRisk_nonneg p (newState h) (signCoord a)
    have hV1_le : pgmRisk p (oldState h) (signCoord a) ≤ 1 := hE1 ▸ pgmRisk_le_expect_sq _ _ _
    have hV2_le : pgmRisk p (newState h) (signCoord a) ≤ 1 := hE1 ▸ pgmRisk_le_expect_sq _ _ _
    have hh2_le : h ^ 2 ≤ 1 := by nlinarith [hh.1, hh.2]
    rw [Real.norm_eq_abs, abs_le]
    dsimp [g]
    constructor <;> nlinarith [sq_nonneg h]
  have hG_int : IntervalIntegrable (fun h => ∑ a : Fin k, g a h) MeasureTheory.volume 0 1 :=
    intervalIntegrable_finsetSum Finset.univ g fun a _ => hg_int a
  have hI_int : IntervalIntegrable (fun h => h * condInfoJ p (oldState h) τ_B) MeasureTheory.volume 0 1 :=
    (continuous_id.mul hcont_I).intervalIntegrable 0 1
  -- Integration by parts on [ε, 1] via monotonicity of F(h) (zero integrability of I' needed!)
  have heps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Real.pi * (∫ h in ε..1, ∑ a : Fin k, g a h) ≤
        6 * (∫ h in ε..1, h * condInfoJ p (oldState h) τ_B) + 3 * ε ^ 2 * holevoInfo p τ_B := by
    intro ε hε0 hε1
    let Gsum : ℝ → ℝ := fun h => ∑ a : Fin k, g a h
    let F : ℝ → ℝ := fun h =>
      Real.pi * (∫ u in ε..h, Gsum u) + 3 * h ^ 2 * condInfoJ p (oldState h) τ_B -
        6 * (∫ u in ε..h, u * condInfoJ p (oldState u) τ_B)
    have hGsum_cont : ContinuousOn Gsum (Set.Icc ε 1) :=
      continuousOn_finsetSum Finset.univ fun a _ =>
        (hg_cont a).mono fun h hh => lt_of_lt_of_le hε0 hh.1
    have hF_deriv : ∀ h ∈ Set.Icc ε 1, ∃ F' : ℝ, HasDerivWithinAt F F' (Set.Icc ε 1) h ∧ F' ≤ 0 := by
      intro h hh
      have hh_pos : 0 < h := lt_of_lt_of_le hε0 hh.1
      obtain ⟨I', hI'_deriv, _, hI'_le⟩ := record_h_derivative_immsse p τ_prev τ_B hh_pos
      have hG_contAt : ContinuousAt Gsum h :=
        (continuousOn_finsetSum Finset.univ fun a _ => hg_cont a).continuousAt (Ioi_mem_nhds hh_pos)
      have hd1 : HasDerivAt (fun x => ∫ u in ε..x, Gsum u) (Gsum h) h :=
        intervalIntegral.integral_hasDerivAt_right
          ((continuousOn_finsetSum Finset.univ fun a _ => hg_cont a).mono
            (fun u hu => by
              rw [Set.uIcc_of_le hh.1] at hu; exact lt_of_lt_of_le hε0 hu.1)).intervalIntegrable
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
            (continuousOn_finsetSum Finset.univ fun a _ => hg_cont a) h hh_pos) hG_contAt
      have hd2 : HasDerivAt (fun x => 3 * x ^ 2 * condInfoJ p (oldState x) τ_B)
          (6 * h * condInfoJ p (oldState h) τ_B + 3 * h ^ 2 * I') h := by
        have h3h2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (6 * h) h := by
          have := ((hasDerivAt_id h).pow 2).const_mul (3 : ℝ)
          refine this.congr_deriv ?_; dsimp only [id]; ring
        exact h3h2.mul hI'_deriv
      have hmul_I_cont : Continuous (fun u : ℝ => u * condInfoJ p (oldState u) τ_B) :=
        continuous_id.mul hcont_I
      have hd3 : HasDerivAt (fun x => ∫ u in ε..x, u * condInfoJ p (oldState u) τ_B)
          (h * condInfoJ p (oldState h) τ_B) h :=
        intervalIntegral.integral_hasDerivAt_right
          (hmul_I_cont.intervalIntegrable (μ := MeasureTheory.volume) ε h)
          (hmul_I_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds h))
          hmul_I_cont.continuousAt
      have hdF : HasDerivAt F
          (Real.pi * Gsum h + (6 * h * condInfoJ p (oldState h) τ_B + 3 * h ^ 2 * I') -
            6 * (h * condInfoJ p (oldState h) τ_B)) h :=
        ((hd1.const_mul Real.pi).add hd2).sub (hd3.const_mul 6)
      refine ⟨_, hdF.hasDerivWithinAt, ?_⟩
      have hGsum_eq : Gsum h = 3 * h ^ 2 * ∑ a : Fin k,
          (pgmRisk p (oldState h) (signCoord a) - pgmRisk p (newState h) (signCoord a)) := by
        dsimp [Gsum, g]; rw [Finset.mul_sum]
      rw [hGsum_eq]
      nlinarith [sq_nonneg h, hI'_le]
    have hF_anti : AntitoneOn F (Set.Icc ε 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc ε 1) ?_ ?_ ?_
      · intro h hh
        obtain ⟨_, hd, _⟩ := hF_deriv h hh
        exact hd.continuousWithinAt
      · intro h hh
        rw [interior_Icc] at hh
        obtain ⟨F', hd, _⟩ := hF_deriv h ⟨hh.1.le, hh.2.le⟩
        exact (hd.mono interior_subset).differentiableWithinAt
      · intro h hh
        rw [interior_Icc] at hh
        obtain ⟨F', hd, hle⟩ := hF_deriv h ⟨hh.1.le, hh.2.le⟩
        have hda : HasDerivAt F F' h :=
          hd.hasDerivAt (Icc_mem_nhds hh.1 hh.2)
        rw [hda.deriv]
        exact hle
    have hF_le : F 1 ≤ F ε := hF_anti ⟨le_rfl, hε1.le⟩ ⟨hε1.le, le_rfl⟩ hε1.le
    dsimp [F] at hF_le
    simp only [intervalIntegral.integral_same, mul_zero, zero_add, sub_zero] at hF_le
    have hI1_nn : 0 ≤ condInfoJ p (oldState 1) τ_B := condInfoJ_nonneg p (oldState 1) τ_B
    have hIε_le : condInfoJ p (oldState ε) τ_B ≤ holevoInfo p τ_B :=
      condInfoJ_le_holevoInfo p (oldState ε) τ_B
    nlinarith [sq_nonneg ε]
  -- Take ε → 0⁺
  refine ⟨?_, ?_⟩
  · rw [← intervalIntegral.integral_finsetSum fun a _ => hg_int a]
    have hlimL : Filter.Tendsto (fun ε : ℝ => Real.pi * ∫ h in ε..1, ∑ a : Fin k, g a h)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.pi * ∫ h in (0 : ℝ)..1, ∑ a : Fin k, g a h)) := by
      have hsub : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
          ∫ h in ε..1, ∑ a : Fin k, g a h =
            (∫ h in (0 : ℝ)..1, ∑ a : Fin k, g a h) - ∫ h in (0 : ℝ)..ε, ∑ a : Fin k, g a h := by
        intro ε hε
        have h1 : IntervalIntegrable (fun h => ∑ a : Fin k, g a h) MeasureTheory.volume 0 ε :=
          hG_int.mono_set (by rw [Set.uIcc_of_le hε.1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Set.Icc_subset_Icc_right hε.2)
        have h2 : IntervalIntegrable (fun h => ∑ a : Fin k, g a h) MeasureTheory.volume ε 1 :=
          hG_int.mono_set (by rw [Set.uIcc_of_le hε.2, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Set.Icc_subset_Icc_left hε.1)
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hcont_prim : ContinuousOn (fun ε => ∫ h in (0 : ℝ)..ε, ∑ a : Fin k, g a h) (Set.Icc 0 1) := by
        rw [← Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact intervalIntegral.continuousOn_primitive_interval' hG_int Set.left_mem_uIcc
      have hprim0 : Filter.Tendsto (fun ε => ∫ h in (0 : ℝ)..ε, ∑ a : Fin k, g a h)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hle : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) (Set.Icc 0 1) :=
          le_inf nhdsWithin_le_nhds
            (Filter.le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
              Set.Ioo_subset_Icc_self))
        have h0 := (hcont_prim 0 ⟨le_rfl, by norm_num⟩).tendsto.mono_left hle
        simpa [intervalIntegral.integral_same] using h0
      have hev : (fun ε : ℝ => Real.pi * ∫ h in ε..1, ∑ a : Fin k, g a h) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun ε => Real.pi * ((∫ h in (0 : ℝ)..1, ∑ a : Fin k, g a h) - ∫ h in (0 : ℝ)..ε, ∑ a : Fin k, g a h) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
        rw [hsub ε ⟨hε.1.le, hε.2.le⟩]
      have hlim_ioo : Filter.Tendsto
          (fun ε => Real.pi * ((∫ h in (0 : ℝ)..1, ∑ a : Fin k, g a h) - ∫ h in (0 : ℝ)..ε, ∑ a : Fin k, g a h))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Real.pi * ∫ h in (0 : ℝ)..1, ∑ a : Fin k, g a h)) := by
        simpa [sub_zero] using (tendsto_const_nhds.sub hprim0).const_mul Real.pi
      exact hlim_ioo.congr' hev.symm
    have hlimR : Filter.Tendsto
        (fun ε : ℝ => 6 * (∫ h in ε..1, h * condInfoJ p (oldState h) τ_B) + 3 * ε ^ 2 * holevoInfo p τ_B)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (6 * ∫ h in (0 : ℝ)..1, h * condInfoJ p (oldState h) τ_B)) := by
      have hmul_I_cont : Continuous (fun h : ℝ => h * condInfoJ p (oldState h) τ_B) :=
        continuous_id.mul hcont_I
      have hcont_prim : Continuous (fun ε : ℝ => ∫ h in ε..1, h * condInfoJ p (oldState h) τ_B) := by
        have h1 : (fun ε : ℝ => ∫ h in ε..1, h * condInfoJ p (oldState h) τ_B) =
            fun ε => (∫ h in (0 : ℝ)..1, h * condInfoJ p (oldState h) τ_B) -
              ∫ h in (0 : ℝ)..ε, h * condInfoJ p (oldState h) τ_B := by
          funext ε
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hmul_I_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 ε)
            (hmul_I_cont.intervalIntegrable (μ := MeasureTheory.volume) ε 1)]
        rw [h1]
        exact continuous_const.sub
          (intervalIntegral.continuous_primitive
            (fun a b => hmul_I_cont.intervalIntegrable (μ := MeasureTheory.volume) a b) 0)
      have hcont_all : Continuous (fun ε : ℝ =>
          6 * (∫ h in ε..1, h * condInfoJ p (oldState h) τ_B) + 3 * ε ^ 2 * holevoInfo p τ_B) :=
        (continuous_const.mul hcont_prim).add ((continuous_const.mul (continuous_id.pow 2)).mul continuous_const)
      simpa using (hcont_all.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hev_le : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Real.pi * (∫ h in ε..1, ∑ a : Fin k, g a h) ≤
          6 * (∫ h in ε..1, h * condInfoJ p (oldState h) τ_B) + 3 * ε ^ 2 * holevoInfo p τ_B := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      exact heps ε hε.1 hε.2
    exact le_of_tendsto_of_tendsto hlimL hlimR hev_le
  · have hmono : ∫ h in (0 : ℝ)..1, h * condInfoJ p (oldState h) τ_B ≤
        ∫ h in (0 : ℝ)..1, h * holevoInfo p τ_B := by
      refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        hI_int ((continuous_id.mul continuous_const).intervalIntegrable (μ := MeasureTheory.volume) 0 1) fun h hh => ?_
      exact mul_le_mul_of_nonneg_left (condInfoJ_le_holevoInfo p (oldState h) τ_B) hh.1
    have hhalf : ∫ h in (0 : ℝ)..1, h * holevoInfo p τ_B = (1 / 2 : ℝ) * holevoInfo p τ_B := by
      rw [intervalIntegral.integral_mul_const]
      have hid : ∫ h in (0 : ℝ)..1, (h : ℝ) = 1 / 2 := by
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := fun x _ => by
          have := ((hasDerivAt_id x).pow 2).div_const 2
          refine this.congr_deriv ?_; dsimp only [id]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (continuous_id.intervalIntegrable (μ := MeasureTheory.volume) 0 1)]
        norm_num
      rw [hid]
    linarith

/-! ### Subsection 5.5: Lemma D.2 (`lem_gain`, `sec_information.tex:155–184, 393–463`) -/

/-- The unique 1-dimensional density state on `Unit`. -/
noncomputable def unitMState : MState Unit :=
  MState.pure ⟨fun _ => 1, by simp⟩

lemma unitMState_mat : unitMState.m = (1 : Matrix Unit Unit ℂ) := by
  ext i j
  cases i; cases j
  change (1 : ℂ) * star (1 : ℂ) = 1
  simp

/-- Product register space of the first `j` replays: `Unit` for `j = 0`, `ReplayReg d j × d j` for `j + 1`. -/
def ReplayReg (d : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | j + 1 => ReplayReg d j × d j

instance instFintypeReplayReg (d : ℕ → Type) [∀ j, Fintype (d j)] : ∀ j, Fintype (ReplayReg d j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j + 1 =>
    let _ := instFintypeReplayReg d j
    inferInstanceAs (Fintype (ReplayReg d j × d j))

instance instDecidableEqReplayReg (d : ℕ → Type) [∀ j, DecidableEq (d j)] : ∀ j, DecidableEq (ReplayReg d j)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | j + 1 =>
    let _ := instDecidableEqReplayReg d j
    inferInstanceAs (DecidableEq (ReplayReg d j × d j))

/-- Product state of the first `j` conditionally independent replays given `χ`. -/
noncomputable def replayPrefix {k : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (τ : ∀ j, SignVec k → MState (d j)) : ∀ j, SignVec k → MState (ReplayReg d j)
  | 0 => fun _ => unitMState
  | j + 1 => fun s => replayPrefix τ j s ⊗ᴹ τ j s

/-- Score `V(x) = ∫_0^1 3 h² pgmRisk(h, x) dh` with `h`-records and side state `τ_prev` (`sec_information.tex:158`). -/
noncomputable def replayRisk {k : ℕ} {d_prev : Type}
    [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (x : SignVec k → ℝ) : ℝ :=
  ∫ h in (0 : ℝ)..1, 3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev s) x

/-- Information gain `Γ(x) = V_old(x) - V_new(x)` from adding replay `τ_B` (`sec_information.tex:159`). -/
noncomputable def replayGain {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (τ_B : SignVec k → MState dB) (x : SignVec k → ℝ) : ℝ :=
  replayRisk p τ_prev x - replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B s) x

/-- Score `V_j(x)` after the first `j` replays. -/
noncomputable def replayV {k : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (τ : ∀ j, SignVec k → MState (d j))
    (j : ℕ) (x : SignVec k → ℝ) : ℝ :=
  replayRisk p (replayPrefix τ j) x

/-- Single-replay gain `Γ_j(x) = V_j(x) - V_{j+1}(x)` (0-indexed step `j`, corresponding to replay `j + 1`). -/
noncomputable def replayGamma {k : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (τ : ∀ j, SignVec k → MState (d j))
    (j : ℕ) (x : SignVec k → ℝ) : ℝ :=
  replayGain p (replayPrefix τ j) (τ j) x

lemma replayGamma_eq_sub {k : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (τ : ∀ j, SignVec k → MState (d j))
    (j : ℕ) (x : SignVec k → ℝ) :
    replayGamma p τ j x = replayV p τ j x - replayV p τ (j + 1) x :=
  rfl

lemma integral_three_sq : ∫ h in (0 : ℝ)..1, 3 * h ^ 2 = (1 : ℝ) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := fun x _ => by
    have := (hasDerivAt_id x).pow 3
    refine this.congr_deriv ?_; dsimp only [id]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 1)]
  norm_num

lemma continuousOn_pgmRisk_rec {k : ℕ} {d_prev : Type}
    [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (x : SignVec k → ℝ) :
    ContinuousOn (fun h => pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev s) x) (Set.Ioi 0) := by
  let oldState : ℝ → SignVec k → MState (QubitVec k × d_prev) :=
    fun h s => recState k h s ⊗ᴹ τ_prev s
  have hcont_old_s : ∀ s : SignVec k, Continuous (fun h : ℝ => (oldState h s).m) := fun s =>
    continuous_kronecker_const_right (τ_prev s).m (continuous_recState_mat k s)
  have hcont_M : Continuous (fun h : ℝ => (weightedMoment p (oldState h) x).mat) := by
    have heq : (fun h : ℝ => (weightedMoment p (oldState h) x).mat) =
        fun h => ∑ s : SignVec k, (((p s : ℝ) * x s : ℝ) : ℂ) • (oldState h s).m :=
      funext fun h => weightedMoment_mat p (oldState h) x
    rw [heq]
    exact continuous_finsetSum Finset.univ fun s _ =>
      continuous_matrix_smul_const (((p s : ℝ) * x s : ℝ) : ℂ) (hcont_old_s s)
  have hcont_inv : ContinuousOn (fun h => invSqrtMat (mixState p (oldState h))) (Set.Ioi 0) := by
    let G : ℝ → Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ :=
      fun h => recDiagN k h 1 ⊗ₖ (1 : Matrix d_prev d_prev ℂ)
    refine continuousOn_invSqrtMat_of_congruence (fun h => mixState p (oldState h)) G (Set.Ioi 0) 1
      (by dsimp [G]; rw [recDiagN_self k zero_lt_one, Matrix.one_kronecker_one]) ?_ ?_ ?_
    · exact (continuous_kronecker_const_right (1 : Matrix d_prev d_prev ℂ) (continuous_recDiagN k 1)).continuousOn
    · intro h hh
      have hinv : G h * (recDiagN k 1 h ⊗ₖ (1 : Matrix d_prev d_prev ℂ)) = 1 := by
        dsimp only [G]
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        have h1 : recDiagN k h 1 * recDiagN k 1 h = 1 := by
          unfold recDiagN
          rw [Matrix.diagonal_mul_diagonal]
          ext a b
          by_cases hab : a = b
          · subst hab
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun i _ => ?_
            unfold recDiag1; simp only [Matrix.diagonal_apply_eq]
            split_ifs
            · rw [← Complex.ofReal_mul]; field_simp [(recC_pos h).ne', (recC_pos 1).ne']; exact Complex.ofReal_one
            · rw [← Complex.ofReal_mul]; field_simp [(recD_pos hh).ne', (recD_pos zero_lt_one).ne']; exact Complex.ofReal_one
          · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
        rw [h1, Matrix.one_kronecker_one]
      intro h0
      have hdet := congrArg Matrix.det hinv
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
      exact zero_ne_one hdet
    · intro h _
      rw [mixState_mat, mixState_mat, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      dsimp only [G]
      change (recState k h s).m ⊗ₖ (τ_prev s).m =
        (recDiagN k h 1 ⊗ₖ 1) * ((recState k 1 s).m ⊗ₖ (τ_prev s).m) * (recDiagN k h 1 ⊗ₖ 1)ᴴ
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← recDiagN_congruence k zero_lt_one h s]
  have heq : (fun h => pgmRisk p (oldState h) x) = fun h => probExpect p (fun s => (x s) ^ 2) -
      ((weightedMoment p (oldState h) x).mat *
        (invSqrtMat (mixState p (oldState h)) * (weightedMoment p (oldState h) x).mat *
          invSqrtMat (mixState p (oldState h)))).trace.re :=
    funext fun h => pgmRisk_eq_sub_trace p (oldState h) x
  rw [heq]
  exact continuousOn_const.sub (Complex.continuous_re.comp_continuousOn
    (continuousOn_matrix_trace (continuousOn_matrix_mul hcont_M.continuousOn
      (continuousOn_matrix_mul (continuousOn_matrix_mul hcont_inv hcont_M.continuousOn)
        hcont_inv))))

lemma intervalIntegrable_replayRisk_integrand {k : ℕ} {d_prev : Type}
    [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (x : SignVec k → ℝ) :
    IntervalIntegrable (fun h => 3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev s) x)
      MeasureTheory.volume 0 1 := by
  refine intervalIntegrable_of_continuousOn_Ioc_bounded
    ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
      ((continuousOn_pgmRisk_rec p τ_prev x).mono fun h hh => hh.1))
    (C := 3 * probExpect p (fun s => (x s) ^ 2)) fun h hh => ?_
  have hnn := pgmRisk_nonneg p (fun s => recState k h s ⊗ᴹ τ_prev s) x
  have hle := pgmRisk_le_expect_sq p (fun s => recState k h s ⊗ᴹ τ_prev s) x
  have hh2 : h ^ 2 ≤ 1 := by nlinarith [hh.1, hh.2]
  have hE_nn : 0 ≤ probExpect p (fun s => (x s) ^ 2) :=
    probExpect_nonneg p fun s => sq_nonneg (x s)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
  nlinarith [sq_nonneg h]

/-- Invariance of `pgmRisk` under any Hilbert-space basis equivalence `e : d₂ ≃ d₁`. -/
lemma pgmRisk_of_equiv {S d₁ d₂ : Type} [Fintype S]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (e : d₂ ≃ d₁) (p : ProbDistribution S) (ρ₁ : S → MState d₁) (ρ₂ : S → MState d₂)
    (hmat : ∀ s i j, (ρ₂ s).m i j = (ρ₁ s).m (e i) (e j)) (x : S → ℝ) :
    pgmRisk p ρ₂ x = pgmRisk p ρ₁ x := by
  let P : Matrix d₂ d₁ ℂ := Matrix.of fun i j => if e i = j then 1 else 0
  have hPP : P * Pᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (e i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : e j ≠ e i := fun hc => hij (e.injective hc.symm)
        simp [hij, hne]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have hP'P : Pᴴ * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hk
      have hne : e k ≠ i := fun hc => hk (by rw [← hc, Equiv.symm_apply_apply])
      simp [hne]
    · simp
  have hρ_conj : ∀ s : S, (ρ₂ s).m = P * (ρ₁ s).m * Pᴴ := by
    intro s; ext i j
    rw [hmat s i j, Matrix.mul_apply]
    have h1 : ∀ k : d₁, (P * (ρ₁ s).m) i k = (ρ₁ s).m (e i) k := fun k => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
      · simp [P]
      · intro l _ hl; simp [P, Ne.symm hl]
      · simp
    simp_rw [h1]
    rw [Finset.sum_eq_single (e j)]
    · simp [P, Matrix.conjTranspose_apply]
    · intro l _ hl; simp [P, Matrix.conjTranspose_apply, Ne.symm hl]
    · simp
  have hnorm_conj : ∀ (θ : ℝ) (Q₁ : Matrix d₁ d₁ ℂ),
      pairNormSq p ρ₂
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (P * Q₁ * Pᴴ) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (P * Q₁ * Pᴴ) s).2)) =
      pairNormSq p ρ₁
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ Q₁ s).1,
                   (J_theta_target θ x s).2 - (J_theta θ Q₁ s).2)) := by
    intro θ Q₁
    unfold pairNormSq pairInner
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    have htr_id : ∀ (A : Matrix d₁ d₁ ℂ),
        ((ρ₂ s).m * (P * A * Pᴴ)ᴴ * (P * A * Pᴴ)).trace = ((ρ₁ s).m * Aᴴ * A).trace := by
      intro A
      have hP : (P * A * Pᴴ)ᴴ = P * Aᴴ * Pᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      have hmul1 : (ρ₂ s).m * (P * A * Pᴴ)ᴴ = P * ((ρ₁ s).m * Aᴴ) * Pᴴ := by
        rw [hρ_conj s, hP, Matrix.mul_assoc (P * (ρ₁ s).m) Pᴴ, ← Matrix.mul_assoc Pᴴ (P * Aᴴ) Pᴴ,
          ← Matrix.mul_assoc Pᴴ P Aᴴ, hP'P, Matrix.one_mul, ← Matrix.mul_assoc (P * (ρ₁ s).m),
          Matrix.mul_assoc P (ρ₁ s).m Aᴴ]
      have hmul2 : (ρ₂ s).m * (P * A * Pᴴ)ᴴ * (P * A * Pᴴ) = P * ((ρ₁ s).m * Aᴴ * A) * Pᴴ := by
        rw [hmul1, Matrix.mul_assoc (P * ((ρ₁ s).m * Aᴴ)) Pᴴ, ← Matrix.mul_assoc Pᴴ (P * A) Pᴴ,
          ← Matrix.mul_assoc Pᴴ P A, hP'P, Matrix.one_mul, ← Matrix.mul_assoc (P * ((ρ₁ s).m * Aᴴ)),
          Matrix.mul_assoc P ((ρ₁ s).m * Aᴴ) A]
      rw [hmul2, Matrix.trace_mul_comm, ← Matrix.mul_assoc Pᴴ P, hP'P, Matrix.one_mul]
    have h1 : (J_theta_target θ x s).1 - (J_theta θ (P * Q₁ * Pᴴ) s).1 =
        P * ((J_theta_target θ x s).1 - (J_theta θ Q₁ s).1) * Pᴴ := by
      simp only [J_theta_target, J_theta, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hPP]
    have h2 : (J_theta_target θ x s).2 - (J_theta θ (P * Q₁ * Pᴴ) s).2 =
        P * ((J_theta_target θ x s).2 - (J_theta θ Q₁ s).2) * Pᴴ := by
      simp only [J_theta_target, J_theta, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPP,
        Matrix.mul_assoc]
    dsimp only
    rw [h1, h2, htr_id, htr_id]
  rw [(two_kernels_pgm_identity p ρ₂ x).2, (two_kernels_pgm_identity p ρ₁ x).2]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hle1 : pairNormSq p ρ₂
      (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p ρ₂ θ x) s).1,
                 (J_theta_target θ x s).2 - (J_theta θ (optPred p ρ₂ θ x) s).2)) ≤
      pairNormSq p ρ₁
      (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p ρ₁ θ x) s).1,
                 (J_theta_target θ x s).2 - (J_theta θ (optPred p ρ₁ θ x) s).2)) := by
    have hmin := (adjoint_pair_normal_eq p ρ₂ θ x).2.2.2 (P * optPred p ρ₁ θ x * Pᴴ)
    rw [hnorm_conj θ (optPred p ρ₁ θ x)] at hmin
    linarith [pairNormSq_nonneg p ρ₂ (J_theta θ (optPred p ρ₂ θ x - P * optPred p ρ₁ θ x * Pᴴ))]
  have hle2 : pairNormSq p ρ₁
      (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p ρ₁ θ x) s).1,
                 (J_theta_target θ x s).2 - (J_theta θ (optPred p ρ₁ θ x) s).2)) ≤
      pairNormSq p ρ₂
      (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p ρ₂ θ x) s).1,
                 (J_theta_target θ x s).2 - (J_theta θ (optPred p ρ₂ θ x) s).2)) := by
    have hmin := (adjoint_pair_normal_eq p ρ₁ θ x).2.2.2 (Pᴴ * optPred p ρ₂ θ x * P)
    have hback : P * (Pᴴ * optPred p ρ₂ θ x * P) * Pᴴ = optPred p ρ₂ θ x := by
      calc P * (Pᴴ * optPred p ρ₂ θ x * P) * Pᴴ
          = (P * Pᴴ) * optPred p ρ₂ θ x * (P * Pᴴ) := by simp only [Matrix.mul_assoc]
        _ = optPred p ρ₂ θ x := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
    have heq := hnorm_conj θ (Pᴴ * optPred p ρ₂ θ x * P)
    rw [hback] at heq
    rw [← heq] at hmin
    linarith [pairNormSq_nonneg p ρ₁ (J_theta θ (optPred p ρ₁ θ x - Pᴴ * optPred p ρ₂ θ x * P))]
  exact le_antisymm hle1 hle2

lemma pgmRisk_assoc {S d₁ d₂ d₃ : Type} [Fintype S]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] [Fintype d₃] [DecidableEq d₃]
    (p : ProbDistribution S) (ρ₁ : S → MState d₁) (ρ₂ : S → MState d₂) (ρ₃ : S → MState d₃)
    (x : S → ℝ) :
    pgmRisk p (fun s => ρ₁ s ⊗ᴹ (ρ₂ s ⊗ᴹ ρ₃ s)) x =
      pgmRisk p (fun s => (ρ₁ s ⊗ᴹ ρ₂ s) ⊗ᴹ ρ₃ s) x :=
  pgmRisk_of_equiv (Equiv.prodAssoc d₁ d₂ d₃).symm p _ _ (fun s i j => by
    change (ρ₁ s).m i.1 j.1 * ((ρ₂ s).m i.2.1 j.2.1 * (ρ₃ s).m i.2.2 j.2.2) =
      ((ρ₁ s).m i.1 j.1 * (ρ₂ s).m i.2.1 j.2.1) * (ρ₃ s).m i.2.2 j.2.2
    ring) x

lemma pgmRisk_prod_unit {S d₁ : Type} [Fintype S] [Fintype d₁] [DecidableEq d₁]
    (p : ProbDistribution S) (ρ₁ : S → MState d₁) (x : S → ℝ) :
    pgmRisk p (fun s => ρ₁ s ⊗ᴹ unitMState) x = pgmRisk p ρ₁ x :=
  pgmRisk_of_equiv (Equiv.prodPUnit d₁) p _ _ (fun s i j => by
    change (ρ₁ s).m i.1 j.1 * unitMState.m i.2 j.2 = (ρ₁ s).m i.1 j.1
    rw [unitMState_mat]
    cases i.2; cases j.2
    simp) x

lemma replayGain_eq_integral_sub {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (τ_B : SignVec k → MState dB) (x : SignVec k → ℝ) :
    replayGain p τ_prev τ_B x =
      ∫ h in (0 : ℝ)..1, 3 * h ^ 2 *
        (pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev s) x -
         pgmRisk p (fun s => (recState k h s ⊗ᴹ τ_prev s) ⊗ᴹ τ_B s) x) := by
  unfold replayGain replayRisk
  have h1 := intervalIntegrable_replayRisk_integrand p τ_prev x
  have h2 := intervalIntegrable_replayRisk_integrand p (fun s => τ_prev s ⊗ᴹ τ_B s) x
  rw [← intervalIntegral.integral_sub h1 h2]
  refine intervalIntegral.integral_congr fun h _ => ?_
  rw [pgmRisk_assoc p (recState k h) τ_prev τ_B x, mul_sub]

/-- Predicate characterizing a positive semidefinite quadratic form on `S → ℝ`. -/
structure IsPSDQuadForm {S : Type} (Q : (S → ℝ) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ Q x
  scale : ∀ (c : ℝ) (x : S → ℝ), Q (fun s => c * x s) = c ^ 2 * Q x
  parallelogram : ∀ (x y : S → ℝ),
    Q (fun s => x s + y s) + Q (fun s => x s - y s) = 2 * Q x + 2 * Q y

lemma pairNormSq_parallelogram {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d)
    (U V : S → Matrix d d ℂ × Matrix d d ℂ) :
    pairNormSq p ρ_s (fun s => ((U s).1 + (V s).1, (U s).2 + (V s).2)) +
      pairNormSq p ρ_s (fun s => ((U s).1 - (V s).1, (U s).2 - (V s).2)) =
    2 * pairNormSq p ρ_s U + 2 * pairNormSq p ρ_s V := by
  unfold pairNormSq
  rw [pairInner_add_left, pairInner_add_right, pairInner_add_right,
    pairInner_sub_left, pairInner_sub_right, pairInner_sub_right]
  ring

lemma pairInner_abs_le_amgm {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d)
    (U V : S → Matrix d d ℂ × Matrix d d ℂ) {α : ℝ} (hα : 0 < α) :
    |pairInner p ρ_s U V| ≤ (α / 2) * pairNormSq p ρ_s U + (1 / (2 * α)) * pairNormSq p ρ_s V := by
  let αU : S → Matrix d d ℂ × Matrix d d ℂ := fun s => ((α : ℂ) • (U s).1, (α : ℂ) • (U s).2)
  have h1 : 0 ≤ pairNormSq p ρ_s (fun s => ((αU s).1 - (V s).1, (αU s).2 - (V s).2)) :=
    pairNormSq_nonneg p ρ_s _
  have h2 : 0 ≤ pairNormSq p ρ_s (fun s => ((αU s).1 + (V s).1, (αU s).2 + (V s).2)) :=
    pairNormSq_nonneg p ρ_s _
  have hexp1 : pairNormSq p ρ_s (fun s => ((αU s).1 - (V s).1, (αU s).2 - (V s).2)) =
      α ^ 2 * pairNormSq p ρ_s U - 2 * α * pairInner p ρ_s U V + pairNormSq p ρ_s V := by
    unfold pairNormSq
    rw [pairInner_sub_left, pairInner_sub_right, pairInner_sub_right]
    dsimp only [αU]
    rw [pairInner_smul_left, pairInner_smul_right, pairInner_smul_left, pairInner_smul_right,
      pairInner_symm p ρ_s V U]
    ring
  have hexp2 : pairNormSq p ρ_s (fun s => ((αU s).1 + (V s).1, (αU s).2 + (V s).2)) =
      α ^ 2 * pairNormSq p ρ_s U + 2 * α * pairInner p ρ_s U V + pairNormSq p ρ_s V := by
    unfold pairNormSq
    rw [pairInner_add_left, pairInner_add_right, pairInner_add_right]
    dsimp only [αU]
    rw [pairInner_smul_left, pairInner_smul_right, pairInner_smul_left, pairInner_smul_right,
      pairInner_symm p ρ_s V U]
    ring
  rw [hexp1] at h1
  rw [hexp2] at h2
  have h2α : 0 < 2 * α := by positivity
  rw [abs_le]
  constructor
  · have := div_le_div_of_nonneg_right (show -(2 * α * pairInner p ρ_s U V) ≤ α ^ 2 * pairNormSq p ρ_s U + pairNormSq p ρ_s V by linarith) h2α.le
    have hL : -(2 * α * pairInner p ρ_s U V) / (2 * α) = -pairInner p ρ_s U V := by field_simp [hα.ne']
    have hR : (α ^ 2 * pairNormSq p ρ_s U + pairNormSq p ρ_s V) / (2 * α) =
        (α / 2) * pairNormSq p ρ_s U + (1 / (2 * α)) * pairNormSq p ρ_s V := by field_simp [hα.ne']
    rw [hL, hR] at this
    linarith
  · have := div_le_div_of_nonneg_right (show 2 * α * pairInner p ρ_s U V ≤ α ^ 2 * pairNormSq p ρ_s U + pairNormSq p ρ_s V by linarith) h2α.le
    have hL : 2 * α * pairInner p ρ_s U V / (2 * α) = pairInner p ρ_s U V := by field_simp [hα.ne']
    have hR : (α ^ 2 * pairNormSq p ρ_s U + pairNormSq p ρ_s V) / (2 * α) =
        (α / 2) * pairNormSq p ρ_s U + (1 / (2 * α)) * pairNormSq p ρ_s V := by field_simp [hα.ne']
    rw [hL, hR] at this
    linarith

lemma amgm_to_sqrt_le {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ α : ℝ, 0 < α → C ≤ (α / 2) * A + (1 / (2 * α)) * B) :
    C ≤ Real.sqrt (A * B) := by
  by_cases hA0 : A = 0
  · subst hA0
    rw [zero_mul, Real.sqrt_zero]
    by_contra hgt
    push Not at hgt
    have hα : 0 < B / C + 1 := by positivity
    have hle := h (B / C + 1) hα
    rw [mul_zero, zero_add] at hle
    have h1 : 1 / (2 * (B / C + 1)) * B ≤ C / 2 := by
      have hpos : 0 < 2 * (B / C + 1) := by positivity
      rw [one_div_mul_eq_div, div_le_iff₀ hpos]
      have : B / C * C = B := div_mul_cancel₀ B hgt.ne'
      nlinarith
    linarith
  · by_cases hB0 : B = 0
    · subst hB0
      rw [mul_zero, Real.sqrt_zero]
      by_contra hgt
      push Not at hgt
      have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hα : 0 < C / A := div_pos hgt hA_pos
      have hle := h (C / A) hα
      rw [mul_zero, add_zero] at hle
      have h1 : C / A / 2 * A = C / 2 := by field_simp [hA_pos.ne']
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let α : ℝ := Real.sqrt (B / A)
      have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
      have hle := h α hα
      have h1 : (α / 2) * A + (1 / (2 * α)) * B = Real.sqrt (A * B) := by
        have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
        have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
        have hα_eq : α = Real.sqrt B / Real.sqrt A := Real.sqrt_div hB A
        have hAB : Real.sqrt (A * B) = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
        have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
        rw [hα_eq, hAB]
        field_simp [hsA, hsB]
        nlinarith [hsqA, hsqB]
      linarith

lemma optPred_smul {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ : ℝ) (c : ℝ) (x : S → ℝ) :
    optPred p ρ_s θ (fun s => c * x s) = (c : ℂ) • optPred p ρ_s θ x := by
  have h0 : optPred p ρ_s θ (fun _ => 0) = 0 := by
    have h := optPred_linear p ρ_s θ 0 (fun _ => 0) (fun _ => 0)
    have hfn : (fun s : S => (0 : ℝ) * 0 + 0) = fun _ => 0 := by funext _; ring
    rw [hfn, Complex.ofReal_zero, zero_smul, zero_add] at h
    have h2 := optPred_linear p ρ_s θ 1 (fun _ => 0) (fun _ => 0)
    have hfn2 : (fun s : S => (1 : ℝ) * 0 + 0) = fun _ => 0 := by funext _; ring
    rw [hfn2, Complex.ofReal_one, one_smul] at h2
    have := congrArg (fun M => M - optPred p ρ_s θ (fun _ => 0)) h2
    simpa using this.symm
  have h := optPred_linear p ρ_s θ c x (fun _ => 0)
  have h1 : (fun s => c * x s + 0) = fun s => c * x s := by funext s; ring
  rw [h1, h0, add_zero] at h
  exact h

lemma optPred_add {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ : ℝ) (x y : S → ℝ) :
    optPred p ρ_s θ (fun s => x s + y s) = optPred p ρ_s θ x + optPred p ρ_s θ y := by
  have h := optPred_linear p ρ_s θ 1 x y
  have h1 : (fun s => 1 * x s + y s) = fun s => x s + y s := by funext s; ring
  rw [h1, Complex.ofReal_one, one_smul] at h
  exact h

lemma optPred_sub {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ : ℝ) (x y : S → ℝ) :
    optPred p ρ_s θ (fun s => x s - y s) = optPred p ρ_s θ x - optPred p ρ_s θ y := by
  have h := optPred_linear p ρ_s θ (-1) y x
  have h1 : (fun s => -1 * y s + x s) = fun s => x s - y s := by funext s; ring
  rw [h1, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, add_comm, ← sub_eq_add_neg] at h
  exact h

lemma pgmRisk_isPSDQuadForm {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) :
    IsPSDQuadForm (pgmRisk p ρ_s) where
  nonneg := pgmRisk_nonneg p ρ_s
  scale := fun c x => by
    unfold pgmRisk
    have hsum : ∑ s : S, (p s : ℝ) * ∑ t : S, (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (c * x s - c * x t) ^ 2 =
        c ^ 2 * ∑ s : S, (p s : ℝ) * ∑ t : S, (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (x s - x t) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hinner : ∑ t : S, (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (c * x s - c * x t) ^ 2 =
          c ^ 2 * ∑ t : S, (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (x s - x t) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [hinner]; ring
    rw [hsum]; ring
  parallelogram := fun x y => by
    unfold pgmRisk
    have h : ∀ s t : S, ((x s + y s) - (x t + y t)) ^ 2 + ((x s - y s) - (x t - y t)) ^ 2 =
        2 * (x s - x t) ^ 2 + 2 * (y s - y t) ^ 2 := fun s t => by ring
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hsum : ∑ s : S, ((p s : ℝ) * ∑ t : S, (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (x s + y s - (x t + y t)) ^ 2 +
        (p s : ℝ) * ∑ t : S, (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (x s - y s - (x t - y t)) ^ 2) =
        2 * ∑ s : S, (p s : ℝ) * ∑ t : S, (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (x s - x t) ^ 2 +
        2 * ∑ s : S, (p s : ℝ) * ∑ t : S, (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (y s - y t) ^ 2 := by
      have hinner : ∀ s : S,
          (p s : ℝ) * ∑ t : S, (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (x s + y s - (x t + y t)) ^ 2 +
            (p s : ℝ) * ∑ t : S, (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (x s - y s - (x t - y t)) ^ 2 =
          2 * ((p s : ℝ) * ∑ t : S, (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (x s - x t) ^ 2) +
            2 * ((p s : ℝ) * ∑ t : S, (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (y s - y t) ^ 2) := by
        intro s
        rw [← mul_add, ← Finset.sum_add_distrib]
        have ht : ∀ t : S,
            (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (x s + y s - (x t + y t)) ^ 2 +
              (((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (x s - y s - (x t - y t)) ^ 2 =
            2 * ((((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (x s - x t) ^ 2) +
              2 * ((((pgmPOVM p ρ_s).measure (ρ_s s)) t : ℝ) * (y s - y t) ^ 2) := fun t => by
          rw [← mul_add, h s t]; ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]; ring

lemma pgmRisk_sub_nonneg {S d_old dB : Type} [Fintype S]
    [Fintype d_old] [DecidableEq d_old] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (oldState : S → MState d_old) (τ_B : S → MState dB) (x : S → ℝ) :
    0 ≤ pgmRisk p oldState x - pgmRisk p (fun s => oldState s ⊗ᴹ τ_B s) x := by
  rw [← two_kernels_predDiff_eq_sub_pgmRisk p oldState τ_B x]
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg (half_pos Real.pi_pos).le fun θ _ =>
    pairNormSq_nonneg p (fun s => oldState s ⊗ᴹ τ_B s) (predDiff p oldState τ_B θ x)

/-- **Lemma D.2, Assertion 1 (`sec_information.tex:157–162`)**:
    At fixed public data, `V_j` (`replayRisk` / `replayV`) and `Γ_j` (`replayGain` / `replayGamma`)
    are positive semidefinite quadratic forms with `V_j(x) ≤ E_χ[x²]`. -/
theorem lem_gain_quad_form {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k))
    (τ_prev : SignVec k → MState d_prev) (τ_B : SignVec k → MState dB) :
    IsPSDQuadForm (replayRisk p τ_prev) ∧
    IsPSDQuadForm (replayGain p τ_prev τ_B) ∧
    (∀ x : SignVec k → ℝ, replayRisk p τ_prev x ≤ probExpect p (fun s => (x s) ^ 2)) := by
  have hV_quad : IsPSDQuadForm (replayRisk p τ_prev) :=
    { nonneg := fun x => by
        unfold replayRisk
        exact intervalIntegral.integral_nonneg (by norm_num) fun h _ =>
          mul_nonneg (by positivity) (pgmRisk_nonneg p _ x)
      scale := fun c x => by
        unfold replayRisk
        have heq : (fun h : ℝ => 3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev s) (fun s => c * x s)) =
            fun h => c ^ 2 * (3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev s) x) := by
          funext h
          rw [(pgmRisk_isPSDQuadForm p _).scale c x]; ring
        rw [heq, intervalIntegral.integral_const_mul]
      parallelogram := fun x y => by
        unfold replayRisk
        have h1 := intervalIntegrable_replayRisk_integrand p τ_prev (fun s => x s + y s)
        have h2 := intervalIntegrable_replayRisk_integrand p τ_prev (fun s => x s - y s)
        have hx := intervalIntegrable_replayRisk_integrand p τ_prev x
        have hy := intervalIntegrable_replayRisk_integrand p τ_prev y
        rw [← intervalIntegral.integral_add h1 h2, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hx.const_mul 2) (hy.const_mul 2)]
        refine intervalIntegral.integral_congr fun h _ => ?_
        have hp := (pgmRisk_isPSDQuadForm p (fun s => recState k h s ⊗ᴹ τ_prev s)).parallelogram x y
        rw [← mul_add, hp]; ring }
  have hVnew_quad : IsPSDQuadForm (replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B s)) :=
    { nonneg := fun x => by
        unfold replayRisk
        exact intervalIntegral.integral_nonneg (by norm_num) fun h _ =>
          mul_nonneg (by positivity) (pgmRisk_nonneg p _ x)
      scale := fun c x => by
        unfold replayRisk
        have heq : (fun h : ℝ => 3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B s)) (fun s => c * x s)) =
            fun h => c ^ 2 * (3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B s)) x) := by
          funext h
          rw [(pgmRisk_isPSDQuadForm p _).scale c x]; ring
        rw [heq, intervalIntegral.integral_const_mul]
      parallelogram := fun x y => by
        unfold replayRisk
        have h1 := intervalIntegrable_replayRisk_integrand p (fun s => τ_prev s ⊗ᴹ τ_B s) (fun s => x s + y s)
        have h2 := intervalIntegrable_replayRisk_integrand p (fun s => τ_prev s ⊗ᴹ τ_B s) (fun s => x s - y s)
        have hx := intervalIntegrable_replayRisk_integrand p (fun s => τ_prev s ⊗ᴹ τ_B s) x
        have hy := intervalIntegrable_replayRisk_integrand p (fun s => τ_prev s ⊗ᴹ τ_B s) y
        rw [← intervalIntegral.integral_add h1 h2, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hx.const_mul 2) (hy.const_mul 2)]
        refine intervalIntegral.integral_congr fun h _ => ?_
        have hp := (pgmRisk_isPSDQuadForm p (fun s => recState k h s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B s))).parallelogram x y
        rw [← mul_add, hp]; ring }
  refine ⟨hV_quad, ?_, ?_⟩
  · refine
      { nonneg := fun x => by
          rw [replayGain_eq_integral_sub]
          exact intervalIntegral.integral_nonneg (by norm_num) fun h _ =>
            mul_nonneg (by positivity) (pgmRisk_sub_nonneg p (fun s => recState k h s ⊗ᴹ τ_prev s) τ_B x)
        scale := fun c x => by
          unfold replayGain
          rw [hV_quad.scale c x, hVnew_quad.scale c x]; ring
        parallelogram := fun x y => by
          unfold replayGain
          linarith [hV_quad.parallelogram x y, hVnew_quad.parallelogram x y] }
  · intro x
    unfold replayRisk
    have hcont_ub : Continuous (fun h : ℝ => 3 * h ^ 2 * probExpect p (fun s => (x s) ^ 2)) :=
      (continuous_const.mul (continuous_id.pow 2)).mul continuous_const
    have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (intervalIntegrable_replayRisk_integrand p τ_prev x)
      (hcont_ub.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      fun h _ => mul_le_mul_of_nonneg_left (pgmRisk_le_expect_sq p _ x) (by positivity)
    rw [intervalIntegral.integral_mul_const, integral_three_sq, one_mul] at hle
    exact hle

/-! #### Assertion 2: Detecting a Correlation (`eq:information-rademacher`, `sec_information.tex:393–409`) -/

private lemma mixState_recState_uniform (k : ℕ) (h : ℝ) :
    (mixState (uniformSigns k) (recState k h)).m =
      Matrix.diagonal (fun x : QubitVec k =>
        ∏ a : Fin k, if x a = 0 then ((recC h) ^ 2 : ℂ) else ((recD h) ^ 2 : ℂ)) := by
  ext x y
  rw [mixState_mat, Matrix.sum_apply]
  have hterm : ∀ s : SignVec k,
      ((((uniformSigns k s : ℝ) : ℂ) • (recState k h s).m) x y) =
        ∏ a : Fin k, (((1 / 2 : ℝ) : ℂ) * ((recKet1 h (s a)).vec (x a) * star ((recKet1 h (s a)).vec (y a)))) := by
    intro s
    have hp : (uniformSigns k s : ℝ) = ((2 : ℝ) ^ k)⁻¹ := rfl
    rw [Matrix.smul_apply, smul_eq_mul, hp]
    change (((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ)) * ((∏ a : Fin k, (recKet1 h (s a)).vec (x a)) *
        star (∏ a : Fin k, (recKet1 h (s a)).vec (y a))) = _
    simp_rw [Complex.star_def, map_prod]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    push_cast
    rw [one_div, inv_pow]
  simp_rw [hterm]
  have hfact := (Fintype.prod_sum fun (a : Fin k) (b : Bool) =>
      ((1 / 2 : ℝ) : ℂ) * ((recKet1 h b).vec (x a) * star ((recKet1 h b).vec (y a)))).symm
  rw [hfact]
  have h1 : ∀ a : Fin k,
      ∑ b : Bool, ((1 / 2 : ℝ) : ℂ) * ((recKet1 h b).vec (x a) * star ((recKet1 h b).vec (y a))) =
        if x a = y a then (if x a = 0 then ((recC h) ^ 2 : ℂ) else ((recD h) ^ 2 : ℂ)) else 0 := by
    intro a
    rw [Fintype.sum_bool]
    generalize hxa : x a = xa
    generalize hya : y a = ya
    fin_cases xa <;> fin_cases ya <;>
      simp [recKet1, signVal] <;> ring
  simp_rw [h1]
  by_cases hxy : x = y
  · subst hxy
    simp [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    have hex : ∃ a : Fin k, x a ≠ y a := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨a, ha⟩
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

private lemma weightedMoment_recState_uniform_coord (k : ℕ) (h : ℝ) (a : Fin k) :
    (weightedMoment (uniformSigns k) (recState k h) (signCoord a)).mat =
      Matrix.of fun x y : QubitVec k =>
        if (∀ b : Fin k, b ≠ a → x b = y b) then
          (if x a ≠ y a then ((recC h * recD h : ℝ) : ℂ) else 0) *
            ∏ b ∈ Finset.univ.erase a, if x b = 0 then ((recC h) ^ 2 : ℂ) else ((recD h) ^ 2 : ℂ)
        else 0 := by
  ext x y
  rw [weightedMoment_mat, Matrix.sum_apply, Matrix.of_apply]
  have hterm : ∀ s : SignVec k,
      (((((uniformSigns k s : ℝ) * signCoord a s : ℝ) : ℂ) • (recState k h s).m) x y) =
        ∏ b : Fin k,
          ((if b = a then (signVal (s b) : ℂ) else 1) *
            (((1 / 2 : ℝ) : ℂ) * ((recKet1 h (s b)).vec (x b) * star ((recKet1 h (s b)).vec (y b))))) := by
    intro s
    have hp : (uniformSigns k s : ℝ) = ((2 : ℝ) ^ k)⁻¹ := rfl
    rw [Matrix.smul_apply, smul_eq_mul, hp]
    change (((((2 : ℝ) ^ k)⁻¹ * signVal (s a) : ℝ) : ℂ)) * ((∏ b : Fin k, (recKet1 h (s b)).vec (x b)) *
        star (∏ b : Fin k, (recKet1 h (s b)).vec (y b))) = _
    simp_rw [Complex.star_def, map_prod]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ a (fun b => (signVal (s b) : ℂ)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.prod_mul_distrib]
    push_cast
    rw [one_div, inv_pow]; ring
  simp_rw [hterm]
  have hfact := (Fintype.prod_sum fun (b : Fin k) (q : Bool) =>
      (if b = a then (signVal q : ℂ) else 1) *
        (((1 / 2 : ℝ) : ℂ) * ((recKet1 h q).vec (x b) * star ((recKet1 h q).vec (y b))))).symm
  rw [hfact, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have ha_sum : ∑ q : Bool, (if a = a then (signVal q : ℂ) else 1) *
        (((1 / 2 : ℝ) : ℂ) * ((recKet1 h q).vec (x a) * star ((recKet1 h q).vec (y a)))) =
      if x a ≠ y a then ((recC h * recD h : ℝ) : ℂ) else 0 := by
    rw [Fintype.sum_bool]
    generalize hxa : x a = xa
    generalize hya : y a = ya
    fin_cases xa <;> fin_cases ya <;>
      simp [recKet1, signVal] <;> ring
  have hb_sum : ∀ b ∈ Finset.univ.erase a,
      ∑ q : Bool, (if b = a then (signVal q : ℂ) else 1) *
          (((1 / 2 : ℝ) : ℂ) * ((recKet1 h q).vec (x b) * star ((recKet1 h q).vec (y b)))) =
        if x b = y b then (if x b = 0 then ((recC h) ^ 2 : ℂ) else ((recD h) ^ 2 : ℂ)) else 0 := by
    intro b hb
    have hne : b ≠ a := Finset.ne_of_mem_erase hb
    simp only [hne, ↓reduceIte, one_mul, Fintype.sum_bool]
    generalize hxb : x b = xb
    generalize hyb : y b = yb
    fin_cases xb <;> fin_cases yb <;>
      simp [recKet1, signVal] <;> ring
  rw [ha_sum, Finset.prod_congr rfl hb_sum]
  by_cases hall : ∀ b : Fin k, b ≠ a → x b = y b
  · have ht : (∀ b : Fin k, b ≠ a → x b = y b) = True := eq_true hall
    simp only [ht, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    simp [hall b (Finset.ne_of_mem_erase hb)]
  · have hf : (∀ b : Fin k, b ≠ a → x b = y b) = False := eq_false hall
    simp only [hf, ↓reduceIte]
    have hex : ∃ b ∈ Finset.univ.erase a, x b ≠ y b := by
      by_contra hno
      push Not at hno
      exact hall fun b hba => hno b (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
    rcases hex with ⟨b, hb, hxy⟩
    rw [Finset.prod_eq_zero hb (by simp [hxy]), mul_zero]

private lemma invSqrtMat_diagonal_pos {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (lam : d → ℝ) (hpos : ∀ i, 0 < lam i)
    (hdiag : ρ.m = Matrix.diagonal (fun i => (lam i : ℂ))) :
    invSqrtMat ρ = Matrix.diagonal (fun i => ((Real.sqrt (lam i))⁻¹ : ℂ)) := by
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  let q : d → ℝ := ρ.M.H.eigenvalues
  let Dinv : Matrix d d ℂ := Matrix.diagonal (fun i => ((Real.sqrt (lam i))⁻¹ : ℂ))
  have hU_mul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff' (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  have hU_mul' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  have hspec : ρ.m = U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ := by
    simpa [U, q, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      ρ.M.H.spectral_theorem
  have hmulU : invSqrtMat ρ * U = Dinv * U := by
    ext a i
    let v : d → ℂ := fun b => U b i
    have hρv : ρ.m.mulVec v = (q i : ℂ) • v := by
      have h1 : ρ.m * U = U * Matrix.diagonal (fun j => (q j : ℂ)) := by
        rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, hU_mul, Matrix.mul_one]
      ext b
      have hb := congrFun₂ h1 b i
      rw [Matrix.mul_diagonal] at hb
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, v, mul_comm] using hb
    have hcoord : ∀ b : d, lam b ≠ q i → v b = 0 := by
      intro b hne
      have hb := congrFun hρv b
      rw [hdiag, Matrix.mulVec_diagonal] at hb
      simp only [Pi.smul_apply, smul_eq_mul] at hb
      have hdiff : ((lam b - q i : ℝ) : ℂ) * v b = 0 := by
        push_cast; linear_combination hb
      exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
    have hqi_pos : 0 < q i := by
      have hvn : v ≠ 0 := by
        intro hv0
        have h1 := congrFun₂ hU_mul i i
        rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
        have hzero : ∑ k : d, Uᴴ i k * U k i = 0 := Finset.sum_eq_zero fun k _ => by
          have hk : U k i = 0 := congrFun hv0 k
          rw [hk, mul_zero]
        rw [hzero] at h1
        exact zero_ne_one h1
      obtain ⟨b, hb⟩ : ∃ b : d, v b ≠ 0 := Function.ne_iff.mp hvn
      have heq : lam b = q i := by
        by_contra hne; exact hb (hcoord b hne)
      rw [← heq]; exact hpos b
    have hL : (invSqrtMat ρ * U) a i = ((Real.sqrt (q i))⁻¹ : ℂ) * v a := by
      unfold invSqrtMat
      have h1 : (U * Matrix.diagonal (fun j => if q j = 0 then (0 : ℂ) else ((Real.sqrt (q j))⁻¹ : ℂ)) * Uᴴ) * U =
          U * Matrix.diagonal (fun j => if q j = 0 then (0 : ℂ) else ((Real.sqrt (q j))⁻¹ : ℂ)) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hU_mul, Matrix.mul_one]
      change ((U * Matrix.diagonal (fun j => if q j = 0 then (0 : ℂ) else ((Real.sqrt (q j))⁻¹ : ℂ)) * Uᴴ) * U) a i = _
      rw [h1, Matrix.mul_diagonal]
      simp [hqi_pos.ne', v, mul_comm]
    have hR : (Dinv * U) a i = ((Real.sqrt (lam a))⁻¹ : ℂ) * v a := by
      dsimp only [Dinv, v]; rw [Matrix.diagonal_mul]
    rw [hL, hR]
    by_cases heq : lam a = q i
    · rw [heq]
    · rw [hcoord a heq, mul_zero, mul_zero]
  calc invSqrtMat ρ = invSqrtMat ρ * (U * Uᴴ) := by rw [hU_mul', Matrix.mul_one]
    _ = (invSqrtMat ρ * U) * Uᴴ := by rw [Matrix.mul_assoc]
    _ = (Dinv * U) * Uᴴ := by rw [hmulU]
    _ = Dinv * (U * Uᴴ) := by rw [Matrix.mul_assoc]
    _ = Dinv := by rw [hU_mul', Matrix.mul_one]

private lemma pgm_recState_coord_op (k : ℕ) {h : ℝ} (hh : 0 < h) (a : Fin k) :
    invSqrtMat (mixState (uniformSigns k) (recState k h)) *
      (weightedMoment (uniformSigns k) (recState k h) (signCoord a)).mat *
      invSqrtMat (mixState (uniformSigns k) (recState k h)) =
    siteOp a !![(0 : ℂ), 1; 1, 0] := by
  let lam : QubitVec k → ℝ := fun x => ∏ b : Fin k, if x b = 0 then (recC h) ^ 2 else (recD h) ^ 2
  have hpos : ∀ x : QubitVec k, 0 < lam x := fun x =>
    Finset.prod_pos fun b _ => by split_ifs <;> positivity [recC_pos h, recD_pos hh]
  have hdiag : (mixState (uniformSigns k) (recState k h)).m = Matrix.diagonal (fun x => (lam x : ℂ)) := by
    rw [mixState_recState_uniform k h]
    congr 1; funext x; dsimp only [lam]
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun b _ => by split_ifs <;> simp
  have hinv := invSqrtMat_diagonal_pos (mixState (uniformSigns k) (recState k h)) lam hpos hdiag
  have hsqrt_lam : ∀ x : QubitVec k,
      Real.sqrt (lam x) = ∏ b : Fin k, if x b = 0 then recC h else recD h := by
    intro x
    have hnn : 0 ≤ ∏ b : Fin k, if x b = 0 then recC h else recD h :=
      Finset.prod_nonneg fun b _ => by split_ifs <;> [exact (recC_pos h).le; exact (recD_pos hh).le]
    refine (Real.sqrt_eq_iff_eq_sq (hpos x).le hnn).mpr ?_
    dsimp only [lam]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun b _ => by split_ifs <;> rfl
  rw [hinv, weightedMoment_recState_uniform_coord k h a]
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, siteOp, Matrix.of_apply]
  by_cases hall : ∀ b : Fin k, b ≠ a → x b = y b
  · have ht : (∀ b : Fin k, b ≠ a → x b = y b) = True := eq_true hall
    simp only [ht, ↓reduceIte]
    by_cases hxa : x a = y a
    · simp only [hxa, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, mul_zero]
      generalize hy : y a = ya
      fin_cases ya <;> simp
    · simp only [ne_eq, hxa, not_false_eq_true, ↓reduceIte]
      have hlam_x : Real.sqrt (lam x) = (if x a = 0 then recC h else recD h) *
          ∏ b ∈ Finset.univ.erase a, if x b = 0 then recC h else recD h := by
        rw [hsqrt_lam x, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      have hlam_y : Real.sqrt (lam y) = (if y a = 0 then recC h else recD h) *
          ∏ b ∈ Finset.univ.erase a, if x b = 0 then recC h else recD h := by
        rw [hsqrt_lam y, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
        congr 1
        refine Finset.prod_congr rfl fun b hb => ?_
        rw [hall b (Finset.ne_of_mem_erase hb)]
      have hcd : (if x a = 0 then recC h else recD h) * (if y a = 0 then recC h else recD h) =
          recC h * recD h := by
        generalize hx : x a = xa at hxa ⊢
        generalize hy : y a = ya at hxa ⊢
        fin_cases xa <;> fin_cases ya <;> simp_all [mul_comm]
      have hrhs : (!![(0 : ℂ), 1; 1, 0]) (x a) (y a) = 1 := by
        generalize hx : x a = xa at hxa ⊢
        generalize hy : y a = ya at hxa ⊢
        fin_cases xa <;> fin_cases ya <;> simp_all
      rw [hrhs]
      have hprod_pos : 0 < ∏ b ∈ Finset.univ.erase a, if x b = 0 then recC h else recD h :=
        Finset.prod_pos fun b _ => by split_ifs <;> [exact recC_pos h; exact recD_pos hh]
      have hsq_prod : (∏ b ∈ Finset.univ.erase a, if x b = 0 then ((recC h) ^ 2 : ℂ) else ((recD h) ^ 2 : ℂ)) =
          (((∏ b ∈ Finset.univ.erase a, if x b = 0 then recC h else recD h) ^ 2 : ℝ) : ℂ) := by
        rw [← Finset.prod_pow, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun b _ => by split_ifs <;> simp
      rw [hlam_x, hlam_y, hsq_prod]
      have hne_c : (recC h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (recC_pos h).ne'
      have hne_d : (recD h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (recD_pos hh).ne'
      have hne_p : ((∏ b ∈ Finset.univ.erase a, if x b = 0 then recC h else recD h : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hprod_pos.ne'
      have hcd_c : ((if x a = 0 then recC h else recD h : ℝ) : ℂ) *
          ((if y a = 0 then recC h else recD h : ℝ) : ℂ) = (recC h : ℂ) * (recD h : ℂ) := by
        exact_mod_cast hcd
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow]
      have hne1 : ((if x a = 0 then recC h else recD h : ℝ) : ℂ) ≠ 0 := by
        split_ifs <;> assumption
      have hne2 : ((if y a = 0 then recC h else recD h : ℝ) : ℂ) ≠ 0 := by
        split_ifs <;> assumption
      field_simp [hne1, hne2, hne_p]
      rw [← hcd_c]
  · have hf : (∀ b : Fin k, b ≠ a → x b = y b) = False := eq_false hall
    simp only [hf, ↓reduceIte, zero_mul, mul_zero]

private lemma recState_trace_siteOp_X (k : ℕ) {h : ℝ} (_hh : 0 ≤ h) (a : Fin k) (s : SignVec k) :
    ((recState k h s).m * siteOp a !![(0 : ℂ), 1; 1, 0]).trace =
      ((2 * recC h * recD h * signCoord a s : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have hentry : ∀ x : QubitVec k,
      ((recState k h s).m * siteOp a !![(0 : ℂ), 1; 1, 0]) x x =
        (∏ b ∈ Finset.univ.erase a, (recKet1 h (s b)).vec (x b) * star ((recKet1 h (s b)).vec (x b))) *
          (((MState.pure (recKet1 h (s a))).m * !![(0 : ℂ), 1; 1, 0]) (x a) (x a)) :=
    fun x => recState_mul_siteOp h s a !![(0 : ℂ), 1; 1, 0] x x
  simp_rw [hentry]
  -- Split sum over QubitVec k into x a : Qubit and remaining coordinates
  let e : QubitVec k ≃ Qubit × (Finset.univ.erase a → Qubit) :=
    { toFun := fun x => (x a, fun b => x b.1)
      invFun := fun pq b => if hb : b = a then pq.1 else pq.2 ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩
      left_inv := fun x => by funext b; dsimp only; split_ifs with hb <;> [subst hb; skip] <;> rfl
      right_inv := fun pq => by
        ext
        · simp
        · rename_i b; simp [Finset.ne_of_mem_erase b.2] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ (q : Qubit) (r : Finset.univ.erase a → Qubit),
      (∏ b ∈ Finset.univ.erase a, (recKet1 h (s b)).vec (e.symm (q, r) b) * star ((recKet1 h (s b)).vec (e.symm (q, r) b))) *
        (((MState.pure (recKet1 h (s a))).m * !![(0 : ℂ), 1; 1, 0]) (e.symm (q, r) a) (e.symm (q, r) a)) =
      (∏ b : Finset.univ.erase a, (recKet1 h (s b.1)).vec (r b) * star ((recKet1 h (s b.1)).vec (r b))) *
        (((MState.pure (recKet1 h (s a))).m * !![(0 : ℂ), 1; 1, 0]) q q) := by
    intro q r
    congr 1
    · rw [← Finset.prod_coe_sort (Finset.univ.erase a)]
      refine Finset.prod_congr rfl fun b _ => ?_
      simp [e, Finset.ne_of_mem_erase b.2]
    · simp [e]
  simp_rw [hterm, ← Finset.sum_mul]
  have hprod_sum : ∑ r : Finset.univ.erase a → Qubit,
        ∏ b : Finset.univ.erase a, (recKet1 h (s b.1)).vec (r b) * star ((recKet1 h (s b.1)).vec (r b)) = 1 := by
    rw [(Fintype.prod_sum fun (b : Finset.univ.erase a) (q : Qubit) =>
      (recKet1 h (s b.1)).vec q * star ((recKet1 h (s b.1)).vec q)).symm]
    refine Finset.prod_eq_one fun b _ => ?_
    rw [Fin.sum_univ_two]
    have hnorm := recC_sq_add_recD_sq h
    have hnorm_c : (recC h : ℂ) ^ 2 + (recD h : ℂ) ^ 2 = 1 := by exact_mod_cast hnorm
    cases hsb : s b.1 <;> simp [recKet1, signVal] <;> linear_combination hnorm_c
  rw [Finset.sum_congr rfl fun q _ => by rw [hprod_sum, one_mul], Fin.sum_univ_two]
  have hpure : ∀ (q₁ q₂ : Qubit), (MState.pure (recKet1 h (s a))).m q₁ q₂ =
      (recKet1 h (s a)).vec q₁ * star ((recKet1 h (s a)).vec q₂) := fun _ _ => rfl
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hpure]
  cases hsa : s a <;> simp [recKet1, signCoord, signVal, hsa] <;> ring

private lemma optPred_recState_linear_mean (k : ℕ) {h : ℝ} (hh : 0 < h)
    (d_coeff : Fin k → ℝ) (s : SignVec k) :
    let n : SignVec k → ℝ := fun t => ∑ a : Fin k, d_coeff a * signCoord a t
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((recState k h s).m * optPred (uniformSigns k) (recState k h) θ n).trace.re =
      2 * recC h * recD h * n s := by
  intro n
  let p := uniformSigns k
  let ρ := mixState p (recState k h)
  have hcont_entry : ∀ i j : QubitVec k, IntervalIntegrable
      (fun θ : ℝ => optPred p (recState k h) θ n i j) MeasureTheory.volume 0 (Real.pi / 2) := fun i j =>
    ((continuous_apply j).comp ((continuous_apply i).comp (optPred_continuous p (recState k h) n))).intervalIntegrable _ _
  have hre : ∫ θ in (0 : ℝ)..(Real.pi / 2), ((recState k h s).m * optPred p (recState k h) θ n).trace.re =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), ((recState k h s).m * optPred p (recState k h) θ n).trace).re := by
    have hcont_tr : Continuous (fun θ : ℝ => ((recState k h s).m * optPred p (recState k h) θ n).trace) :=
      (continuous_const.mul (optPred_continuous p (recState k h) n)).matrix_trace
    exact Complex.reCLM.intervalIntegral_comp_comm
      (hcont_tr.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
  have htr_c : ((2 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((recState k h s).m * optPred p (recState k h) θ n).trace =
      ((recState k h s).m * (invSqrtMat ρ * (weightedMoment p (recState k h) n).mat * invSqrtMat ρ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    have hL : ∀ θ : ℝ, ∑ i : QubitVec k, ((recState k h s).m * optPred p (recState k h) θ n) i i =
        ∑ i : QubitVec k, ∑ j : QubitVec k, (recState k h s).m i j * optPred p (recState k h) θ n j i :=
      fun θ => Finset.sum_congr rfl fun i _ => Matrix.mul_apply
    have hR : ∑ i : QubitVec k, ((recState k h s).m *
          (invSqrtMat ρ * (weightedMoment p (recState k h) n).mat * invSqrtMat ρ)) i i =
        ∑ i : QubitVec k, ∑ j : QubitVec k, (recState k h s).m i j *
          (invSqrtMat ρ * (weightedMoment p (recState k h) n).mat * invSqrtMat ρ) j i :=
      Finset.sum_congr rfl fun i _ => Matrix.mul_apply
    simp_rw [hL]; rw [hR]
    have hint_i : ∀ i : QubitVec k, IntervalIntegrable
        (fun θ : ℝ => ∑ j : QubitVec k, (recState k h s).m i j * optPred p (recState k h) θ n j i)
        MeasureTheory.volume 0 (Real.pi / 2) := fun i =>
      intervalIntegrable_finsetSum Finset.univ _ fun j _ => (hcont_entry j i).const_mul _
    rw [intervalIntegral.integral_finsetSum fun i _ => hint_i i]
    have hinner : ∀ i : QubitVec k,
        ∫ θ in (0 : ℝ)..(Real.pi / 2), ∑ j : QubitVec k, (recState k h s).m i j * optPred p (recState k h) θ n j i =
        ∑ j : QubitVec k, (recState k h s).m i j * ∫ θ in (0 : ℝ)..(Real.pi / 2), optPred p (recState k h) θ n j i := by
      intro i
      rw [intervalIntegral.integral_finsetSum fun j _ => (hcont_entry j i).const_mul _]
      exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    simp_rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← (two_kernels_pgm_identity p (recState k h) n).1 j i]; ring
  have hM_lin : (weightedMoment p (recState k h) n).mat =
      ∑ a : Fin k, (d_coeff a : ℂ) • (weightedMoment p (recState k h) (signCoord a)).mat := by
    rw [weightedMoment_mat]
    simp_rw [weightedMoment_mat, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [n]
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2; ring
  have heval : ((recState k h s).m * (invSqrtMat ρ * (weightedMoment p (recState k h) n).mat * invSqrtMat ρ)).trace =
      ((2 * recC h * recD h * n s : ℝ) : ℂ) := by
    rw [hM_lin, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
    dsimp only [n]
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      pgm_recState_coord_op k hh a, recState_trace_siteOp_X k hh.le a s, ← Complex.ofReal_mul]
    congr 1; ring
  rw [hre]
  have hre2 := congrArg Complex.re (htr_c.trans heval)
  simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre2

private lemma one_sub_two_recC_recD_ge {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (1 / 2 : ℝ) * Real.exp (-4) ≤ 1 - 2 * recC h * recD h := by
  have hsum := recC_sq_add_recD_sq h
  have hsub := recC_sq_sub_recD_sq hh0
  have hc_nn : 0 ≤ recC h := (recC_pos h).le
  have hd_nn : 0 ≤ recD h := Real.sqrt_nonneg _
  have h2cd_le1 : 2 * recC h * recD h ≤ 1 := by
    nlinarith [sq_nonneg (recC h - recD h), hsum]
  have hdiff_sq : (1 - 2 * recC h * recD h) * (1 + 2 * recC h * recD h) = Real.exp (-4 * h) := by
    have h1 : (1 - 2 * recC h * recD h) * (1 + 2 * recC h * recD h) =
        (recC h ^ 2 - recD h ^ 2) ^ 2 := by nlinarith [hsum]
    rw [h1, hsub, ← Real.exp_nat_mul]
    congr 1; ring
  have hexp_ge : Real.exp (-4) ≤ Real.exp (-4 * h) := Real.exp_le_exp.mpr (by linarith)
  have hpos : 0 < 1 + 2 * recC h * recD h := by nlinarith [mul_nonneg hc_nn hd_nn]
  nlinarith

/-- **Lemma D.2, Assertion 2 (`eq:information-rademacher`, `sec_information.tex:166–171, 393–409`)**:
    For fair signs `χ`, linear target `n = ∑_a d_a χ_a` and Hermitian test `Q` on the first `r`
    replays (both allowed to depend on finite public data `ω ~ pub`),
    `|E[n Tr(τ_χ Q)]|² ≤ (4 e⁸) E[Tr(τ_χ Q²)] E[∑_{j < r} Γ_j(n)]`. -/
theorem lem_gain_information_rademacher {k r : ℕ} {Ω : Type} [Fintype Ω]
    {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (pub : ProbDistribution Ω)
    (τ : Ω → ∀ j, SignVec k → MState (d j))
    (d_coeff : Ω → Fin k → ℝ)
    (Q : Ω → Matrix (ReplayReg d r) (ReplayReg d r) ℂ)
    (hQ : ∀ ω, (Q ω)ᴴ = Q ω) :
    let p := uniformSigns k
    let n : Ω → SignVec k → ℝ := fun ω s => ∑ a : Fin k, d_coeff ω a * signCoord a s
    (∑ ω : Ω, (pub ω : ℝ) * ∑ s : SignVec k, (p s : ℝ) * n ω s *
        ((replayPrefix (τ ω) r s).m * Q ω).trace.re) ^ 2 ≤
      (4 * Real.exp 8) *
        (∑ ω : Ω, (pub ω : ℝ) * ∑ s : SignVec k, (p s : ℝ) *
          ((replayPrefix (τ ω) r s).m * (Q ω * Q ω)).trace.re) *
        (∑ ω : Ω, (pub ω : ℝ) * ∑ j ∈ Finset.range r, replayGamma p (τ ω) j (n ω)) := by
  intro p n
  let C_corr : ℝ := ∑ ω : Ω, (pub ω : ℝ) * ∑ s : SignVec k, (p s : ℝ) * n ω s *
    ((replayPrefix (τ ω) r s).m * Q ω).trace.re
  let E_Q2 : ℝ := ∑ ω : Ω, (pub ω : ℝ) * ∑ s : SignVec k, (p s : ℝ) *
    ((replayPrefix (τ ω) r s).m * (Q ω * Q ω)).trace.re
  let SumGamma : ℝ := ∑ ω : Ω, (pub ω : ℝ) * ∑ j ∈ Finset.range r, replayGamma p (τ ω) j (n ω)
  let c_rec : ℝ := ∫ h in (0 : ℝ)..1, 3 * h ^ 2 * (1 - 2 * recC h * recD h)
  -- Per-ω and per-h > 0 AM-GM bound
  have hper_omega : ∀ (ω : Ω) (α : ℝ), 0 < α →
      c_rec * |∑ s : SignVec k, (p s : ℝ) * n ω s * ((replayPrefix (τ ω) r s).m * Q ω).trace.re| ≤
        (α / 2) * (∑ j ∈ Finset.range r, replayGamma p (τ ω) j (n ω)) +
        (1 / (2 * α)) * (∑ s : SignVec k, (p s : ℝ) * ((replayPrefix (τ ω) r s).m * (Q ω * Q ω)).trace.re) := by
    intro ω α hα
    let τr : SignVec k → MState (ReplayReg d r) := replayPrefix (τ ω) r
    let Q_lift : Matrix (QubitVec k × ReplayReg d r) (QubitVec k × ReplayReg d r) ℂ :=
      (1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ Q ω
    have hQ_lift_H : Q_liftᴴ = Q_lift := by
      dsimp only [Q_lift]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQ ω]
    -- Telescope ∑_{j < r} Γ_j(n) = V_0(n) - V_r(n)
    have hteles : ∑ j ∈ Finset.range r, replayGamma p (τ ω) j (n ω) =
        ∫ h in (0 : ℝ)..1, 3 * h ^ 2 *
          (pgmRisk p (recState k h) (n ω) - pgmRisk p (fun s => recState k h s ⊗ᴹ τr s) (n ω)) := by
      have hsum : ∑ j ∈ Finset.range r, replayGamma p (τ ω) j (n ω) =
          replayV p (τ ω) 0 (n ω) - replayV p (τ ω) r (n ω) := by
        simp_rw [replayGamma_eq_sub]
        have := Finset.sum_range_sub' (fun j => replayV p (τ ω) j (n ω)) r
        exact this
      rw [hsum]
      unfold replayV replayRisk
      have h0 := intervalIntegrable_replayRisk_integrand p (replayPrefix (τ ω) 0) (n ω)
      have hr := intervalIntegrable_replayRisk_integrand p τr (n ω)
      rw [← intervalIntegral.integral_sub h0 hr]
      refine intervalIntegral.integral_congr fun h _ => ?_
      have hunit : pgmRisk p (fun s => recState k h s ⊗ᴹ replayPrefix (τ ω) 0 s) (n ω) =
          pgmRisk p (recState k h) (n ω) := pgmRisk_prod_unit p (recState k h) (n ω)
      rw [hunit, mul_sub]
    -- For every h > 0, compute inner product integrated over θ and bound by AM-GM
    have hfixed_h : ∀ h : ℝ, 0 < h →
        |(1 - 2 * recC h * recD h) *
            ∑ s : SignVec k, (p s : ℝ) * n ω s * ((τr s).m * Q ω).trace.re| ≤
          (α / 2) * (pgmRisk p (recState k h) (n ω) - pgmRisk p (fun s => recState k h s ⊗ᴹ τr s) (n ω)) +
          (1 / (2 * α)) * (∑ s : SignVec k, (p s : ℝ) * ((τr s).m * (Q ω * Q ω)).trace.re) := by
      intro h hh
      let fullS : SignVec k → MState (QubitVec k × ReplayReg d r) := fun s => recState k h s ⊗ᴹ τr s
      -- Identity: (2/π) ∫ pairInner (predDiff rec τr θ (n ω)) (J_θ Q_lift) = (1 - 2cd) * corr
      have hinner_eq : ∀ θ : ℝ,
          pairInner p fullS (predDiff p (recState k h) τr θ (n ω)) (J_theta θ Q_lift) =
            ∑ s : SignVec k, (p s : ℝ) *
              (n ω s - ((recState k h s).m * optPred p (recState k h) θ (n ω)).trace.re) *
              ((τr s).m * Q ω).trace.re := by
        intro θ
        let P0 := optPred p (recState k h) θ (n ω)
        let Pr := optPred p fullS θ (n ω)
        let Rr : SignVec k → Matrix (QubitVec k × ReplayReg d r) (QubitVec k × ReplayReg d r) ℂ ×
            Matrix (QubitVec k × ReplayReg d r) (QubitVec k × ReplayReg d r) ℂ :=
          fun s => ((J_theta_target θ (n ω) s).1 - (J_theta θ Pr s).1,
                    (J_theta_target θ (n ω) s).2 - (J_theta θ Pr s).2)
        let R0 : SignVec k → Matrix (QubitVec k × ReplayReg d r) (QubitVec k × ReplayReg d r) ℂ ×
            Matrix (QubitVec k × ReplayReg d r) (QubitVec k × ReplayReg d r) ℂ :=
          fun s => ((J_theta_target θ (n ω) s).1 - (J_theta θ (P0 ⊗ₖ (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ)) s).1,
                    (J_theta_target θ (n ω) s).2 - (J_theta θ (P0 ⊗ₖ (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ)) s).2)
        have hdecomp : predDiff p (recState k h) τr θ (n ω) =
            fun s => ((R0 s).1 - (Rr s).1, (R0 s).2 - (Rr s).2) := by
          funext s
          simp only [predDiff, R0, Rr, J_theta, P0, Pr, fullS, Matrix.conjTranspose_sub, smul_sub]
          ext <;> simp
        rw [hdecomp, pairInner_sub_left, (adjoint_pair_normal_eq p fullS θ (n ω)).2.1 Q_lift, sub_zero]
        unfold pairInner
        refine Finset.sum_congr rfl fun s _ => ?_
        have htr_re : ((τr s).m * Q ω).trace.im = 0 := by
          have hτH : (τr s).mᴴ = (τr s).m := (τr s).M.H
          have hconj : star ((τr s).m * Q ω).trace = ((τr s).m * Q ω).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hτH, hQ ω,
              Matrix.trace_mul_comm]
          have him := congrArg Complex.im hconj
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        have htr_eq : ((τr s).m * Q ω).trace = (((τr s).m * Q ω).trace.re : ℂ) :=
          Complex.ext rfl (by simp [htr_re])
        have h1 : ((fullS s).m * (R0 s).1ᴴ * (J_theta θ Q_lift s).1).trace.re =
            (Real.sin θ) ^ 2 * (n ω s - ((recState k h s).m * P0).trace.re) * ((τr s).m * Q ω).trace.re := by
          have hA : (R0 s).1 = ((Real.sin θ : ℂ) • ((n ω s : ℂ) • (1 : Matrix (QubitVec k) (QubitVec k) ℂ) - P0)) ⊗ₖ
              (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ) := by
            simp only [R0, J_theta_target, J_theta, Complex.ofReal_mul, ← smul_smul,
              Matrix.smul_kronecker, kronecker_sub_left, Matrix.one_kronecker_one, smul_sub]
          have hB : (J_theta θ Q_lift s).1 = (1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ ((Real.sin θ : ℂ) • Q ω) := by
            simp only [J_theta, Q_lift, Matrix.kronecker_smul]
          rw [hA, hB]
          change (((recState k h s).m ⊗ₖ (τr s).m) *
              (((Real.sin θ : ℂ) • ((n ω s : ℂ) • 1 - P0)) ⊗ₖ 1)ᴴ *
              (1 ⊗ₖ ((Real.sin θ : ℂ) • Q ω))).trace.re = _
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
            Matrix.trace_kronecker, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.trace_smul,
            Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal]
          have hconjP : ((recState k h s).m * ((n ω s : ℂ) • 1 - P0)ᴴ).trace.re =
              n ω s - ((recState k h s).m * P0).trace.re := by
            have hrecH : (recState k h s).mᴴ = (recState k h s).m := (recState k h s).M.H
            have hc : star ((recState k h s).m * ((n ω s : ℂ) • 1 - P0)ᴴ).trace =
                ((recState k h s).m * ((n ω s : ℂ) • 1 - P0)).trace := by
              rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                hrecH, Matrix.trace_mul_comm]
            have hre := congrArg Complex.re hc
            simp only [Complex.star_def, Complex.conj_re] at hre
            rw [hre, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
              Matrix.trace_smul, smul_eq_mul, (recState k h s).tr', mul_one, Complex.sub_re,
              Complex.ofReal_re]
          rw [htr_eq]
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, zero_mul, add_zero]
          rw [hconjP]; ring
        have h2 : ((fullS s).m * (R0 s).2ᴴ * (J_theta θ Q_lift s).2).trace.re =
            (Real.cos θ) ^ 2 * (n ω s - ((recState k h s).m * P0).trace.re) * ((τr s).m * Q ω).trace.re := by
          have hA : (R0 s).2 = ((Real.cos θ : ℂ) • ((n ω s : ℂ) • (1 : Matrix (QubitVec k) (QubitVec k) ℂ) - P0ᴴ)) ⊗ₖ
              (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ) := by
            simp only [R0, J_theta_target, J_theta, Complex.ofReal_mul, ← smul_smul,
              Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              Matrix.smul_kronecker, kronecker_sub_left, Matrix.one_kronecker_one, smul_sub]
          have hB : (J_theta θ Q_lift s).2 = (1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ ((Real.cos θ : ℂ) • Q ω) := by
            simp only [J_theta, hQ_lift_H, Q_lift, Matrix.kronecker_smul]
          rw [hA, hB]
          change (((recState k h s).m ⊗ₖ (τr s).m) *
              (((Real.cos θ : ℂ) • ((n ω s : ℂ) • 1 - P0ᴴ)) ⊗ₖ 1)ᴴ *
              (1 ⊗ₖ ((Real.cos θ : ℂ) • Q ω))).trace.re = _
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
            Matrix.trace_kronecker, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.trace_smul,
            Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Complex.star_def,
            Complex.conj_ofReal, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
            Matrix.trace_smul, smul_eq_mul, (recState k h s).tr', mul_one, htr_eq]
          simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
          ring
        change (p s : ℝ) * (((fullS s).m * (R0 s).1ᴴ * (J_theta θ Q_lift s).1).trace.re +
            ((fullS s).m * (R0 s).2ᴴ * (J_theta θ Q_lift s).2).trace.re) = _
        rw [h1, h2]
        dsimp only [P0]
        linear_combination (p s : ℝ) * (n ω s - ((recState k h s).m * optPred p (recState k h) θ (n ω)).trace.re) *
          ((τr s).m * Q ω).trace.re * Real.sin_sq_add_cos_sq θ
      have hQ_norm : ∀ θ : ℝ, pairNormSq p fullS (J_theta θ Q_lift) =
          ∑ s : SignVec k, (p s : ℝ) * ((τr s).m * (Q ω * Q ω)).trace.re := by
        intro θ
        unfold pairNormSq pairInner
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        have hcomp : ∀ (c : ℝ),
            ((fullS s).m * ((c : ℂ) • Q_lift)ᴴ * ((c : ℂ) • Q_lift)).trace.re =
              c ^ 2 * ((τr s).m * (Q ω * Q ω)).trace.re := by
          intro c
          change (((recState k h s).m ⊗ₖ (τr s).m) *
              ((c : ℂ) • ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ Q ω))ᴴ *
              ((c : ℂ) • ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ Q ω))).trace.re = _
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQ ω]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.mul_one, Matrix.mul_one, Matrix.trace_kronecker, (recState k h s).tr', one_mul,
            Matrix.mul_assoc]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul]
          ring
        change ((fullS s).m * ((Real.sin θ : ℂ) • Q_lift)ᴴ * ((Real.sin θ : ℂ) • Q_lift)).trace.re +
            ((fullS s).m * ((Real.cos θ : ℂ) • Q_liftᴴ)ᴴ * ((Real.cos θ : ℂ) • Q_liftᴴ)).trace.re = _
        rw [hQ_lift_H, hcomp (Real.sin θ), hcomp (Real.cos θ)]
        linear_combination ((τr s).m * (Q ω * Q ω)).trace.re * Real.sin_sq_add_cos_sq θ
      -- Integrate pointwise AM-GM over θ ∈ [0, π/2]
      have hcont_inner : IntervalIntegrable
          (fun θ : ℝ => pairInner p fullS (predDiff p (recState k h) τr θ (n ω)) (J_theta θ Q_lift))
          MeasureTheory.volume 0 (Real.pi / 2) := by
        simp_rw [hinner_eq]
        exact intervalIntegrable_finsetSum Finset.univ _ fun s _ =>
          ((continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp
            ((continuous_const.mul (optPred_continuous p (recState k h) (n ω))).matrix_trace)))).mul
              continuous_const).intervalIntegrable _ _
      have hcont_norm : IntervalIntegrable
          (fun θ : ℝ => pairNormSq p fullS (predDiff p (recState k h) τr θ (n ω)))
          MeasureTheory.volume 0 (Real.pi / 2) := by
        dsimp only [fullS]
        simp_rw [pairNormSq_predDiff_eq_sub]
        have h1 : Continuous (fun θ : ℝ => pairNormSq p (recState k h)
            (fun s => ((J_theta_target θ (n ω) s).1 - (J_theta θ (optPred p (recState k h) θ (n ω)) s).1,
                       (J_theta_target θ (n ω) s).2 - (J_theta θ (optPred p (recState k h) θ (n ω)) s).2))) := by
          have heq := funext fun θ => (adjoint_pair_normal_eq p (recState k h) θ (n ω)).2.2.1
          rw [heq]
          exact continuous_const.sub (Complex.continuous_re.comp
            ((continuous_const.mul (optPred_continuous p (recState k h) (n ω))).matrix_trace))
        have h2 : Continuous (fun θ : ℝ => pairNormSq p (fun s => recState k h s ⊗ᴹ τr s)
            (fun s => ((J_theta_target θ (n ω) s).1 - (J_theta θ (optPred p (fun s => recState k h s ⊗ᴹ τr s) θ (n ω)) s).1,
                       (J_theta_target θ (n ω) s).2 - (J_theta θ (optPred p (fun s => recState k h s ⊗ᴹ τr s) θ (n ω)) s).2))) := by
          have heq := funext fun θ => (adjoint_pair_normal_eq p (fun s => recState k h s ⊗ᴹ τr s) θ (n ω)).2.2.1
          rw [heq]
          exact continuous_const.sub (Complex.continuous_re.comp
            ((continuous_const.mul (optPred_continuous p (fun s => recState k h s ⊗ᴹ τr s) (n ω))).matrix_trace))
        exact (h1.sub h2).intervalIntegrable _ _
      have hint_inner : (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
            pairInner p fullS (predDiff p (recState k h) τr θ (n ω)) (J_theta θ Q_lift) =
          (1 - 2 * recC h * recD h) * ∑ s : SignVec k, (p s : ℝ) * n ω s * ((τr s).m * Q ω).trace.re := by
        simp_rw [hinner_eq]
        have hterm_int : ∀ s : SignVec k, IntervalIntegrable
            (fun θ : ℝ => (p s : ℝ) * (n ω s - ((recState k h s).m * optPred p (recState k h) θ (n ω)).trace.re) *
              ((τr s).m * Q ω).trace.re) MeasureTheory.volume 0 (Real.pi / 2) := fun s =>
          ((continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp
            ((continuous_const.mul (optPred_continuous p (recState k h) (n ω))).matrix_trace)))).mul
              continuous_const).intervalIntegrable _ _
        rw [intervalIntegral.integral_finsetSum fun s _ => hterm_int s, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hcont_s : Continuous (fun θ : ℝ => ((recState k h s).m * optPred p (recState k h) θ (n ω)).trace.re) :=
          Complex.continuous_re.comp ((continuous_const.mul (optPred_continuous p (recState k h) (n ω))).matrix_trace)
        have hrew : (fun θ : ℝ => (p s : ℝ) * (n ω s - ((recState k h s).m * optPred p (recState k h) θ (n ω)).trace.re) *
              ((τr s).m * Q ω).trace.re) =
            fun θ => ((p s : ℝ) * ((τr s).m * Q ω).trace.re) *
              (n ω s - ((recState k h s).m * optPred p (recState k h) θ (n ω)).trace.re) := by
          funext θ; ring
        rw [hrew, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub intervalIntegrable_const (hcont_s.intervalIntegrable _ _),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hmean := optPred_recState_linear_mean k hh (d_coeff ω) s
        have hpi : (2 / Real.pi) * (Real.pi / 2 * n ω s) = n ω s := by field_simp [Real.pi_pos.ne']
        have hmul : (2 / Real.pi) * (((p s : ℝ) * ((τr s).m * Q ω).trace.re) *
              (Real.pi / 2 * n ω s - ∫ θ in (0 : ℝ)..(Real.pi / 2), ((recState k h s).m * optPred p (recState k h) θ (n ω)).trace.re)) =
            ((p s : ℝ) * ((τr s).m * Q ω).trace.re) *
              ((2 / Real.pi) * (Real.pi / 2 * n ω s) - (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), ((recState k h s).m * optPred p (recState k h) θ (n ω)).trace.re) := by
          ring
        rw [hmul, hpi, hmean]; ring
      let C_Q2 : ℝ := (1 / (2 * α)) * ∑ s : SignVec k, (p s : ℝ) * ((τr s).m * (Q ω * Q ω)).trace.re
      have hpos_int := intervalIntegral.integral_mono_on (half_pos Real.pi_pos).le
        hcont_inner ((hcont_norm.const_mul (α / 2)).add (intervalIntegrable_const (c := C_Q2)))
        fun θ _ => by
          have h1 := (abs_le.mp (pairInner_abs_le_amgm p fullS
            (predDiff p (recState k h) τr θ (n ω)) (J_theta θ Q_lift) hα)).2
          rw [hQ_norm θ] at h1; exact h1
      have hcont_neg : IntervalIntegrable
          (fun θ : ℝ => -pairInner p fullS (predDiff p (recState k h) τr θ (n ω)) (J_theta θ Q_lift))
          MeasureTheory.volume 0 (Real.pi / 2) := hcont_inner.neg
      have hneg_int := intervalIntegral.integral_mono_on (half_pos Real.pi_pos).le
        hcont_neg ((hcont_norm.const_mul (α / 2)).add (intervalIntegrable_const (c := C_Q2)))
        fun θ _ => by
          have h1 := (abs_le.mp (pairInner_abs_le_amgm p fullS
            (predDiff p (recState k h) τr θ (n ω)) (J_theta θ Q_lift) hα)).1
          rw [hQ_norm θ] at h1; linarith
      rw [intervalIntegral.integral_neg] at hneg_int
      have hRHS_eq : (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
            ((α / 2) * pairNormSq p fullS (predDiff p (recState k h) τr θ (n ω)) + C_Q2) =
          (α / 2) * (pgmRisk p (recState k h) (n ω) - pgmRisk p fullS (n ω)) + C_Q2 := by
        rw [intervalIntegral.integral_add (hcont_norm.const_mul (α / 2)) (intervalIntegrable_const (c := C_Q2)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          mul_add]
        have hpi1 : (2 / Real.pi) * ((α / 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
              pairNormSq p fullS (predDiff p (recState k h) τr θ (n ω))) =
            (α / 2) * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
              pairNormSq p fullS (predDiff p (recState k h) τr θ (n ω))) := by ring
        have hpi2 : (2 / Real.pi) * (Real.pi / 2 * C_Q2) = C_Q2 := by
          field_simp [Real.pi_pos.ne']
        rw [hpi1, hpi2, two_kernels_predDiff_eq_sub_pgmRisk]
      rw [← hint_inner, abs_le]
      have h2pi_nn : 0 ≤ 2 / Real.pi := by positivity
      constructor
      · have hm := mul_le_mul_of_nonneg_left hneg_int h2pi_nn
        rw [hRHS_eq] at hm; dsimp only [C_Q2] at hm; linarith
      · have hm := mul_le_mul_of_nonneg_left hpos_int h2pi_nn
        rw [hRHS_eq] at hm; dsimp only [C_Q2] at hm; linarith
    -- Integrate hfixed_h against 3 h² dh on [0, 1]
    have hint_L : IntervalIntegrable
        (fun h : ℝ => 3 * h ^ 2 * |(1 - 2 * recC h * recD h) *
          ∑ s : SignVec k, (p s : ℝ) * n ω s * ((τr s).m * Q ω).trace.re|)
        MeasureTheory.volume 0 1 := by
      have hcont : Continuous (fun h : ℝ => 3 * h ^ 2 * |(1 - 2 * recC h * recD h) *
            ∑ s : SignVec k, (p s : ℝ) * n ω s * ((τr s).m * Q ω).trace.re|) :=
        (continuous_const.mul (continuous_id.pow 2)).mul
          (((continuous_const.sub ((continuous_const.mul continuous_recC).mul continuous_recD)).mul
            continuous_const).abs)
      exact hcont.intervalIntegrable _ _
    have hint_diff : IntervalIntegrable
        (fun h : ℝ => 3 * h ^ 2 * (pgmRisk p (recState k h) (n ω) - pgmRisk p (fun s => recState k h s ⊗ᴹ τr s) (n ω)))
        MeasureTheory.volume 0 1 := by
      have h0 := intervalIntegrable_replayRisk_integrand p (replayPrefix (τ ω) 0) (n ω)
      have hr := intervalIntegrable_replayRisk_integrand p τr (n ω)
      have hsub := h0.sub hr
      refine hsub.congr fun h _ => ?_
      have hunit : pgmRisk p (fun s => recState k h s ⊗ᴹ replayPrefix (τ ω) 0 s) (n ω) =
          pgmRisk p (recState k h) (n ω) :=
        pgmRisk_of_equiv (Equiv.prodPUnit (QubitVec k)) p _ _ (fun s i j => by
          change (recState k h s).m i.1 j.1 * unitMState.m i.2 j.2 = (recState k h s).m i.1 j.1
          rw [unitMState_mat]; cases i.2; cases j.2; simp) (n ω)
      rw [hunit, mul_sub]
    let C_Q2h : ℝ := (1 / (2 * α)) * ∑ s : SignVec k, (p s : ℝ) * ((τr s).m * (Q ω * Q ω)).trace.re
    have hcont_cQ2 : Continuous (fun h : ℝ => C_Q2h * (3 * h ^ 2)) :=
      continuous_const.mul (continuous_const.mul (continuous_id.pow 2))
    have hint_R : IntervalIntegrable
        (fun h : ℝ => 3 * h ^ 2 *
          ((α / 2) * (pgmRisk p (recState k h) (n ω) - pgmRisk p (fun s => recState k h s ⊗ᴹ τr s) (n ω)) +
           C_Q2h))
        MeasureTheory.volume 0 1 := by
      have hrew : (fun h : ℝ => 3 * h ^ 2 *
          ((α / 2) * (pgmRisk p (recState k h) (n ω) - pgmRisk p (fun s => recState k h s ⊗ᴹ τr s) (n ω)) +
           C_Q2h)) =
          fun h => (α / 2) * (3 * h ^ 2 * (pgmRisk p (recState k h) (n ω) - pgmRisk p (fun s => recState k h s ⊗ᴹ τr s) (n ω))) +
            C_Q2h * (3 * h ^ 2) := by
        funext h; ring
      rw [hrew]
      exact (hint_diff.const_mul (α / 2)).add (hcont_cQ2.intervalIntegrable _ _)
    have hmono : ∫ h in (0 : ℝ)..1, 3 * h ^ 2 * |(1 - 2 * recC h * recD h) *
            ∑ s : SignVec k, (p s : ℝ) * n ω s * ((τr s).m * Q ω).trace.re| ≤
          ∫ h in (0 : ℝ)..1, 3 * h ^ 2 *
            ((α / 2) * (pgmRisk p (recState k h) (n ω) - pgmRisk p (fun s => recState k h s ⊗ᴹ τr s) (n ω)) +
             C_Q2h) := by
      refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint_L hint_R fun h hh => ?_
      by_cases hh0 : h = 0
      · subst hh0; simp
      · exact mul_le_mul_of_nonneg_left (hfixed_h h (lt_of_le_of_ne hh.1 (Ne.symm hh0))) (by positivity)
    have hL_eval : ∫ h in (0 : ℝ)..1, 3 * h ^ 2 * |(1 - 2 * recC h * recD h) *
            ∑ s : SignVec k, (p s : ℝ) * n ω s * ((τr s).m * Q ω).trace.re| =
          c_rec * |∑ s : SignVec k, (p s : ℝ) * n ω s * ((τr s).m * Q ω).trace.re| := by
      have hcongr : ∀ h ∈ Set.uIcc (0 : ℝ) 1,
          3 * h ^ 2 * |(1 - 2 * recC h * recD h) *
              ∑ s : SignVec k, (p s : ℝ) * n ω s * ((τr s).m * Q ω).trace.re| =
            (3 * h ^ 2 * (1 - 2 * recC h * recD h)) *
              |∑ s : SignVec k, (p s : ℝ) * n ω s * ((τr s).m * Q ω).trace.re| := by
        intro h hh
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
        have hpos : 0 ≤ 1 - 2 * recC h * recD h :=
          le_trans (by positivity) (one_sub_two_recC_recD_ge hh.1 hh.2)
        rw [abs_mul, abs_of_nonneg hpos]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const]
    have hR_eval : ∫ h in (0 : ℝ)..1, 3 * h ^ 2 *
            ((α / 2) * (pgmRisk p (recState k h) (n ω) - pgmRisk p (fun s => recState k h s ⊗ᴹ τr s) (n ω)) +
             C_Q2h) =
          (α / 2) * (∑ j ∈ Finset.range r, replayGamma p (τ ω) j (n ω)) + C_Q2h := by
      have hrew : (fun h : ℝ => 3 * h ^ 2 *
          ((α / 2) * (pgmRisk p (recState k h) (n ω) - pgmRisk p (fun s => recState k h s ⊗ᴹ τr s) (n ω)) +
           C_Q2h)) =
          fun h => (α / 2) * (3 * h ^ 2 * (pgmRisk p (recState k h) (n ω) - pgmRisk p (fun s => recState k h s ⊗ᴹ τr s) (n ω))) +
            C_Q2h * (3 * h ^ 2) := by
        funext h; ring
      rw [hrew, intervalIntegral.integral_add (hint_diff.const_mul (α / 2)) (hcont_cQ2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_three_sq, mul_one, ← hteles]
    rw [hL_eval, hR_eval] at hmono
    exact hmono
  -- Average over public data ω ~ pub
  have hc_rec_ge : (1 / 2 : ℝ) * Real.exp (-4) ≤ c_rec := by
    unfold c_rec
    have hcont : Continuous (fun h : ℝ => 3 * h ^ 2 * (1 - 2 * recC h * recD h)) :=
      (continuous_const.mul (continuous_id.pow 2)).mul
        (continuous_const.sub ((continuous_const.mul continuous_recC).mul continuous_recD))
    have hcont_lb : Continuous (fun h : ℝ => 3 * h ^ 2 * ((1 / 2 : ℝ) * Real.exp (-4))) :=
      (continuous_const.mul (continuous_id.pow 2)).mul continuous_const
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hcont_lb.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      (hcont.intervalIntegrable _ _)
      fun h hh => mul_le_mul_of_nonneg_left (one_sub_two_recC_recD_ge hh.1 hh.2) (by positivity)
    rw [intervalIntegral.integral_mul_const, integral_three_sq, one_mul] at hmono
    exact hmono
  have hc_rec_pos : 0 < c_rec := lt_of_lt_of_le (by positivity) hc_rec_ge
  have havg_amgm : ∀ α : ℝ, 0 < α →
      c_rec * |C_corr| ≤ (α / 2) * SumGamma + (1 / (2 * α)) * E_Q2 := by
    intro α hα
    calc c_rec * |C_corr|
        ≤ c_rec * ∑ ω : Ω, (pub ω : ℝ) * |∑ s : SignVec k, (p s : ℝ) * n ω s * ((replayPrefix (τ ω) r s).m * Q ω).trace.re| := by
          refine mul_le_mul_of_nonneg_left ?_ hc_rec_pos.le
          calc |C_corr| ≤ ∑ ω : Ω, |(pub ω : ℝ) * ∑ s : SignVec k, (p s : ℝ) * n ω s * ((replayPrefix (τ ω) r s).m * Q ω).trace.re| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ ω : Ω, (pub ω : ℝ) * |∑ s : SignVec k, (p s : ℝ) * n ω s * ((replayPrefix (τ ω) r s).m * Q ω).trace.re| :=
                Finset.sum_congr rfl fun ω _ => by rw [abs_mul, abs_of_nonneg (prob_nonneg pub ω)]
      _ = ∑ ω : Ω, (pub ω : ℝ) * (c_rec * |∑ s : SignVec k, (p s : ℝ) * n ω s * ((replayPrefix (τ ω) r s).m * Q ω).trace.re|) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ ∑ ω : Ω, (pub ω : ℝ) * ((α / 2) * (∑ j ∈ Finset.range r, replayGamma p (τ ω) j (n ω)) +
            (1 / (2 * α)) * (∑ s : SignVec k, (p s : ℝ) * ((replayPrefix (τ ω) r s).m * (Q ω * Q ω)).trace.re)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hper_omega ω α hα) (prob_nonneg pub ω)
      _ = (α / 2) * SumGamma + (1 / (2 * α)) * E_Q2 := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          dsimp only [SumGamma, E_Q2]
          rw [Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> (refine Finset.sum_congr rfl fun ω _ => by ring)
  have hGamma_nn : 0 ≤ SumGamma :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (prob_nonneg pub ω)
      (Finset.sum_nonneg fun j _ => (lem_gain_quad_form p (replayPrefix (τ ω) j) (τ ω j)).2.1.nonneg (n ω))
  have hQ2_nn : 0 ≤ E_Q2 := by
    refine Finset.sum_nonneg fun ω _ => mul_nonneg (prob_nonneg pub ω) (Finset.sum_nonneg fun s _ =>
      mul_nonneg (prob_nonneg p s) ?_)
    have hpsd : (Q ω * Q ω).PosSemidef := by
      have h1 : Q ω * Q ω = (Q ω)ᴴ * Q ω := by rw [hQ ω]
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self (Q ω)
    have htr_nn : 0 ≤ ((replayPrefix (τ ω) r s).m * (Q ω * Q ω)).trace.re := by
      let QM : HermitianMat (ReplayReg d r) ℂ :=
        ⟨Q ω * Q ω, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hpsd.isHermitian.eq⟩
      have hM : 0 ≤ ⟪(replayPrefix (τ ω) r s).M, QM⟫ :=
        HermitianMat.inner_ge_zero (replayPrefix (τ ω) r s).nonneg (HermitianMat.zero_le_iff.mpr hpsd)
      rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex] at hM
      exact hM
    exact htr_nn
  have hsqrt := amgm_to_sqrt_le hGamma_nn hQ2_nn havg_amgm
  have hsq : (c_rec * |C_corr|) ^ 2 ≤ SumGamma * E_Q2 := by
    calc (c_rec * |C_corr|) ^ 2 ≤ (Real.sqrt (SumGamma * E_Q2)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hc_rec_pos.le (abs_nonneg C_corr)) hsqrt 2
      _ = SumGamma * E_Q2 := Real.sq_sqrt (mul_nonneg hGamma_nn hQ2_nn)
  rw [mul_pow, sq_abs] at hsq
  have hc_sq_ge : (1 / (4 * Real.exp 8) : ℝ) ≤ c_rec ^ 2 := by
    have h1 : ((1 / 2 : ℝ) * Real.exp (-4)) ^ 2 ≤ c_rec ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc_rec_ge 2
    have h2 : ((1 / 2 : ℝ) * Real.exp (-4)) ^ 2 = 1 / (4 * Real.exp 8) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have : (2 : ℕ) * (-4 : ℝ) = -8 := by norm_num
      rw [this, Real.exp_neg]; field_simp [Real.exp_pos 8]; norm_num
    linarith
  have hfin : (1 / (4 * Real.exp 8)) * C_corr ^ 2 ≤ SumGamma * E_Q2 :=
    le_trans (mul_le_mul_of_nonneg_right hc_sq_ge (sq_nonneg C_corr)) hsq
  have hmul := mul_le_mul_of_nonneg_left hfin (by positivity : 0 ≤ 4 * Real.exp 8)
  have hcancel : (4 * Real.exp 8) * ((1 / (4 * Real.exp 8)) * C_corr ^ 2) = C_corr ^ 2 := by
    field_simp [(Real.exp_pos 8).ne']
  linarith

/-! #### Assertion 3: Entropy-Prediction Bridge & Field Bound (`eq:entropy-prediction`, `sec_information.tex:411–463`) -/

/-- **Lemma D.2, Assertion 3a (Holevo bound, `eq:entropy-prediction`)**:
    `G_j = ∑_a Γ_j(χ_a) ≤ (3 / π) * I(χ : B_j)` (both fixed and averaged over public data `pub`). -/
theorem lem_gain_holevo_bound {k : ℕ} {Ω d_prev dB : Type}
    [Fintype Ω] [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (pub : ProbDistribution Ω) (p : ProbDistribution (SignVec k))
    (τ_prev : Ω → SignVec k → MState d_prev) (τ_B : Ω → SignVec k → MState dB) :
    ∑ ω : Ω, (pub ω : ℝ) * ∑ a : Fin k, replayGain p (τ_prev ω) (τ_B ω) (signCoord a) ≤
      (3 / Real.pi) * ∑ ω : Ω, (pub ω : ℝ) * holevoInfo p (τ_B ω) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hbridge := record_h_bridge_bound p (τ_prev ω) (τ_B ω)
  have hgain : ∑ a : Fin k, replayGain p (τ_prev ω) (τ_B ω) (signCoord a) =
      ∑ a : Fin k, ∫ h in (0 : ℝ)..1, 3 * h ^ 2 *
        (pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev ω s) (signCoord a) -
         pgmRisk p (fun s => (recState k h s ⊗ᴹ τ_prev ω s) ⊗ᴹ τ_B ω s) (signCoord a)) :=
    Finset.sum_congr rfl fun a _ => replayGain_eq_integral_sub p (τ_prev ω) (τ_B ω) (signCoord a)
  have hle : ∑ a : Fin k, replayGain p (τ_prev ω) (τ_B ω) (signCoord a) ≤
      (3 / Real.pi) * holevoInfo p (τ_B ω) := by
    rw [hgain]
    have hcomb : Real.pi * ∑ a : Fin k, ∫ h in (0 : ℝ)..1, 3 * h ^ 2 *
          (pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev ω s) (signCoord a) -
           pgmRisk p (fun s => (recState k h s ⊗ᴹ τ_prev ω s) ⊗ᴹ τ_B ω s) (signCoord a)) ≤
        3 * holevoInfo p (τ_B ω) := le_trans hbridge.1 hbridge.2
    have hdiv := div_le_div_of_nonneg_right hcomb Real.pi_pos.le
    rw [mul_div_cancel_left₀ _ Real.pi_pos.ne', mul_div_right_comm] at hdiv
    exact hdiv
  have hmul := mul_le_mul_of_nonneg_left hle (prob_nonneg pub ω)
  linarith

/-- Unitary time evolution of a mixed state: `σ ↦ U(t) σ U(t)ᴴ` where `U(t) = exp(-i t H)`. -/
noncomputable def evolveState {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) (σ : MState d) : MState d :=
  σ.uConj ⟨unitaryEvol H t, unitaryEvol_unitary H t⟩

lemma evolveState_mat {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) (σ : MState d) :
    (evolveState H t σ).m = unitaryEvol H t * σ.m * (unitaryEvol H t)ᴴ := by
  change (unitaryEvol H t) * σ.m * (unitaryEvol H t)ᴴ = _
  rfl

lemma evolveState_zero {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (σ : MState d) :
    evolveState H 0 σ = σ := by
  apply MState.ext; apply HermitianMat.ext
  change (evolveState H 0 σ).m = σ.m
  rw [evolveState_mat, unitaryEvol_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

lemma Sᵥₙ_evolveState {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) (σ : MState d) :
    Sᵥₙ (evolveState H t σ) = Sᵥₙ σ :=
  Sᵥₙ_uConj σ ⟨unitaryEvol H t, unitaryEvol_unitary H t⟩

private lemma hasDerivAt_unitaryEvol_entry {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) (i j : d) :
    HasDerivAt (fun s : ℝ => unitaryEvol H s i j) ((((-Complex.I) • H.mat) * unitaryEvol H t) i j) t := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedSpace ℝ (Matrix d d ℂ) := NormedSpace.restrictScalars ℝ ℂ (Matrix d d ℂ)
  let L : Matrix d d ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbound : ∀ A : Matrix d d ℂ, ‖L A‖ ≤ 1 * ‖A‖ := by
    intro A
    rw [one_mul]
    let ej : EuclideanSpace ℂ d := WithLp.toLp 2 (fun k : d => if k = j then (1 : ℂ) else 0)
    have hej_norm : ‖ej‖ = 1 := by
      have hsq : ‖ej‖ ^ 2 = 1 := by
        simp only [EuclideanSpace.norm_sq_eq, ej]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      nlinarith [norm_nonneg ej]
    have hmul : (Matrix.toEuclideanCLM (𝕜 := ℂ) A ej).ofLp i = A i j := by
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, ej]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    have hle1 : ‖A i j‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A ej‖ := by
      have hsq : ‖A i j‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A ej‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← hmul]
        exact Finset.single_le_sum (f := fun k : d => ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A ej).ofLp k‖ ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [norm_nonneg (A i j), norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A ej)]
    calc ‖L A‖ = ‖A i j‖ := rfl
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A ej‖ := hle1
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖ej‖ := ContinuousLinearMap.le_opNorm _ ej
      _ = ‖A‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hej_norm, mul_one]
  let Lc : Matrix d d ℂ →L[ℝ] ℂ := L.mkContinuous 1 hbound
  exact Lc.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_unitaryEvol H t)

private lemma hasDerivAt_unitaryEvol_pi {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => unitaryEvol H s) (((-Complex.I) • H.mat) * unitaryEvol H t) t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hasDerivAt_unitaryEvol_entry H t i j

private lemma continuous_unitaryEvol_pi {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) : Continuous (fun s : ℝ => unitaryEvol H s) :=
  continuous_iff_continuousAt.mpr fun t => matrix_hasDerivAt_continuousAt (hasDerivAt_unitaryEvol_pi H t)

/-- Bijection between binary sign strings `SignVec k` and computational basis `QubitVec k`. -/
private def signToQubit {k : ℕ} (s : SignVec k) : QubitVec k :=
  fun a => if s a then 0 else 1

private def qubitToSign {k : ℕ} (q : QubitVec k) : SignVec k :=
  fun a => q a == 0

private lemma qubitToSign_signToQubit {k : ℕ} (s : SignVec k) :
    qubitToSign (signToQubit s) = s := by
  funext a; unfold qubitToSign signToQubit; cases s a <;> decide

private lemma signToQubit_qubitToSign {k : ℕ} (q : QubitVec k) :
    signToQubit (qubitToSign q) = q := by
  funext a; unfold signToQubit qubitToSign; generalize hq : q a = qa; fin_cases qa <;> decide

/-- Single-qubit record-basis matrix `B₁(h) = [[c, c], [d, -d]]` mapping `|0⟩ ↦ |φ_+⟩, |1⟩ ↦ |φ_-⟩`. -/
private noncomputable def recBasis1 (h : ℝ) : Matrix Qubit Qubit ℂ :=
  !![(recC h : ℂ), (recC h : ℂ); (recD h : ℂ), -(recD h : ℂ)]

/-- Explicit inverse `B₁(h)⁻¹ = (2 c d)⁻¹ [[d, c], [d, -c]]` for `h > 0`. -/
private noncomputable def recBasis1Inv (h : ℝ) : Matrix Qubit Qubit ℂ :=
  (((2 * recC h * recD h : ℝ) : ℂ)⁻¹) • !![(recD h : ℂ), (recC h : ℂ); (recD h : ℂ), -(recC h : ℂ)]

/-- `k`-qubit tensor product basis matrix `B_N(h) = B₁(h)^{⊗ k}`. -/
private noncomputable def recBasisN (k : ℕ) (h : ℝ) : Matrix (QubitVec k) (QubitVec k) ℂ :=
  Matrix.of fun x y => ∏ a : Fin k, recBasis1 h (x a) (y a)

/-- `k`-qubit tensor product inverse basis matrix `B_N(h)⁻¹ = (B₁(h)⁻¹)^{⊗ k}`. -/
private noncomputable def recBasisNInv (k : ℕ) (h : ℝ) : Matrix (QubitVec k) (QubitVec k) ℂ :=
  Matrix.of fun x y => ∏ a : Fin k, recBasis1Inv h (x a) (y a)

private lemma recBasis1_mul_inv {h : ℝ} (hh : 0 < h) : recBasis1 h * recBasis1Inv h = 1 := by
  have hc : (recC h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (recC_pos h).ne'
  have hd : (recD h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (recD_pos hh).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [recBasis1, recBasis1Inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hc, hd] <;> ring

private lemma recBasis1Inv_mul {h : ℝ} (hh : 0 < h) : recBasis1Inv h * recBasis1 h = 1 := by
  have hc : (recC h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (recC_pos h).ne'
  have hd : (recD h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (recD_pos hh).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [recBasis1, recBasis1Inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hc, hd] <;> ring

private lemma recBasisN_mul_inv (k : ℕ) {h : ℝ} (hh : 0 < h) :
    recBasisN k h * recBasisNInv k h = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ z : QubitVec k,
      recBasisN k h x z * recBasisNInv k h z y =
        ∏ a : Fin k, recBasis1 h (x a) (z a) * recBasis1Inv h (z a) (y a) := fun z => by
    simp only [recBasisN, recBasisNInv, Matrix.of_apply, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [(Fintype.prod_sum fun (a : Fin k) (q : Qubit) => recBasis1 h (x a) q * recBasis1Inv h q (y a)).symm]
  have h1 : ∀ a : Fin k,
      ∑ q : Qubit, recBasis1 h (x a) q * recBasis1Inv h q (y a) = if x a = y a then 1 else 0 := fun a => by
    have hmul := congrFun₂ (recBasis1_mul_inv hh) (x a) (y a)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  simp_rw [h1]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ a : Fin k, x a ≠ y a := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨a, ha⟩
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

private lemma recBasisNInv_mul (k : ℕ) {h : ℝ} (hh : 0 < h) :
    recBasisNInv k h * recBasisN k h = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ z : QubitVec k,
      recBasisNInv k h x z * recBasisN k h z y =
        ∏ a : Fin k, recBasis1Inv h (x a) (z a) * recBasis1 h (z a) (y a) := fun z => by
    simp only [recBasisN, recBasisNInv, Matrix.of_apply, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [(Fintype.prod_sum fun (a : Fin k) (q : Qubit) => recBasis1Inv h (x a) q * recBasis1 h q (y a)).symm]
  have h1 : ∀ a : Fin k,
      ∑ q : Qubit, recBasis1Inv h (x a) q * recBasis1 h q (y a) = if x a = y a then 1 else 0 := fun a => by
    have hmul := congrFun₂ (recBasis1Inv_mul hh) (x a) (y a)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  simp_rw [h1]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ a : Fin k, x a ≠ y a := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨a, ha⟩
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

private lemma recBasisNInv_mul_recState_row {k : ℕ} {h : ℝ} (hh : 0 < h) (s : SignVec k)
    (q y : QubitVec k) :
    (recBasisNInv k h * (recState k h s).m) q y =
      if q = signToQubit s then star ((recKetN k h s).vec y) else 0 := by
  have hcol : ∀ x : QubitVec k, (recKetN k h s).vec x = recBasisN k h x (signToQubit s) := by
    intro x
    change ∏ a : Fin k, (recKet1 h (s a)).vec (x a) = ∏ a : Fin k, recBasis1 h (x a) (signToQubit s a)
    refine Finset.prod_congr rfl fun a _ => ?_
    generalize hxa : x a = xa
    cases hsa : s a <;> fin_cases xa <;> simp [recKet1, recBasis1, signToQubit, signVal, hsa]
  rw [Matrix.mul_apply]
  have hterm : ∀ z : QubitVec k,
      recBasisNInv k h q z * (recState k h s).m z y =
        (recBasisNInv k h q z * recBasisN k h z (signToQubit s)) * star ((recKetN k h s).vec y) := by
    intro z
    change recBasisNInv k h q z * ((recKetN k h s).vec z * star ((recKetN k h s).vec y)) = _
    rw [hcol z]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Matrix.mul_apply, recBasisNInv_mul k hh, Matrix.one_apply]
  split_ifs <;> simp

/-- Key block-diagonal action on `recState ⊗ τ_prev ⊗ τ_B`:
    conjugating a block-diagonal operator `q ↦ A (qubitToSign q)` by `(B_N ⊗ 1 ⊗ 1)` acts on branch `s`
    purely as `1 ⊗ A s`. -/
private lemma recBasis_blockOp_mul_state {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    {h : ℝ} (hh : 0 < h) (A : SignVec k → Matrix dB dB ℂ)
    (τ_prev : SignVec k → MState d_prev) (τ_B : SignVec k → MState dB) (s : SignVec k) :
    let B : Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
      (recBasisN k h ⊗ₖ (1 : Matrix d_prev d_prev ℂ)) ⊗ₖ (1 : Matrix dB dB ℂ)
    let Binv : Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
      (recBasisNInv k h ⊗ₖ (1 : Matrix d_prev d_prev ℂ)) ⊗ₖ (1 : Matrix dB dB ℂ)
    let Ablk : Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
      Matrix.of fun i j => if i.1 = j.1 then A (qubitToSign i.1.1) i.2 j.2 else 0
    (B * Ablk * Binv) * (((recState k h s ⊗ᴹ τ_prev s) ⊗ᴹ τ_B s).m) =
      ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ A s) *
        (((recState k h s ⊗ᴹ τ_prev s) ⊗ᴹ τ_B s).m) := by
  intro B Binv Ablk
  have hBinv_state : Binv * (((recState k h s ⊗ᴹ τ_prev s) ⊗ᴹ τ_B s).m) =
      ((recBasisNInv k h * (recState k h s).m) ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B s).m := by
    dsimp only [Binv]
    change ((recBasisNInv k h ⊗ₖ 1) ⊗ₖ 1) * (((recState k h s).m ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B s).m) = _
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hAblk_act : Ablk * (Binv * (((recState k h s ⊗ᴹ τ_prev s) ⊗ᴹ τ_B s).m)) =
      ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ A s) *
        (Binv * (((recState k h s ⊗ᴹ τ_prev s) ⊗ᴹ τ_B s).m)) := by
    rw [hBinv_state]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i.1, Finset.sum_eq_single i.1]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Ablk, Matrix.of_apply, ↓reduceIte, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hq : i.1.1 = signToQubit s
      · rw [hq, qubitToSign_signToQubit, one_mul]
      · rw [recBasisNInv_mul_recState_row hh s i.1.1 j.1.1]
        simp [hq]
    · intro x _ hx; refine Finset.sum_eq_zero fun b _ => ?_; simp [Matrix.kroneckerMap_apply, Ne.symm hx]
    · simp
    · intro x _ hx; refine Finset.sum_eq_zero fun b _ => ?_; simp [Ablk, Ne.symm hx]
    · simp
  have hBBinv : B * Binv = 1 := by
    dsimp only [B, Binv]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, recBasisN_mul_inv k hh,
      Matrix.mul_one, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hcomm : B * ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ A s) =
      ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ A s) * B := by
    dsimp only [B]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  calc (B * Ablk * Binv) * (((recState k h s ⊗ᴹ τ_prev s) ⊗ᴹ τ_B s).m)
      = B * (Ablk * (Binv * (((recState k h s ⊗ᴹ τ_prev s) ⊗ᴹ τ_B s).m))) := by
          simp only [Matrix.mul_assoc]
    _ = B * (((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ A s) *
          (Binv * (((recState k h s ⊗ᴹ τ_prev s) ⊗ᴹ τ_B s).m))) := by rw [hAblk_act]
    _ = ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ A s) *
          ((B * Binv) * (((recState k h s ⊗ᴹ τ_prev s) ⊗ᴹ τ_B s).m)) := by
          rw [← Matrix.mul_assoc B, hcomm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hBBinv, Matrix.one_mul]

private lemma condInfoJ_const_zero {S d_old dB : Type} [Fintype S]
    [Fintype d_old] [DecidableEq d_old] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (oldState : S → MState d_old) (σ₀ : MState dB) :
    condInfoJ p oldState (fun _ => σ₀) = 0 := by
  unfold condInfoJ
  have hmix : mixState p (fun s => oldState s ⊗ᴹ σ₀) = mixState p oldState ⊗ᴹ σ₀ := by
    apply MState.ext; apply HermitianMat.ext
    change (mixState p (fun s => oldState s ⊗ᴹ σ₀)).m = (mixState p oldState ⊗ᴹ σ₀).m
    ext i j
    rw [mixState_mat]
    change (∑ s : S, ((p s : ℝ) : ℂ) • ((oldState s).m ⊗ₖ σ₀.m)) i j =
      ((mixState p oldState).m ⊗ₖ σ₀.m) i j
    rw [mixState_mat, kronecker_sum_left]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hmix, Sᵥₙ_prod, ← Finset.sum_mul, p.normalized, one_mul]
  ring

private lemma pairInner_J_theta_const_one_eq_zero {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ : ℝ)
    (K : Matrix d d ℂ) (hK : Kᴴ = -K) :
    pairInner p ρ_s (J_theta θ (optPred p ρ_s θ (fun _ => (1 : ℝ)))) (J_theta_prime θ K) = 0 := by
  have hzero : pairNormSq p ρ_s (J_theta θ (optPred p ρ_s θ (fun _ => (1 : ℝ)) - 1)) = 0 := by
    have hpyth := (adjoint_pair_normal_eq p ρ_s θ (fun _ => (1 : ℝ))).2.2.2 (1 : Matrix d d ℂ)
    have h1 : (fun s : S => ((J_theta_target θ (fun _ => (1 : ℝ)) s).1 - (J_theta θ (1 : Matrix d d ℂ) s).1,
                             (J_theta_target θ (fun _ => (1 : ℝ)) s).2 - (J_theta θ (1 : Matrix d d ℂ) s).2)) =
        fun _ => (0, 0) := by
      funext s; simp [J_theta_target, J_theta]
    have h0 : pairNormSq p ρ_s (fun _ : S => ((0 : Matrix d d ℂ), (0 : Matrix d d ℂ))) = 0 := by
      unfold pairNormSq pairInner; simp
    rw [h1, h0] at hpyth
    have hnn1 := pairNormSq_nonneg p ρ_s (fun s : S =>
      ((J_theta_target θ (fun _ => (1 : ℝ)) s).1 - (J_theta θ (optPred p ρ_s θ (fun _ => (1 : ℝ))) s).1,
       (J_theta_target θ (fun _ => (1 : ℝ)) s).2 - (J_theta θ (optPred p ρ_s θ (fun _ => (1 : ℝ))) s).2))
    have hnn2 := pairNormSq_nonneg p ρ_s (J_theta θ (optPred p ρ_s θ (fun _ => (1 : ℝ)) - 1))
    linarith
  have hdiff_zero := pairInner_eq_zero_of_normSq_zero p ρ_s hzero (J_theta_prime θ K)
  have hsub : J_theta θ (optPred p ρ_s θ (fun _ => (1 : ℝ)) - 1) =
      fun s : S => ((J_theta θ (optPred p ρ_s θ (fun _ => (1 : ℝ))) s).1 - (J_theta θ (1 : Matrix d d ℂ) s).1,
                    (J_theta θ (optPred p ρ_s θ (fun _ => (1 : ℝ))) s).2 - (J_theta θ (1 : Matrix d d ℂ) s).2) := by
    funext s; simp only [J_theta, Matrix.conjTranspose_sub, smul_sub]
  rw [hsub, pairInner_sub_left] at hdiff_zero
  have hone : pairInner p ρ_s (J_theta θ (1 : Matrix d d ℂ)) (J_theta_prime θ K) = 0 := by
    rw [pairInner_J_theta_J_theta_prime p ρ_s θ (1 : Matrix d d ℂ) K hK,
      Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.mul_zero, Matrix.trace_zero]
    simp
  linarith

private lemma pairInner_old_kron_one_right_K_eq_zero {S d_old dB : Type} [Fintype S]
    [Fintype d_old] [DecidableEq d_old] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (ρ_s : S → MState (d_old × dB)) (θ : ℝ)
    (P : Matrix d_old d_old ℂ) (K : Matrix dB dB ℂ) (hK : Kᴴ = -K) :
    pairInner p ρ_s (J_theta θ (P ⊗ₖ (1 : Matrix dB dB ℂ)))
      (J_theta_prime θ ((1 : Matrix d_old d_old ℂ) ⊗ₖ K)) = 0 := by
  have hK' : ((1 : Matrix d_old d_old ℂ) ⊗ₖ K)ᴴ = -((1 : Matrix d_old d_old ℂ) ⊗ₖ K) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hK]
    ext i j; simp [Matrix.kroneckerMap_apply]
  rw [pairInner_J_theta_J_theta_prime p ρ_s θ (P ⊗ₖ (1 : Matrix dB dB ℂ))
    ((1 : Matrix d_old d_old ℂ) ⊗ₖ K) hK']
  have hcomm : ((1 : Matrix d_old d_old ℂ) ⊗ₖ K) * (P ⊗ₖ (1 : Matrix dB dB ℂ)) =
      (P ⊗ₖ (1 : Matrix dB dB ℂ)) * ((1 : Matrix d_old d_old ℂ) ⊗ₖ K) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  have htr0 : (((1 : Matrix d_old d_old ℂ) ⊗ₖ K) *
      ((mixState p ρ_s).m * (P ⊗ₖ (1 : Matrix dB dB ℂ)) -
        (P ⊗ₖ (1 : Matrix dB dB ℂ)) * (mixState p ρ_s).m)).trace = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub,
      ← Matrix.mul_assoc ((1 : Matrix d_old d_old ℂ) ⊗ₖ K) (P ⊗ₖ (1 : Matrix dB dB ℂ)),
      hcomm, Matrix.mul_assoc (P ⊗ₖ (1 : Matrix dB dB ℂ)),
      Matrix.trace_mul_comm (P ⊗ₖ (1 : Matrix dB dB ℂ)), Matrix.mul_assoc, sub_self]
  rw [htr0, Complex.zero_re, mul_zero]

private lemma mul_conjTranspose_eq_of_mul_eq {d : Type} [Fintype d] [DecidableEq d]
    {A B : Matrix d d ℂ} {ρ : MState d} (h : A * ρ.m = B * ρ.m) :
    ρ.m * Aᴴ = ρ.m * Bᴴ := by
  have hρH : ρ.mᴴ = ρ.m := ρ.M.H
  calc ρ.m * Aᴴ = (A * ρ.m)ᴴ := by rw [Matrix.conjTranspose_mul, hρH]
    _ = (B * ρ.m)ᴴ := by rw [h]
    _ = ρ.m * Bᴴ := by rw [Matrix.conjTranspose_mul, hρH]

/-- Exact time derivative of `t ↦ condInfoJ p (oldState h) (τ_B t)` along a controlled field
    `H(χ) = H₀ + λ ∑_i x_i(χ) T_i` (`sec_information.tex:445`). -/
private lemma condInfoJ_field_deriv {k : ℕ} {ι d_prev dB : Type}
    [Fintype ι] [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k))
    (τ_prev : SignVec k → MState d_prev) (σ₀ : MState dB)
    (H₀ : HermitianMat dB ℂ) (lam : ℝ) (x : ι → SignVec k → ℝ) (T : ι → HermitianMat dB ℂ)
    {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    let H_tot : SignVec k → HermitianMat dB ℂ := fun s => H₀ + ∑ i : ι, (lam * x i s) • T i
    let oldState : SignVec k → MState (QubitVec k × d_prev) := fun s => recState k h s ⊗ᴹ τ_prev s
    let τ_B : ℝ → SignVec k → MState dB := fun t s => evolveState (H_tot s) t σ₀
    let newState : ℝ → SignVec k → MState ((QubitVec k × d_prev) × dB) := fun t s => oldState s ⊗ᴹ τ_B t s
    HasDerivAt (fun t => condInfoJ p oldState (τ_B t))
      (Real.pi * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∑ i : ι, pairInner p (newState t₀)
          (predDiff p oldState (τ_B t₀) θ (x i))
          (J_theta_prime θ ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
            ((-Complex.I * (lam : ℂ)) • (T i).mat))))) t₀ := by
  intro H_tot oldState τ_B newState
  -- Build t-congruence G(t) = B * U_blk(t) * Binv
  let B : Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
    (recBasisN k h ⊗ₖ (1 : Matrix d_prev d_prev ℂ)) ⊗ₖ (1 : Matrix dB dB ℂ)
  let Binv : Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
    (recBasisNInv k h ⊗ₖ (1 : Matrix d_prev d_prev ℂ)) ⊗ₖ (1 : Matrix dB dB ℂ)
  let Ublk : ℝ → Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
    fun t => Matrix.of fun i j =>
      if i.1 = j.1 then unitaryEvol (H_tot (qubitToSign i.1.1)) (t - t₀) i.2 j.2 else 0
  let Ublk' : Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
    Matrix.of fun i j =>
      if i.1 = j.1 then ((-Complex.I) • (H_tot (qubitToSign i.1.1)).mat) i.2 j.2 else 0
  let G : ℝ → Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
    fun t => B * Ublk t * Binv
  let G' : Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
    B * Ublk' * Binv
  have hBBinv : B * Binv = 1 := by
    dsimp only [B, Binv]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, recBasisN_mul_inv k hh,
      Matrix.mul_one, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hG0 : G t₀ = 1 := by
    have hU0 : Ublk t₀ = 1 := by
      ext i j
      simp only [Ublk, Matrix.of_apply, sub_self, unitaryEvol_zero, Matrix.one_apply]
      by_cases h1 : i.1 = j.1
      · by_cases h2 : i.2 = j.2
        · have hp : i = j := Prod.ext h1 h2; simp [hp]
        · have hp : i ≠ j := fun hc => h2 (congrArg Prod.snd hc); simp [h1, h2, hp]
      · have hp : i ≠ j := fun hc => h1 (congrArg Prod.fst hc); simp [h1, hp]
    dsimp only [G]; rw [hU0, Matrix.mul_one, hBBinv]
  have hU_deriv : HasDerivAt Ublk Ublk' t₀ := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    by_cases h1 : i.1 = j.1
    · have hfn : (fun t : ℝ => Ublk t i j) =
          fun t => unitaryEvol (H_tot (qubitToSign i.1.1)) (t - t₀) i.2 j.2 := by
        funext t; simp [Ublk, h1]
      rw [hfn]
      let shift : ℝ → ℝ := fun t => t - t₀
      have hsub : HasDerivAt shift 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
      have hd0 : HasDerivAt (fun s : ℝ => unitaryEvol (H_tot (qubitToSign i.1.1)) s i.2 j.2)
          ((((-Complex.I) • (H_tot (qubitToSign i.1.1)).mat) * unitaryEvol (H_tot (qubitToSign i.1.1)) 0) i.2 j.2)
          (shift t₀) := by
        dsimp only [shift]; rw [sub_self]
        exact hasDerivAt_unitaryEvol_entry (H_tot (qubitToSign i.1.1)) 0 i.2 j.2
      have hd1 := hd0.scomp t₀ hsub
      refine hd1.congr_deriv ?_
      simp [Ublk', h1, unitaryEvol_zero]
    · have hfn : (fun t : ℝ => Ublk t i j) = fun _ => (0 : ℂ) := by funext t; simp [Ublk, h1]
      have h0 : Ublk' i j = 0 := by simp [Ublk', h1]
      rw [hfn, h0]; exact hasDerivAt_const t₀ (0 : ℂ)
  have hG_deriv : HasDerivAt G G' t₀ := by
    have h1 := matrix_hasDerivAt_const_mul B hU_deriv
    exact matrix_hasDerivAt_mul_const Binv h1
  have hcong : ∀ t : ℝ, (mixState p (newState t)).m = G t * (mixState p (newState t₀)).m * (G t)ᴴ := by
    intro t
    rw [mixState_mat, mixState_mat, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hact : G t * (newState t₀ s).m =
        ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
          unitaryEvol (H_tot s) (t - t₀)) * (newState t₀ s).m :=
      recBasis_blockOp_mul_state hh (fun s' => unitaryEvol (H_tot s') (t - t₀))
        τ_prev (τ_B t₀) s
    have hactH : (newState t₀ s).m * (G t)ᴴ =
        (newState t₀ s).m * ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
          unitaryEvol (H_tot s) (t - t₀))ᴴ :=
      mul_conjTranspose_eq_of_mul_eq hact
    change (newState t s).m = G t * (newState t₀ s).m * (G t)ᴴ
    rw [hact, Matrix.mul_assoc, hactH, ← Matrix.mul_assoc]
    change (oldState s).m ⊗ₖ (unitaryEvol (H_tot s) t * σ₀.m * (unitaryEvol (H_tot s) t)ᴴ) =
      (1 ⊗ₖ unitaryEvol (H_tot s) (t - t₀)) *
        ((oldState s).m ⊗ₖ (unitaryEvol (H_tot s) t₀ * σ₀.m * (unitaryEvol (H_tot s) t₀)ᴴ)) *
        (1 ⊗ₖ unitaryEvol (H_tot s) (t - t₀))ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    congr 1
    have hadd : unitaryEvol (H_tot s) (t - t₀) * unitaryEvol (H_tot s) t₀ = unitaryEvol (H_tot s) t := by
      rw [← unitaryEvol_add, sub_add_cancel]
    have haddH : (unitaryEvol (H_tot s) t₀)ᴴ * (unitaryEvol (H_tot s) (t - t₀))ᴴ = (unitaryEvol (H_tot s) t)ᴴ := by
      rw [← Matrix.conjTranspose_mul, hadd]
    calc unitaryEvol (H_tot s) t * σ₀.m * (unitaryEvol (H_tot s) t)ᴴ
        = (unitaryEvol (H_tot s) (t - t₀) * unitaryEvol (H_tot s) t₀) * σ₀.m *
            ((unitaryEvol (H_tot s) t₀)ᴴ * (unitaryEvol (H_tot s) (t - t₀))ᴴ) := by rw [hadd, haddH]
      _ = _ := by simp only [Matrix.mul_assoc]
  -- Generator identity on Option ι
  let x' : Option ι → SignVec k → ℝ
    | none => fun _ => 1
    | some i => x i
  let K' : Option ι → Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ
    | none => (1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ ((-Complex.I) • H₀.mat)
    | some i => (1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
        ((-Complex.I * (lam : ℂ)) • (T i).mat)
  have hK'_skew : ∀ a : Option ι, (K' a)ᴴ = -K' a := by
    intro a
    cases a with
    | none =>
      dsimp only [K']
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        H₀.H, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
      ext i j; simp [Matrix.kroneckerMap_apply]
    | some i =>
      dsimp only [K']
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        (T i).H, Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      ext a b; simp [Matrix.kroneckerMap_apply]
  have hgen : G' * (mixState p (newState t₀)).m + (mixState p (newState t₀)).m * G'ᴴ =
      ∑ a : Option ι, (K' a * (weightedMoment p (newState t₀) (x' a)).mat -
        (weightedMoment p (newState t₀) (x' a)).mat * K' a) := by
    rw [mixState_mat, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
    have hstep : ∀ s : SignVec k,
        G' * (((p s : ℝ) : ℂ) • (newState t₀ s).m) +
          (((p s : ℝ) : ℂ) • (newState t₀ s).m) * G'ᴴ =
        ∑ a : Option ι, (K' a * ((((p s : ℝ) * x' a s : ℝ) : ℂ) • (newState t₀ s).m) -
          ((((p s : ℝ) * x' a s : ℝ) : ℂ) • (newState t₀ s).m) * K' a) := by
      intro s
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
      have hact : G' * (newState t₀ s).m =
          ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
            ((-Complex.I) • (H_tot s).mat)) * (newState t₀ s).m :=
        recBasis_blockOp_mul_state hh (fun s' => (-Complex.I) • (H_tot s').mat)
          τ_prev (τ_B t₀) s
      have hKs_skew : ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
            ((-Complex.I) • (H_tot s).mat))ᴴ =
          -((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
            ((-Complex.I) • (H_tot s).mat)) := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
          (H_tot s).H, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
        ext i j; simp [Matrix.kroneckerMap_apply]
      have hactH : (newState t₀ s).m * G'ᴴ =
          -((newState t₀ s).m * ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
            ((-Complex.I) • (H_tot s).mat))) := by
        have h1 := mul_conjTranspose_eq_of_mul_eq hact
        rw [hKs_skew, Matrix.mul_neg] at h1
        exact h1
      have hKtot : (1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
            ((-Complex.I) • (H_tot s).mat) =
          K' none + ∑ i : ι, (x i s : ℂ) • K' (some i) := by
        have hH_mat : (H_tot s).mat = H₀.mat + ∑ i : ι, (lam * x i s : ℂ) • (T i).mat := by
          dsimp only [H_tot]
          rw [HermitianMat.mat_add, HermitianMat.mat_finset_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [HermitianMat.mat_smul]
          ext a b; simp [Complex.real_smul]
        rw [hH_mat, smul_add, Finset.smul_sum, Matrix.kronecker_add]
        congr 1
        have hkron_sum : (1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
              (∑ i : ι, (-Complex.I) • ((lam * x i s : ℂ) • (T i).mat)) =
            ∑ i : ι, (x i s : ℂ) • K' (some i) := by
          ext a b
          simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, K',
            Finset.mul_sum, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        exact hkron_sum
      have hbrack : G' * (newState t₀ s).m + (newState t₀ s).m * G'ᴴ =
          K' none * (newState t₀ s).m - (newState t₀ s).m * K' none +
            ∑ i : ι, (x i s : ℂ) • (K' (some i) * (newState t₀ s).m - (newState t₀ s).m * K' (some i)) := by
        rw [hact, hactH, ← sub_eq_add_neg, hKtot, Matrix.add_mul, Matrix.mul_add,
          Matrix.sum_mul, Matrix.mul_sum]
        have h1 : ∑ i : ι, ((x i s : ℂ) • K' (some i)) * (newState t₀ s).m -
            ∑ i : ι, (newState t₀ s).m * ((x i s : ℂ) • K' (some i)) =
            ∑ i : ι, (x i s : ℂ) • (K' (some i) * (newState t₀ s).m - (newState t₀ s).m * K' (some i)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
        rw [← h1]; abel
      rw [hbrack, Fintype.sum_option, smul_add, Finset.smul_sum]
      congr 1
      · dsimp only [x']
        rw [mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [x']
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, Complex.ofReal_mul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weightedMoment_mat, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
  -- Apply controlled_entropy_deriv_sum
  have hd_S := controlled_entropy_deriv_sum p newState G G' t₀ hG0 hG_deriv
    (Filter.Eventually.of_forall hcong) x' K' hK'_skew hgen
  -- condInfoJ differs from S(mixState newState) by a t-independent constant
  have hI_eq : (fun t : ℝ => condInfoJ p oldState (τ_B t)) =
      fun t => Sᵥₙ (mixState p (newState t)) - Sᵥₙ (mixState p oldState) -
        ∑ s : SignVec k, (p s : ℝ) * Sᵥₙ σ₀ := by
    funext t
    unfold condInfoJ
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Sᵥₙ_evolveState]
  rw [hI_eq]
  have hd_I := (hd_S.sub_const (Sᵥₙ (mixState p oldState))).sub_const (∑ s : SignVec k, (p s : ℝ) * Sᵥₙ σ₀)
  refine hd_I.congr_deriv ?_
  congr 2
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [Fintype.sum_option]
  have hnone : pairInner p (newState t₀) (J_theta θ (optPred p (newState t₀) θ (x' none)))
      (J_theta_prime θ (K' none)) = 0 :=
    pairInner_J_theta_const_one_eq_zero p (newState t₀) θ (K' none) (hK'_skew none)
  rw [hnone, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hKi_skew : ((-Complex.I * (lam : ℂ)) • (T i).mat)ᴴ = -((-Complex.I * (lam : ℂ)) • (T i).mat) := by
    rw [Matrix.conjTranspose_smul, (T i).H, Complex.star_def, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg, neg_mul, neg_smul, neg_neg]
  have hold0 := pairInner_old_kron_one_right_K_eq_zero p (newState t₀) θ
    (optPred p oldState θ (x i)) ((-Complex.I * (lam : ℂ)) • (T i).mat) hKi_skew
  have hsub : predDiff p oldState (τ_B t₀) θ (x i) =
      fun s : SignVec k => ((J_theta θ (optPred p (newState t₀) θ (x i)) s).1 -
                              (J_theta θ (optPred p oldState θ (x i) ⊗ₖ (1 : Matrix dB dB ℂ)) s).1,
                            (J_theta θ (optPred p (newState t₀) θ (x i)) s).2 -
                              (J_theta θ (optPred p oldState θ (x i) ⊗ₖ (1 : Matrix dB dB ℂ)) s).2) := by
    funext s
    simp only [predDiff, J_theta, newState, Matrix.conjTranspose_sub, smul_sub]
  rw [hsub, pairInner_sub_left]
  dsimp only [K', x']
  linarith

/-- Fubini marginals on `[0, 1] × [0, 1]` from joint `IntegrableOn` on `uIoc 0 1 ×ˢ uIoc 0 1`. -/
private lemma intervalIntegrable_integral_of_integrableOn_sq (f : ℝ → ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn (Function.uncurry f) (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1)) :
    IntervalIntegrable (fun h : ℝ => ∫ t in (0 : ℝ)..1, f h t) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (fun t : ℝ => ∫ h in (0 : ℝ)..1, f h t) MeasureTheory.volume 0 1 := by
  have h1 : MeasureTheory.Integrable (Function.uncurry f)
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    rwa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hf
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa only [MeasureTheory.IntegrableOn, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      Function.uncurry_apply_pair] using h1.integral_prod_left
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa only [MeasureTheory.IntegrableOn, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      Function.uncurry_apply_pair] using h1.integral_prod_right

private lemma continuous_slice_right_of_continuousOn (F : ℝ → ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (hF : ContinuousOn (fun ht : ℝ × ℝ => F ht.1 ht.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :
    Continuous (fun u : ℝ => F h u) := by
  have hslice : Continuous (fun u : ℝ => (h, u)) := continuous_const.prodMk continuous_id
  exact continuousOn_univ.mp (hF.comp hslice.continuousOn fun u _ => ⟨hh, trivial⟩)

private lemma continuous_slice_right (F : ℝ → ℝ → ℝ) (h : ℝ)
    (hF : Continuous (fun ht : ℝ × ℝ => F ht.1 ht.2)) :
    Continuous (fun u : ℝ => F h u) := by
  have hslice : Continuous (fun u : ℝ => (h, u)) := continuous_const.prodMk continuous_id
  exact hF.comp hslice

/-- Shared joint `(h, t)`-continuity for `evolveState` + `recState` ensembles on `(0, ∞) × ℝ`. -/
private lemma continuousOn_pgmRisk_rec_evolve {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k))
    (τ_prev : SignVec k → MState d_prev) (σ₀ : MState dB)
    (H_s : SignVec k → HermitianMat dB ℂ) :
    let oldS : ℝ → SignVec k → MState (QubitVec k × d_prev) := fun h s => recState k h s ⊗ᴹ τ_prev s
    let τ_B : ℝ → SignVec k → MState dB := fun t s => evolveState (H_s s) t σ₀
    let newS : ℝ → ℝ → SignVec k → MState ((QubitVec k × d_prev) × dB) := fun h t s => oldS h s ⊗ᴹ τ_B t s
    (∀ s : SignVec k, Continuous (fun t : ℝ => (τ_B t s).m)) ∧
    (∀ s : SignVec k, Continuous (fun ht : ℝ × ℝ => (newS ht.1 ht.2 s).m)) ∧
    (∀ y : SignVec k → ℝ,
      ContinuousOn (fun ht : ℝ × ℝ => pgmRisk p (newS ht.1 ht.2) y) (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := by
  intro oldS τ_B newS
  have hcont_τB_s : ∀ s : SignVec k, Continuous (fun t : ℝ => (τ_B t s).m) := fun s => by
    have heq : (fun t : ℝ => (τ_B t s).m) =
        fun t => unitaryEvol (H_s s) t * σ₀.m * (unitaryEvol (H_s s) t)ᴴ :=
      funext fun t => evolveState_mat (H_s s) t σ₀
    rw [heq]
    have hU := continuous_unitaryEvol_pi (H_s s)
    have hUH : Continuous (fun t : ℝ => (unitaryEvol (H_s s) t)ᴴ) :=
      continuous_pi fun a => continuous_pi fun b =>
        Complex.continuous_conj.comp ((continuous_apply a).comp ((continuous_apply b).comp hU))
    exact continuousOn_univ.mp
      (continuousOn_matrix_mul (continuousOn_matrix_mul hU.continuousOn continuousOn_const) hUH.continuousOn)
  have hcont_old_s : ∀ s : SignVec k, Continuous (fun h : ℝ => (oldS h s).m) := fun s =>
    continuous_kronecker_const_right (τ_prev s).m (continuous_recState_mat k s)
  have hcont_new_s : ∀ s : SignVec k, Continuous (fun ht : ℝ × ℝ => (newS ht.1 ht.2 s).m) := fun s =>
    continuous_pi fun a => continuous_pi fun b => by
      change Continuous (fun ht : ℝ × ℝ => (oldS ht.1 s).m a.1 b.1 * (τ_B ht.2 s).m a.2 b.2)
      exact (((continuous_apply b.1).comp ((continuous_apply a.1).comp (hcont_old_s s))).comp continuous_fst).mul
        (((continuous_apply b.2).comp ((continuous_apply a.2).comp (hcont_τB_s s))).comp continuous_snd)
  have hcont_M_new : ∀ y : SignVec k → ℝ,
      Continuous (fun ht : ℝ × ℝ => (weightedMoment p (newS ht.1 ht.2) y).mat) := fun y => by
    have heq : (fun ht : ℝ × ℝ => (weightedMoment p (newS ht.1 ht.2) y).mat) =
        fun ht => ∑ s : SignVec k, (((p s : ℝ) * y s : ℝ) : ℂ) • (newS ht.1 ht.2 s).m :=
      funext fun ht => weightedMoment_mat p (newS ht.1 ht.2) y
    rw [heq]
    exact continuous_finsetSum Finset.univ fun s _ =>
      continuous_matrix_smul_const (((p s : ℝ) * y s : ℝ) : ℂ) (hcont_new_s s)
  have hcont_inv_new : ContinuousOn (fun ht : ℝ × ℝ => invSqrtMat (mixState p (newS ht.1 ht.2)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    let B1 : Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
      (recBasisN k 1 ⊗ₖ (1 : Matrix d_prev d_prev ℂ)) ⊗ₖ (1 : Matrix dB dB ℂ)
    let B1inv : Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
      (recBasisNInv k 1 ⊗ₖ (1 : Matrix d_prev d_prev ℂ)) ⊗ₖ (1 : Matrix dB dB ℂ)
    let Ublk : ℝ → Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
      fun t => Matrix.of fun i j =>
        if i.1 = j.1 then unitaryEvol (H_s (qubitToSign i.1.1)) t i.2 j.2 else 0
    let Gh : ℝ → Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
      fun h => (recDiagN k h 1 ⊗ₖ (1 : Matrix d_prev d_prev ℂ)) ⊗ₖ (1 : Matrix dB dB ℂ)
    let Ght : ℝ × ℝ → Matrix ((QubitVec k × d_prev) × dB) ((QubitVec k × d_prev) × dB) ℂ :=
      fun ht => Gh ht.1 * (B1 * Ublk ht.2 * B1inv)
    have hB1_mul : B1 * B1inv = 1 := by
      dsimp only [B1, B1inv]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, recBasisN_mul_inv k zero_lt_one,
        Matrix.mul_one, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    have hU_cont : Continuous Ublk := continuous_pi fun i => continuous_pi fun j => by
      by_cases h1 : i.1 = j.1
      · simp only [Ublk, Matrix.of_apply, h1, ↓reduceIte]
        exact (continuous_apply j.2).comp ((continuous_apply i.2).comp (continuous_unitaryEvol_pi _))
      · simp only [Ublk, Matrix.of_apply, h1, ↓reduceIte]; exact continuous_const
    have hGh_cont : Continuous Gh :=
      continuous_kronecker_const_right _ (continuous_kronecker_const_right _ (continuous_recDiagN k 1))
    refine continuousOn_invSqrtMat_of_congruence (fun ht : ℝ × ℝ => mixState p (newS ht.1 ht.2))
      Ght (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (1, 0) ?_ ?_ ?_ ?_
    · have hU0 : Ublk 0 = 1 := by
        ext i j
        simp only [Ublk, Matrix.of_apply, unitaryEvol_zero, Matrix.one_apply]
        by_cases h1 : i.1 = j.1
        · by_cases h2 : i.2 = j.2
          · have hp : i = j := Prod.ext h1 h2; simp [hp]
          · have hp : i ≠ j := fun hc => h2 (congrArg Prod.snd hc); simp [h1, h2, hp]
        · have hp : i ≠ j := fun hc => h1 (congrArg Prod.fst hc); simp [h1, hp]
      dsimp only [Ght, Gh]
      rw [recDiagN_self k zero_lt_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
        hU0, Matrix.mul_one, hB1_mul, Matrix.mul_one]
    · exact continuousOn_matrix_mul (hGh_cont.comp continuous_fst).continuousOn
        (continuousOn_matrix_mul (continuousOn_matrix_mul continuousOn_const
          (hU_cont.comp continuous_snd).continuousOn) continuousOn_const)
    · rintro ⟨h, t⟩ ⟨hh, _⟩
      have hGh_inv : Gh h * ((recDiagN k 1 h ⊗ₖ (1 : Matrix d_prev d_prev ℂ)) ⊗ₖ (1 : Matrix dB dB ℂ)) = 1 := by
        dsimp only [Gh]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
        have h1 : recDiagN k h 1 * recDiagN k 1 h = 1 := by
          unfold recDiagN; rw [Matrix.diagonal_mul_diagonal]
          ext a b
          by_cases hab : a = b
          · subst hab
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun i _ => ?_
            unfold recDiag1; simp only [Matrix.diagonal_apply_eq]
            split_ifs
            · rw [← Complex.ofReal_mul]; field_simp [(recC_pos h).ne', (recC_pos 1).ne']; exact Complex.ofReal_one
            · rw [← Complex.ofReal_mul]; field_simp [(recD_pos hh).ne', (recD_pos zero_lt_one).ne']; exact Complex.ofReal_one
          · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
        rw [h1, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
      have hU_inv : Ublk t * (Ublk t)ᴴ = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
        by_cases h1 : i.1 = j.1
        · rw [Finset.sum_eq_single i.1]
          · have hterm : ∀ b : dB, Ublk t i (i.1, b) * (Ublk t)ᴴ (i.1, b) j =
                unitaryEvol (H_s (qubitToSign i.1.1)) t i.2 b *
                  (unitaryEvol (H_s (qubitToSign i.1.1)) t)ᴴ b j.2 := fun b => by
              simp only [Ublk, Matrix.conjTranspose_apply, Matrix.of_apply, h1, ↓reduceIte]
            have hU_unit : unitaryEvol (H_s (qubitToSign i.1.1)) t *
                (unitaryEvol (H_s (qubitToSign i.1.1)) t)ᴴ = 1 := by
              simpa [Matrix.star_eq_conjTranspose] using
                (Matrix.mem_unitaryGroup_iff (A := unitaryEvol (H_s (qubitToSign i.1.1)) t)).mp
                  (unitaryEvol_unitary _ t)
            rw [Finset.sum_congr rfl fun b _ => hterm b, ← Matrix.mul_apply, hU_unit, Matrix.one_apply]
            by_cases h2 : i.2 = j.2
            · have hp : i = j := Prod.ext h1 h2; simp [hp]
            · have hp : i ≠ j := fun hc => h2 (congrArg Prod.snd hc); simp [h2, hp]
          · intro x _ hx; refine Finset.sum_eq_zero fun b _ => ?_; simp [Ublk, Ne.symm hx]
          · simp
        · have hp : i ≠ j := fun hc => h1 (congrArg Prod.fst hc)
          simp only [hp, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases hx : i.1 = x
          · subst hx; simp [Ublk, Matrix.conjTranspose_apply, Ne.symm h1]
          · simp [Ublk, hx]
      have hGht_inv : Ght (h, t) * ((B1 * (Ublk t)ᴴ * B1inv) *
          ((recDiagN k 1 h ⊗ₖ (1 : Matrix d_prev d_prev ℂ)) ⊗ₖ (1 : Matrix dB dB ℂ))) = 1 := by
        dsimp only [Ght]
        have hmid : (B1 * Ublk t * B1inv) * (B1 * (Ublk t)ᴴ * B1inv) = 1 := by
          calc (B1 * Ublk t * B1inv) * (B1 * (Ublk t)ᴴ * B1inv)
              = B1 * (Ublk t * ((B1inv * B1) * (Ublk t)ᴴ)) * B1inv := by simp only [Matrix.mul_assoc]
            _ = B1 * (Ublk t * (Ublk t)ᴴ) * B1inv := by
                have hB1inv_mul : B1inv * B1 = 1 := by
                  dsimp only [B1, B1inv]
                  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, recBasisNInv_mul k zero_lt_one,
                    Matrix.mul_one, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
                rw [hB1inv_mul, Matrix.one_mul]
            _ = 1 := by rw [hU_inv, Matrix.mul_one, hB1_mul]
        calc (Gh h * (B1 * Ublk t * B1inv)) * ((B1 * (Ublk t)ᴴ * B1inv) *
              ((recDiagN k 1 h ⊗ₖ 1) ⊗ₖ 1))
            = Gh h * ((B1 * Ublk t * B1inv) * (B1 * (Ublk t)ᴴ * B1inv)) *
                ((recDiagN k 1 h ⊗ₖ 1) ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hmid, Matrix.mul_one, hGh_inv]
      intro h0
      have hdet := congrArg Matrix.det hGht_inv
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
      exact zero_ne_one hdet
    · rintro ⟨h, t⟩ _
      rw [mixState_mat, mixState_mat, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have hact : (B1 * Ublk t * B1inv) * (newS 1 0 s).m =
          ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
            unitaryEvol (H_s s) t) * (newS 1 0 s).m :=
        recBasis_blockOp_mul_state zero_lt_one (fun s' => unitaryEvol (H_s s') t)
          τ_prev (τ_B 0) s
      have hactH : (newS 1 0 s).m * (B1 * Ublk t * B1inv)ᴴ =
          (newS 1 0 s).m * ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
            unitaryEvol (H_s s) t)ᴴ :=
        mul_conjTranspose_eq_of_mul_eq hact
      have hstep1 : (B1 * Ublk t * B1inv) * (newS 1 0 s).m * (B1 * Ublk t * B1inv)ᴴ = (newS 1 t s).m := by
        rw [hact, Matrix.mul_assoc, hactH, ← Matrix.mul_assoc]
        change (1 ⊗ₖ unitaryEvol (H_s s) t) *
            ((oldS 1 s).m ⊗ₖ (evolveState (H_s s) 0 σ₀).m) *
            (1 ⊗ₖ unitaryEvol (H_s s) t)ᴴ =
          (oldS 1 s).m ⊗ₖ (unitaryEvol (H_s s) t * σ₀.m * (unitaryEvol (H_s s) t)ᴴ)
        rw [evolveState_zero, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      dsimp only [Ght]
      rw [Matrix.conjTranspose_mul]
      calc (newS h t s).m
          = Gh h * (newS 1 t s).m * (Gh h)ᴴ := by
            dsimp only [Gh]
            change ((recState k h s).m ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B t s).m =
              ((recDiagN k h 1 ⊗ₖ 1) ⊗ₖ 1) * (((recState k 1 s).m ⊗ₖ (τ_prev s).m) ⊗ₖ (τ_B t s).m) *
                ((recDiagN k h 1 ⊗ₖ 1) ⊗ₖ 1)ᴴ
            simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
              Matrix.one_mul, Matrix.mul_one, ← recDiagN_congruence k zero_lt_one h s]
        _ = Gh h * ((B1 * Ublk t * B1inv) * (newS 1 0 s).m * (B1 * Ublk t * B1inv)ᴴ) * (Gh h)ᴴ := by
            rw [hstep1]
        _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨hcont_τB_s, hcont_new_s, fun y => ?_⟩
  have heq : (fun ht : ℝ × ℝ => pgmRisk p (newS ht.1 ht.2) y) =
      fun ht => probExpect p (fun s => (y s) ^ 2) -
        ((weightedMoment p (newS ht.1 ht.2) y).mat *
          (invSqrtMat (mixState p (newS ht.1 ht.2)) * (weightedMoment p (newS ht.1 ht.2) y).mat *
            invSqrtMat (mixState p (newS ht.1 ht.2)))).trace.re :=
    funext fun ht => pgmRisk_eq_sub_trace p (newS ht.1 ht.2) y
  rw [heq]
  exact continuousOn_const.sub (Complex.continuous_re.comp_continuousOn
    (continuousOn_matrix_trace (continuousOn_matrix_mul (hcont_M_new y).continuousOn
      (continuousOn_matrix_mul (continuousOn_matrix_mul hcont_inv_new (hcont_M_new y).continuousOn)
        hcont_inv_new))))

/-- Fixed-`h > 0` integrated AM-GM bound on `condInfoJ p (oldS h) (τ_B t)` for `t ∈ [0, 1]`. -/
private lemma condInfoJ_field_amgm_le {k : ℕ} {ι d_prev dB : Type}
    [Fintype ι] [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k))
    (τ_prev : SignVec k → MState d_prev) (σ₀ : MState dB)
    (H₀ : HermitianMat dB ℂ) (lam : ℝ)
    (x : ι → SignVec k → ℝ) (T : ι → HermitianMat dB ℂ)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let H_tot : SignVec k → HermitianMat dB ℂ := fun s => H₀ + ∑ i : ι, (lam * x i s) • T i
    let oldS : SignVec k → MState (QubitVec k × d_prev) := fun s => recState k h s ⊗ᴹ τ_prev s
    let τ_B : ℝ → SignVec k → MState dB := fun u s => evolveState (H_tot s) u σ₀
    let newS : ℝ → SignVec k → MState ((QubitVec k × d_prev) × dB) := fun u s => oldS s ⊗ᴹ τ_B u s
    let E_t : ℝ → ℝ := fun u =>
      ∑ i : ι, ∑ s : SignVec k, (p s : ℝ) * ((τ_B u s).m * ((T i).mat * (T i).mat)).trace.re
    condInfoJ p oldS (τ_B t) ≤
      ∫ u in (0 : ℝ)..1,
        ((Real.pi * β * h / 2) * ∑ i : ι, (pgmRisk p oldS (x i) - pgmRisk p (newS u) (x i)) +
         (Real.pi / (2 * β * h)) * lam ^ 2 * E_t u) := by
  intro H_tot oldS τ_B newS E_t
  obtain ⟨hcont_τB_s, _, hcont_Vnew_ht⟩ := continuousOn_pgmRisk_rec_evolve p τ_prev σ₀ H_tot
  have hE_cont : Continuous E_t :=
    continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun s _ =>
      continuous_const.mul (Complex.continuous_re.comp
        (continuousOn_univ.mp
          (continuousOn_matrix_trace (continuousOn_matrix_mul (hcont_τB_s s).continuousOn continuousOn_const))))
  let R : ℝ → ℝ := fun u =>
    (Real.pi * β * h / 2) * ∑ i : ι, (pgmRisk p oldS (x i) - pgmRisk p (newS u) (x i)) +
    (Real.pi / (2 * β * h)) * lam ^ 2 * E_t u
  have hR_cont : Continuous R := by
    have hV_t : ∀ i : ι, Continuous (fun u : ℝ => pgmRisk p (newS u) (x i)) := fun i =>
      continuous_slice_right_of_continuousOn
        (fun h' u => pgmRisk p (fun s => (recState k h' s ⊗ᴹ τ_prev s) ⊗ᴹ evolveState (H_tot s) u σ₀) (x i))
        h hh (hcont_Vnew_ht (x i))
    exact (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.sub (hV_t i))).add (continuous_const.mul hE_cont)
  have hR_nn : ∀ u : ℝ, 0 ≤ R u := fun u => by
    refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      pgmRisk_sub_nonneg p oldS (τ_B u) (x i))) ?_
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun s _ => mul_nonneg (prob_nonneg p s) ?_)
    have hpsd : ((T i).mat * (T i).mat).PosSemidef := by
      have h1 : (T i).mat * (T i).mat = (T i).matᴴ * (T i).mat := by rw [(T i).H]
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self (T i).mat
    let TM : HermitianMat dB ℂ := ⟨(T i).mat * (T i).mat, by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hpsd.isHermitian.eq⟩
    have hM : 0 ≤ ⟪(τ_B u s).M, TM⟫ :=
      HermitianMat.inner_ge_zero (τ_B u s).nonneg (HermitianMat.zero_le_iff.mpr hpsd)
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex] at hM
    exact hM
  have hderiv_le : ∀ u : ℝ, ∃ I' : ℝ, HasDerivAt (fun v => condInfoJ p oldS (τ_B v)) I' u ∧ I' ≤ R u := by
    intro u
    have hd := condInfoJ_field_deriv p τ_prev σ₀ H₀ lam x T hh u
    refine ⟨_, hd, ?_⟩
    let α : ℝ := β * h
    have hα : 0 < α := mul_pos hβ hh
    have hK_norm : ∀ (i : ι) (θ : ℝ),
        pairNormSq p (newS u)
          (J_theta_prime θ ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
            ((-Complex.I * (lam : ℂ)) • (T i).mat))) =
        lam ^ 2 * ∑ s : SignVec k, (p s : ℝ) *
          ((τ_B u s).m * ((T i).mat * (T i).mat)).trace.re := by
      intro i θ
      unfold pairNormSq pairInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hcomp : ∀ (c : ℝ),
          ((newS u s).m *
            ((c : ℂ) • ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
              ((-Complex.I * (lam : ℂ)) • (T i).mat)))ᴴ *
            ((c : ℂ) • ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
              ((-Complex.I * (lam : ℂ)) • (T i).mat)))).trace.re =
          c ^ 2 * lam ^ 2 * ((τ_B u s).m * ((T i).mat * (T i).mat)).trace.re := by
        intro c
        change ((oldS s).m ⊗ₖ (τ_B u s).m *
            ((c : ℂ) • (1 ⊗ₖ ((-Complex.I * (lam : ℂ)) • (T i).mat)))ᴴ *
            ((c : ℂ) • (1 ⊗ₖ ((-Complex.I * (lam : ℂ)) • (T i).mat)))).trace.re = _
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.conjTranspose_smul, (T i).H, Complex.star_def, Complex.conj_ofReal,
          map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
          Matrix.trace_kronecker, (oldS s).tr', one_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
        trans ((((c ^ 2 * lam ^ 2 : ℝ) : ℂ)) *
          ((τ_B u s).m * ((T i).mat * (T i).mat)).trace).re
        · congr 1
          push_cast
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination -(c : ℂ) ^ 2 * (lam : ℂ) ^ 2 *
            ((τ_B u s).m * ((T i).mat * (T i).mat)).trace * hI2
        · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change (p s : ℝ) * (((newS u s).m * ((Real.cos θ : ℂ) • _)ᴴ * ((Real.cos θ : ℂ) • _)).trace.re +
        ((newS u s).m * ((Real.sin θ : ℂ) • _)ᴴ * ((Real.sin θ : ℂ) • _)).trace.re) = _
      rw [hcomp (Real.cos θ), hcomp (Real.sin θ)]
      linear_combination (p s : ℝ) * lam ^ 2 *
        ((τ_B u s).m * ((T i).mat * (T i).mat)).trace.re * Real.sin_sq_add_cos_sq θ
    have hcont_L : IntervalIntegrable (fun θ : ℝ => ∑ i : ι, pairInner p (newS u)
          (predDiff p oldS (τ_B u) θ (x i))
          (J_theta_prime θ ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
            ((-Complex.I * (lam : ℂ)) • (T i).mat))))
        MeasureTheory.volume 0 (Real.pi / 2) := by
      refine intervalIntegrable_finsetSum Finset.univ _ fun i _ => ?_
      have hKi_skew : ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
            ((-Complex.I * (lam : ℂ)) • (T i).mat))ᴴ =
          -((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
            ((-Complex.I * (lam : ℂ)) • (T i).mat)) := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
          (T i).H, Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
          neg_neg]
        ext a b; simp [Matrix.kroneckerMap_apply]
      have hrew : (fun θ : ℝ => pairInner p (newS u) (predDiff p oldS (τ_B u) θ (x i))
            (J_theta_prime θ ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
              ((-Complex.I * (lam : ℂ)) • (T i).mat)))) =
          fun θ => Real.sin θ * Real.cos θ *
            (((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
              ((-Complex.I * (lam : ℂ)) • (T i).mat)) *
              ((mixState p (newS u)).m * (optPred p (newS u) θ (x i) -
                  optPred p oldS θ (x i) ⊗ₖ (1 : Matrix dB dB ℂ)) -
                (optPred p (newS u) θ (x i) -
                  optPred p oldS θ (x i) ⊗ₖ (1 : Matrix dB dB ℂ)) * (mixState p (newS u)).m)).trace.re :=
        funext fun θ => pairInner_J_theta_J_theta_prime p (newS u) θ _ _ hKi_skew
      rw [hrew]
      have hP_cont : Continuous (fun θ : ℝ => optPred p (newS u) θ (x i) -
          optPred p oldS θ (x i) ⊗ₖ (1 : Matrix dB dB ℂ)) :=
        (optPred_continuous p (newS u) (x i)).sub
          (continuous_kronecker_const_right _ (optPred_continuous p oldS (x i)))
      exact ((Real.continuous_sin.mul Real.continuous_cos).mul
        (Complex.continuous_re.comp ((continuous_const.mul
          ((continuous_const.mul hP_cont).sub (hP_cont.mul continuous_const))).matrix_trace))).intervalIntegrable _ _
    have hcont_norm : ∀ i : ι, IntervalIntegrable
        (fun θ : ℝ => pairNormSq p (newS u) (predDiff p oldS (τ_B u) θ (x i)))
        MeasureTheory.volume 0 (Real.pi / 2) := fun i => by
      dsimp only [newS]
      simp_rw [pairNormSq_predDiff_eq_sub]
      have h1 : Continuous (fun θ : ℝ => pairNormSq p oldS
          (fun s => ((J_theta_target θ (x i) s).1 - (J_theta θ (optPred p oldS θ (x i)) s).1,
                     (J_theta_target θ (x i) s).2 - (J_theta θ (optPred p oldS θ (x i)) s).2))) := by
        have heq := funext fun θ => (adjoint_pair_normal_eq p oldS θ (x i)).2.2.1
        rw [heq]
        exact continuous_const.sub (Complex.continuous_re.comp
          ((continuous_const.mul (optPred_continuous p oldS (x i))).matrix_trace))
      have h2 : Continuous (fun θ : ℝ => pairNormSq p (fun s => oldS s ⊗ᴹ τ_B u s)
          (fun s => ((J_theta_target θ (x i) s).1 - (J_theta θ (optPred p (fun s => oldS s ⊗ᴹ τ_B u s) θ (x i)) s).1,
                     (J_theta_target θ (x i) s).2 - (J_theta θ (optPred p (fun s => oldS s ⊗ᴹ τ_B u s) θ (x i)) s).2))) := by
        have heq := funext fun θ => (adjoint_pair_normal_eq p (fun s => oldS s ⊗ᴹ τ_B u s) θ (x i)).2.2.1
        rw [heq]
        exact continuous_const.sub (Complex.continuous_re.comp
          ((continuous_const.mul (optPred_continuous p (fun s => oldS s ⊗ᴹ τ_B u s) (x i))).matrix_trace))
      exact (h1.sub h2).intervalIntegrable _ _
    have hcont_R : IntervalIntegrable
        (fun θ : ℝ => (α / 2) * ∑ i : ι, pairNormSq p (newS u) (predDiff p oldS (τ_B u) θ (x i)) +
          (1 / (2 * α)) * lam ^ 2 * E_t u) MeasureTheory.volume 0 (Real.pi / 2) :=
      ((intervalIntegrable_finsetSum Finset.univ _ fun i _ => hcont_norm i).const_mul (α / 2)).add
        (intervalIntegrable_const (c := (1 / (2 * α)) * lam ^ 2 * E_t u))
    have hmono := intervalIntegral.integral_mono_on (half_pos Real.pi_pos).le hcont_L hcont_R fun θ _ => by
      calc ∑ i : ι, pairInner p (newS u) (predDiff p oldS (τ_B u) θ (x i))
            (J_theta_prime θ ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
              ((-Complex.I * (lam : ℂ)) • (T i).mat)))
          ≤ ∑ i : ι, ((α / 2) * pairNormSq p (newS u) (predDiff p oldS (τ_B u) θ (x i)) +
              (1 / (2 * α)) * (lam ^ 2 * ∑ s : SignVec k, (p s : ℝ) *
                ((τ_B u s).m * ((T i).mat * (T i).mat)).trace.re)) :=
            Finset.sum_le_sum fun i _ => by
              have h1 := (abs_le.mp (pairInner_abs_le_amgm p (newS u)
                (predDiff p oldS (τ_B u) θ (x i))
                (J_theta_prime θ ((1 : Matrix (QubitVec k × d_prev) (QubitVec k × d_prev) ℂ) ⊗ₖ
                  ((-Complex.I * (lam : ℂ)) • (T i).mat))) hα)).2
              rw [hK_norm i θ] at h1; exact h1
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
            dsimp only [E_t]; ring
    have hR_eval : Real.pi * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((α / 2) * ∑ i : ι, pairNormSq p (newS u) (predDiff p oldS (τ_B u) θ (x i)) +
            (1 / (2 * α)) * lam ^ 2 * E_t u)) = R u := by
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_finsetSum Finset.univ _ fun i _ => hcont_norm i).const_mul (α / 2))
        (intervalIntegrable_const (c := (1 / (2 * α)) * lam ^ 2 * E_t u)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun i _ => hcont_norm i,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add, mul_add]
      have h1 : Real.pi * ((2 / Real.pi) * ((α / 2) * ∑ i : ι,
            ∫ θ in (0 : ℝ)..(Real.pi / 2), pairNormSq p (newS u) (predDiff p oldS (τ_B u) θ (x i)))) =
          (Real.pi * α / 2) * ∑ i : ι, (pgmRisk p oldS (x i) - pgmRisk p (newS u) (x i)) := by
        have hsum_eq : (2 / Real.pi) * ∑ i : ι, ∫ θ in (0 : ℝ)..(Real.pi / 2),
              pairNormSq p (newS u) (predDiff p oldS (τ_B u) θ (x i)) =
            ∑ i : ι, (pgmRisk p oldS (x i) - pgmRisk p (newS u) (x i)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ =>
            two_kernels_predDiff_eq_sub_pgmRisk p oldS (τ_B u) (x i)
        rw [← hsum_eq]; ring
      have h2 : Real.pi * ((2 / Real.pi) * (Real.pi / 2 * ((1 / (2 * α)) * lam ^ 2 * E_t u))) =
          (Real.pi / (2 * α)) * lam ^ 2 * E_t u := by
        field_simp [Real.pi_pos.ne', hα.ne']
      rw [h1, h2]
      dsimp only [R, α]; ring
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ Real.pi * (2 / Real.pi))
    linarith
  let F : ℝ → ℝ := fun v => condInfoJ p oldS (τ_B v) - ∫ u in (0 : ℝ)..v, R u
  have hF_deriv : ∀ v : ℝ, ∃ F' : ℝ, HasDerivAt F F' v ∧ F' ≤ 0 := fun v => by
    obtain ⟨I', hI', hle⟩ := hderiv_le v
    have hdR : HasDerivAt (fun w => ∫ u in (0 : ℝ)..w, R u) (R v) v :=
      intervalIntegral.integral_hasDerivAt_right
        (hR_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 v)
        (hR_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds v))
        hR_cont.continuousAt
    exact ⟨I' - R v, hI'.sub hdR, by linarith⟩
  have hF_anti : AntitoneOn F (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · intro v _; obtain ⟨_, hd, _⟩ := hF_deriv v; exact hd.continuousAt.continuousWithinAt
    · intro v _; obtain ⟨_, hd, _⟩ := hF_deriv v; exact hd.differentiableAt.differentiableWithinAt
    · intro v _; obtain ⟨F', hd, hle⟩ := hF_deriv v; rw [hd.deriv]; exact hle
  have hFt_le : F t ≤ F 0 := hF_anti ⟨le_rfl, by norm_num⟩ ht ht.1
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [intervalIntegral.integral_same, sub_zero]
    have hτ0 : τ_B 0 = fun _ => σ₀ := funext fun s => evolveState_zero (H_tot s) σ₀
    rw [hτ0, condInfoJ_const_zero]
  have hIt_le_t : condInfoJ p oldS (τ_B t) ≤ ∫ u in (0 : ℝ)..t, R u := by
    dsimp only [F] at hFt_le; linarith
  have hRt_le_1 : ∫ u in (0 : ℝ)..t, R u ≤ ∫ u in (0 : ℝ)..1, R u := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hR_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (hR_cont.intervalIntegrable (μ := MeasureTheory.volume) t 1)
    have hnn : 0 ≤ ∫ u in t..1, R u :=
      intervalIntegral.integral_nonneg ht.2 fun u _ => hR_nn u
    linarith
  exact le_trans hIt_le_t hRt_le_1

/-- **Lemma D.2, Assertion 3b (Uniform-stop bridge & field bound, `eq:bridge-integral`, `eq:entropy-prediction`)**:
    For a uniform stop `t ∈ [0, 1]` evolving fixed input `σ₀` under `H(χ) = H₀ + λ ∑_i x_i(χ) T_i`
    (with `x, H₀, T, σ₀, τ_prev` allowed to depend on finite public data `ω ~ pub` chosen before the new stop):
    1. `E_{pub} ∫_0^1 ∫_0^1 h I_j(h, t) dh dt ≤ π |λ| √(E_j Γ_j(x) / 3)` (`eq:bridge-integral`), and
    2. `G_j = E_{pub} ∫_0^1 ∑_a Γ_j(χ_a) dt ≤ 2 √3 |λ| √(E_j Γ_j(x))` (`eq:entropy-prediction`). -/
theorem lem_gain_entropy_prediction {k : ℕ} {Ω ι d_prev dB : Type}
    [Fintype Ω] [Fintype ι] [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (pub : ProbDistribution Ω) (p : ProbDistribution (SignVec k))
    (τ_prev : Ω → SignVec k → MState d_prev) (σ₀ : Ω → MState dB)
    (H₀ : Ω → HermitianMat dB ℂ) (lam : ℝ)
    (x : Ω → ι → SignVec k → ℝ) (T : Ω → ι → HermitianMat dB ℂ) :
    let H_tot : Ω → SignVec k → HermitianMat dB ℂ :=
      fun ω s => H₀ ω + ∑ i : ι, (lam * x ω i s) • T ω i
    let τ_B : Ω → ℝ → SignVec k → MState dB := fun ω t s => evolveState (H_tot ω s) t (σ₀ ω)
    let E_j : ℝ := ∑ ω : Ω, (pub ω : ℝ) * ∫ t in (0 : ℝ)..1,
      ∑ i : ι, ∑ s : SignVec k, (p s : ℝ) * ((τ_B ω t s).m * ((T ω i).mat * (T ω i).mat)).trace.re
    let Γ_x : ℝ := ∑ ω : Ω, (pub ω : ℝ) * ∑ i : ι,
      ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (x ω i)
    let G_j : ℝ := ∑ ω : Ω, (pub ω : ℝ) * ∑ a : Fin k,
      ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (signCoord a)
    let BridgeI : ℝ := ∑ ω : Ω, (pub ω : ℝ) * ∫ t in (0 : ℝ)..1,
      ∫ h in (0 : ℝ)..1, h * condInfoJ p (fun s => recState k h s ⊗ᴹ τ_prev ω s) (τ_B ω t)
    (BridgeI ≤ Real.pi * |lam| * Real.sqrt (E_j * Γ_x / 3)) ∧
    (G_j ≤ 2 * Real.sqrt 3 * |lam| * Real.sqrt (E_j * Γ_x)) := by
  intro H_tot τ_B E_j Γ_x G_j BridgeI
  -- Per-ω AM-GM bound on the bridge integral for every β > 0
  have hper_omega : ∀ (ω : Ω),
      (Real.pi * (∑ a : Fin k, ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (signCoord a)) ≤
        6 * ∫ t in (0 : ℝ)..1, ∫ h in (0 : ℝ)..1,
          h * condInfoJ p (fun s => recState k h s ⊗ᴹ τ_prev ω s) (τ_B ω t)) ∧
      (∀ β : ℝ, 0 < β →
        ∫ t in (0 : ℝ)..1, ∫ h in (0 : ℝ)..1,
            h * condInfoJ p (fun s => recState k h s ⊗ᴹ τ_prev ω s) (τ_B ω t) ≤
          (Real.pi * β / 6) * (∑ i : ι, ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (x ω i)) +
          (Real.pi / (2 * β)) * lam ^ 2 *
            (∫ t in (0 : ℝ)..1, ∑ i : ι, ∑ s : SignVec k, (p s : ℝ) *
              ((τ_B ω t s).m * ((T ω i).mat * (T ω i).mat)).trace.re)) := by
    intro ω
    let oldS : ℝ → SignVec k → MState (QubitVec k × d_prev) := fun h s => recState k h s ⊗ᴹ τ_prev ω s
    let newS : ℝ → ℝ → SignVec k → MState ((QubitVec k × d_prev) × dB) :=
      fun h t s => oldS h s ⊗ᴹ τ_B ω t s
    obtain ⟨hcont_τB_s, hcont_new_s, hcont_Vnew_ht⟩ :=
      continuousOn_pgmRisk_rec_evolve p (τ_prev ω) (σ₀ ω) (H_tot ω)
    have hcont_old_s : ∀ s : SignVec k, Continuous (fun h : ℝ => (oldS h s).m) := fun s =>
      continuous_kronecker_const_right (τ_prev ω s).m (continuous_recState_mat k s)
    have hcont_I_ht : Continuous (fun ht : ℝ × ℝ => condInfoJ p (oldS ht.1) (τ_B ω ht.2)) := by
      have heq : (fun ht : ℝ × ℝ => condInfoJ p (oldS ht.1) (τ_B ω ht.2)) =
          fun ht => Sᵥₙ (mixState p (newS ht.1 ht.2)) - Sᵥₙ (mixState p (oldS ht.1)) -
            ∑ s : SignVec k, (p s : ℝ) * Sᵥₙ (σ₀ ω) := by
        funext ht; unfold condInfoJ; congr 1
        exact Finset.sum_congr rfl fun s _ => by rw [Sᵥₙ_evolveState]
      rw [heq]
      have hc1 : Continuous (fun ht : ℝ × ℝ => mixState p (newS ht.1 ht.2)) := by
        rw [MState.toMat_IsEmbedding.continuous_iff]
        refine Continuous.subtype_mk ?_ _
        change Continuous (fun ht : ℝ × ℝ => (mixState p (newS ht.1 ht.2)).m)
        have h1 : (fun ht : ℝ × ℝ => (mixState p (newS ht.1 ht.2)).m) =
            fun ht => ∑ s : SignVec k, ((p s : ℝ) : ℂ) • (newS ht.1 ht.2 s).m :=
          funext fun ht => mixState_mat p (newS ht.1 ht.2)
        rw [h1]
        exact continuous_finsetSum Finset.univ fun s _ =>
          continuous_matrix_smul_const ((p s : ℝ) : ℂ) (hcont_new_s s)
      have hc2 : Continuous (fun ht : ℝ × ℝ => mixState p (oldS ht.1)) := by
        rw [MState.toMat_IsEmbedding.continuous_iff]
        refine Continuous.subtype_mk ?_ _
        change Continuous (fun ht : ℝ × ℝ => (mixState p (oldS ht.1)).m)
        have h2 : (fun ht : ℝ × ℝ => (mixState p (oldS ht.1)).m) =
            fun ht => ∑ s : SignVec k, ((p s : ℝ) : ℂ) • (oldS ht.1 s).m :=
          funext fun ht => mixState_mat p (oldS ht.1)
        rw [h2]
        exact continuous_finsetSum Finset.univ fun s _ =>
          continuous_matrix_smul_const ((p s : ℝ) : ℂ) ((hcont_old_s s).comp continuous_fst)
      exact ((Sᵥₙ_continuous.comp hc1).sub (Sᵥₙ_continuous.comp hc2)).sub continuous_const
    -- Joint integrability on (0, 1] × (0, 1] for Fubini swap of 3 h² ΔV(h, t, y)
    have hdelta_int : ∀ y : SignVec k → ℝ,
        MeasureTheory.IntegrableOn
          (Function.uncurry fun h t : ℝ =>
            3 * h ^ 2 * (pgmRisk p (oldS h) y - pgmRisk p (newS h t) y))
          (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
      intro y
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hcont : ContinuousOn
          (Function.uncurry fun h t : ℝ =>
            3 * h ^ 2 * (pgmRisk p (oldS h) y - pgmRisk p (newS h t) y))
          (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) := by
        have h1 : ContinuousOn (fun ht : ℝ × ℝ => 3 * ht.1 ^ 2) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) :=
          (continuous_const.mul (continuous_fst.pow 2)).continuousOn
        have h2 : ContinuousOn (fun ht : ℝ × ℝ => pgmRisk p (oldS ht.1) y) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) :=
          (continuousOn_pgmRisk_rec p (τ_prev ω) y).comp continuousOn_fst fun ht hht => hht.1.1
        have h3 : ContinuousOn (fun ht : ℝ × ℝ => pgmRisk p (newS ht.1 ht.2) y) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) :=
          (hcont_Vnew_ht y).mono fun ht hht => ⟨hht.1.1, trivial⟩
        exact h1.mul (h2.sub h3)
      refine MeasureTheory.IntegrableOn.of_bound ?_
        (hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc))
        (3 * probExpect p (fun s => (y s) ^ 2)) ?_
      · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
        simp [Real.volume_Ioc]
      · refine (MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
          (Filter.Eventually.of_forall fun ht hht => ?_)
        have hsub_nn := pgmRisk_sub_nonneg p (oldS ht.1) (τ_B ω ht.2) y
        have h1_le := pgmRisk_le_expect_sq p (oldS ht.1) y
        have h2_nn := pgmRisk_nonneg p (newS ht.1 ht.2) y
        have hh2 : ht.1 ^ 2 ≤ 1 := by nlinarith [hht.1.1, hht.1.2]
        have hE_nn : 0 ≤ probExpect p (fun s => (y s) ^ 2) := probExpect_nonneg p fun s => sq_nonneg _
        change ‖3 * ht.1 ^ 2 * (pgmRisk p (oldS ht.1) y - pgmRisk p (newS ht.1 ht.2) y)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hsub_nn)]
        nlinarith [sq_nonneg ht.1]
    have hgain_int_t : ∀ y : SignVec k → ℝ,
        IntervalIntegrable (fun t : ℝ => replayGain p (τ_prev ω) (τ_B ω t) y) MeasureTheory.volume 0 1 := by
      intro y
      have heq : (fun t : ℝ => replayGain p (τ_prev ω) (τ_B ω t) y) =
          fun t => ∫ h in (0 : ℝ)..1, 3 * h ^ 2 * (pgmRisk p (oldS h) y - pgmRisk p (newS h t) y) :=
        funext fun t => replayGain_eq_integral_sub p (τ_prev ω) (τ_B ω t) y
      rw [heq]
      exact (intervalIntegrable_integral_of_integrableOn_sq
        (fun h t => 3 * h ^ 2 * (pgmRisk p (oldS h) y - pgmRisk p (newS h t) y)) (hdelta_int y)).2
    have hI_int_ht : MeasureTheory.IntegrableOn
        (Function.uncurry fun h t : ℝ => h * condInfoJ p (oldS h) (τ_B ω t))
        (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hcont : Continuous (Function.uncurry fun h t : ℝ => h * condInfoJ p (oldS h) (τ_B ω t)) :=
        continuous_fst.mul hcont_I_ht
      exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hI_int_t : IntervalIntegrable
        (fun t : ℝ => ∫ h in (0 : ℝ)..1, h * condInfoJ p (oldS h) (τ_B ω t)) MeasureTheory.volume 0 1 :=
      (intervalIntegrable_integral_of_integrableOn_sq
        (fun h t => h * condInfoJ p (oldS h) (τ_B ω t)) hI_int_ht).2
    -- Part 1: integrate record_h_bridge_bound over t ∈ [0, 1]
    constructor
    · rw [← intervalIntegral.integral_finsetSum fun a _ => hgain_int_t (signCoord a),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        ((intervalIntegrable_finsetSum Finset.univ _ fun a _ => hgain_int_t (signCoord a)).const_mul Real.pi)
        (hI_int_t.const_mul 6) fun t _ => ?_
      have hbr := (record_h_bridge_bound p (τ_prev ω) (τ_B ω t)).1
      have hsum : ∑ a : Fin k, replayGain p (τ_prev ω) (τ_B ω t) (signCoord a) =
          ∑ a : Fin k, ∫ h in (0 : ℝ)..1, 3 * h ^ 2 *
            (pgmRisk p (oldS h) (signCoord a) - pgmRisk p (newS h t) (signCoord a)) :=
        Finset.sum_congr rfl fun a _ => replayGain_eq_integral_sub p (τ_prev ω) (τ_B ω t) (signCoord a)
      rw [hsum]; exact hbr
    -- Part 2: AM-GM upper bound on BridgeI for every β > 0
    · intro β hβ
      let E_t : ℝ → ℝ := fun t =>
        ∑ i : ι, ∑ s : SignVec k, (p s : ℝ) * ((τ_B ω t s).m * ((T ω i).mat * (T ω i).mat)).trace.re
      have hE_cont : Continuous E_t :=
        continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun s _ =>
          continuous_const.mul (Complex.continuous_re.comp
            (continuousOn_univ.mp
              (continuousOn_matrix_trace (continuousOn_matrix_mul (hcont_τB_s s).continuousOn continuousOn_const))))
      have hI_le_R : ∀ (h : ℝ), 0 < h → ∀ t ∈ Set.Icc (0 : ℝ) 1,
          condInfoJ p (oldS h) (τ_B ω t) ≤
            ∫ u in (0 : ℝ)..1,
              ((Real.pi * β * h / 2) * ∑ i : ι, (pgmRisk p (oldS h) (x ω i) - pgmRisk p (newS h u) (x ω i)) +
               (Real.pi / (2 * β * h)) * lam ^ 2 * E_t u) := fun h hh t ht =>
        condInfoJ_field_amgm_le p (τ_prev ω) (σ₀ ω) (H₀ ω) lam (x ω) (T ω) hβ hh ht
      -- Swap (t, h) on LHS, multiply hI_le_R by h, and integrate over h ∈ [0, 1] and t ∈ [0, 1]
      have hswap_I : ∫ t in (0 : ℝ)..1, ∫ h in (0 : ℝ)..1, h * condInfoJ p (oldS h) (τ_B ω t) =
          ∫ h in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, h * condInfoJ p (oldS h) (τ_B ω t) :=
        (MeasureTheory.intervalIntegral_intervalIntegral_swap hI_int_ht).symm
      rw [hswap_I]
      have hinner_I : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
          ∫ t in (0 : ℝ)..1, h * condInfoJ p (oldS h) (τ_B ω t) ≤
            (Real.pi * β / 6) * (∑ i : ι, ∫ u in (0 : ℝ)..1, 3 * h ^ 2 * (pgmRisk p (oldS h) (x ω i) - pgmRisk p (newS h u) (x ω i))) +
            (Real.pi / (2 * β)) * lam ^ 2 * (∫ u in (0 : ℝ)..1, E_t u) := by
        intro h hh
        have hIt_cont : Continuous (fun t : ℝ => condInfoJ p (oldS h) (τ_B ω t)) :=
          continuous_slice_right (fun h' t => condInfoJ p (oldS h') (τ_B ω t)) h hcont_I_ht
        have hV_t : ∀ i : ι, Continuous (fun u : ℝ => pgmRisk p (newS h u) (x ω i)) := fun i =>
          continuous_slice_right_of_continuousOn
            (fun h' u => pgmRisk p (newS h' u) (x ω i)) h hh.1 (hcont_Vnew_ht (x ω i))
        have hcont_hI : Continuous (fun t : ℝ => h * condInfoJ p (oldS h) (τ_B ω t)) :=
          continuous_const.mul hIt_cont
        have hmono_t := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
          (hcont_hI.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
          (intervalIntegrable_const (c := h * ∫ u in (0 : ℝ)..1,
            ((Real.pi * β * h / 2) * ∑ i : ι, (pgmRisk p (oldS h) (x ω i) - pgmRisk p (newS h u) (x ω i)) +
             (Real.pi / (2 * β * h)) * lam ^ 2 * E_t u))) fun t ht =>
            mul_le_mul_of_nonneg_left (hI_le_R h hh.1 t ht) hh.1.le
        rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono_t
        have h1 : ∀ i : ι, IntervalIntegrable (fun u : ℝ => pgmRisk p (oldS h) (x ω i) - pgmRisk p (newS h u) (x ω i))
            MeasureTheory.volume 0 1 := fun i => (continuous_const.sub (hV_t i)).intervalIntegrable _ _
        have hR_split : h * ∫ u in (0 : ℝ)..1,
              ((Real.pi * β * h / 2) * ∑ i : ι, (pgmRisk p (oldS h) (x ω i) - pgmRisk p (newS h u) (x ω i)) +
               (Real.pi / (2 * β * h)) * lam ^ 2 * E_t u) =
            (Real.pi * β / 6) * (∑ i : ι, ∫ u in (0 : ℝ)..1, 3 * h ^ 2 * (pgmRisk p (oldS h) (x ω i) - pgmRisk p (newS h u) (x ω i))) +
            (Real.pi / (2 * β)) * lam ^ 2 * (∫ u in (0 : ℝ)..1, E_t u) := by
          rw [intervalIntegral.integral_add
            ((intervalIntegrable_finsetSum Finset.univ _ fun i _ => h1 i).const_mul (Real.pi * β * h / 2))
            (hE_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1 |>.const_mul ((Real.pi / (2 * β * h)) * lam ^ 2)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finsetSum fun i _ => h1 i, mul_add]
          have hterm1 : h * ((Real.pi * β * h / 2) * ∑ i : ι, ∫ u in (0 : ℝ)..1, (pgmRisk p (oldS h) (x ω i) - pgmRisk p (newS h u) (x ω i))) =
              (Real.pi * β / 6) * ∑ i : ι, ∫ u in (0 : ℝ)..1, 3 * h ^ 2 * (pgmRisk p (oldS h) (x ω i) - pgmRisk p (newS h u) (x ω i)) := by
            simp_rw [intervalIntegral.integral_const_mul, ← Finset.mul_sum]; ring
          have hterm2 : h * ((Real.pi / (2 * β * h)) * lam ^ 2 * ∫ u in (0 : ℝ)..1, E_t u) =
              (Real.pi / (2 * β)) * lam ^ 2 * ∫ u in (0 : ℝ)..1, E_t u := by
            field_simp [hh.1.ne', hβ.ne']
          rw [hterm1, hterm2]
        linarith
      -- Integrate hinner_I over h ∈ [0, 1] and swap (h, u) back to replayGain
      have hint_L_h : IntervalIntegrable (fun h : ℝ => ∫ t in (0 : ℝ)..1, h * condInfoJ p (oldS h) (τ_B ω t))
          MeasureTheory.volume 0 1 :=
        (intervalIntegrable_integral_of_integrableOn_sq
          (fun h t => h * condInfoJ p (oldS h) (τ_B ω t)) hI_int_ht).1
      have hint_R_i : ∀ i : ι, IntervalIntegrable
          (fun h : ℝ => ∫ u in (0 : ℝ)..1, 3 * h ^ 2 * (pgmRisk p (oldS h) (x ω i) - pgmRisk p (newS h u) (x ω i)))
          MeasureTheory.volume 0 1 := fun i =>
        (intervalIntegrable_integral_of_integrableOn_sq
          (fun h u => 3 * h ^ 2 * (pgmRisk p (oldS h) (x ω i) - pgmRisk p (newS h u) (x ω i)))
          (hdelta_int (x ω i))).1
      have hmono_h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        hint_L_h
        (((intervalIntegrable_finsetSum Finset.univ _ fun i _ => hint_R_i i).const_mul (Real.pi * β / 6)).add
          (intervalIntegrable_const (c := (Real.pi / (2 * β)) * lam ^ 2 * (∫ u in (0 : ℝ)..1, E_t u))))
        fun h hh => by
          by_cases hh0 : h = 0
          · subst hh0
            have h0 : ∫ t in (0 : ℝ)..1, (0 : ℝ) * condInfoJ p (oldS 0) (τ_B ω t) = 0 := by simp
            rw [h0]
            refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
              intervalIntegral.integral_nonneg (by norm_num) fun u _ => by simp)) ?_
            refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun u _ =>
              Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => mul_nonneg (prob_nonneg p s) ?_)
            have hpsd : ((T ω i).mat * (T ω i).mat).PosSemidef := by
              have h1 : (T ω i).mat * (T ω i).mat = (T ω i).matᴴ * (T ω i).mat := by rw [(T ω i).H]
              rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self (T ω i).mat
            let TM : HermitianMat dB ℂ := ⟨(T ω i).mat * (T ω i).mat, by
              rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hpsd.isHermitian.eq⟩
            have hM : 0 ≤ ⟪(τ_B ω u s).M, TM⟫ :=
              HermitianMat.inner_ge_zero (τ_B ω u s).nonneg (HermitianMat.zero_le_iff.mpr hpsd)
            rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex] at hM
            exact hM
          · exact hinner_I h ⟨lt_of_le_of_ne hh.1 (Ne.symm hh0), hh.2⟩
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_finsetSum Finset.univ _ fun i _ => hint_R_i i).const_mul (Real.pi * β / 6))
        (intervalIntegrable_const (c := (Real.pi / (2 * β)) * lam ^ 2 * (∫ u in (0 : ℝ)..1, E_t u))),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun i _ => hint_R_i i,
        intervalIntegral.integral_const, sub_zero, one_smul] at hmono_h
      have hswap_back : ∀ i : ι,
          ∫ h in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, 3 * h ^ 2 * (pgmRisk p (oldS h) (x ω i) - pgmRisk p (newS h u) (x ω i)) =
          ∫ u in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω u) (x ω i) := fun i => by
        rw [MeasureTheory.intervalIntegral_intervalIntegral_swap (hdelta_int (x ω i))]
        exact intervalIntegral.integral_congr fun u _ => (replayGain_eq_integral_sub p (τ_prev ω) (τ_B ω u) (x ω i)).symm
      simp_rw [hswap_back] at hmono_h
      exact hmono_h
  -- Average over public data ω ~ pub and optimize β > 0
  have hpiG_le : Real.pi * G_j ≤ 6 * BridgeI := by
    dsimp only [G_j, BridgeI]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hper_omega ω).1 (prob_nonneg pub ω)
    linarith
  have hBridge_amgm : ∀ α : ℝ, 0 < α →
      BridgeI ≤ (α / 2) * (Real.pi ^ 2 * lam ^ 2 * E_j) + (1 / (2 * α)) * (Γ_x / 3) := by
    intro α hα
    let β : ℝ := 1 / (Real.pi * α)
    have hβ : 0 < β := by positivity
    calc BridgeI
        ≤ ∑ ω : Ω, (pub ω : ℝ) *
            ((Real.pi * β / 6) * (∑ i : ι, ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (x ω i)) +
             (Real.pi / (2 * β)) * lam ^ 2 *
               (∫ t in (0 : ℝ)..1, ∑ i : ι, ∑ s : SignVec k, (p s : ℝ) *
                 ((τ_B ω t s).m * ((T ω i).mat * (T ω i).mat)).trace.re)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((hper_omega ω).2 β hβ) (prob_nonneg pub ω)
      _ = (Real.pi * β / 6) * Γ_x + (Real.pi / (2 * β)) * lam ^ 2 * E_j := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          dsimp only [Γ_x, E_j]
          rw [Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> (refine Finset.sum_congr rfl fun ω _ => by ring)
      _ = (α / 2) * (Real.pi ^ 2 * lam ^ 2 * E_j) + (1 / (2 * α)) * (Γ_x / 3) := by
          dsimp only [β]
          field_simp [Real.pi_pos.ne', hα.ne']
          ring
  have hEj_nn : 0 ≤ E_j := by
    refine Finset.sum_nonneg fun ω _ => mul_nonneg (prob_nonneg pub ω)
      (intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => mul_nonneg (prob_nonneg p s) ?_)
    have hpsd : ((T ω i).mat * (T ω i).mat).PosSemidef := by
      have h1 : (T ω i).mat * (T ω i).mat = (T ω i).matᴴ * (T ω i).mat := by rw [(T ω i).H]
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self (T ω i).mat
    let TM : HermitianMat dB ℂ := ⟨(T ω i).mat * (T ω i).mat, by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hpsd.isHermitian.eq⟩
    have hM : 0 ≤ ⟪(τ_B ω t s).M, TM⟫ :=
      HermitianMat.inner_ge_zero (τ_B ω t s).nonneg (HermitianMat.zero_le_iff.mpr hpsd)
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex] at hM
    exact hM
  have hGx_nn : 0 ≤ Γ_x :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (prob_nonneg pub ω)
      (Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
        (lem_gain_quad_form p (τ_prev ω) (τ_B ω t)).2.1.nonneg (x ω i))
  have hBridge_le : BridgeI ≤ Real.pi * |lam| * Real.sqrt (E_j * Γ_x / 3) := by
    have hsqrt := amgm_to_sqrt_le (by positivity : 0 ≤ Real.pi ^ 2 * lam ^ 2 * E_j)
      (by positivity : 0 ≤ Γ_x / 3) hBridge_amgm
    have hsimp : Real.sqrt ((Real.pi ^ 2 * lam ^ 2 * E_j) * (Γ_x / 3)) =
        Real.pi * |lam| * Real.sqrt (E_j * Γ_x / 3) := by
      rw [show (Real.pi ^ 2 * lam ^ 2 * E_j) * (Γ_x / 3) = (Real.pi * |lam|) ^ 2 * (E_j * Γ_x / 3) by
        rw [mul_pow, sq_abs]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    linarith
  refine ⟨hBridge_le, ?_⟩
  have hdiv := div_le_div_of_nonneg_right
    (le_trans hpiG_le (mul_le_mul_of_nonneg_left hBridge_le (by norm_num : (0 : ℝ) ≤ 6))) Real.pi_pos.le
  rw [mul_div_cancel_left₀ _ Real.pi_pos.ne'] at hdiv
  have hrhs : 6 * (Real.pi * |lam| * Real.sqrt (E_j * Γ_x / 3)) / Real.pi =
      2 * Real.sqrt 3 * |lam| * Real.sqrt (E_j * Γ_x) := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [Real.sqrt_div (mul_nonneg hEj_nn hGx_nn) 3,
      show 6 * (Real.pi * |lam| * (Real.sqrt (E_j * Γ_x) / Real.sqrt 3)) / Real.pi =
        (6 / Real.sqrt 3) * |lam| * Real.sqrt (E_j * Γ_x) by field_simp [Real.pi_pos.ne', h3ne]]
    have h6 : (6 : ℝ) / Real.sqrt 3 = 2 * Real.sqrt 3 := by
      rw [div_eq_iff h3ne]; linarith [h3]
    rw [h6]
  linarith

/-! #### Assertion 4: Target-Update Variance Bound (`sec_information.tex:179–184`) -/

/-- Pointwise single-stop error expansion for candidate predictor `P_old ⊗ 1 + 1 ⊗ U`. -/
private lemma pgmRisk_target_update_pointwise {S d_old dB : Type} [Fintype S]
    [Fintype d_old] [DecidableEq d_old] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (oldState : S → MState d_old) (τ_B : S → MState dB)
    (U : Matrix dB dB ℂ) (hU : Uᴴ = U) (x y : S → ℝ) :
    let newState : S → MState (d_old × dB) := fun s => oldState s ⊗ᴹ τ_B s
    pgmRisk p newState (fun s => x s + y s) ≤
      pgmRisk p oldState x +
      ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∑ s : S, (p s : ℝ) *
          (2 * (x s - ((oldState s).m * optPred p oldState θ x).trace.re)) *
          (y s - ((τ_B s).m * U).trace.re)) +
      ∑ s : S, (p s : ℝ) * ((τ_B s).m * ((U - (y s : ℂ) • 1) * (U - (y s : ℂ) • 1))).trace.re := by
  intro newState
  have hθ_bound : ∀ θ : ℝ,
      pairNormSq p newState
          (fun s => ((J_theta_target θ (fun t => x t + y t) s).1 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).1,
                     (J_theta_target θ (fun t => x t + y t) s).2 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).2)) ≤
        pairNormSq p oldState
          (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p oldState θ x) s).1,
                     (J_theta_target θ x s).2 - (J_theta θ (optPred p oldState θ x) s).2)) +
        ∑ s : S, (p s : ℝ) * (2 * (x s - ((oldState s).m * optPred p oldState θ x).trace.re)) *
          (y s - ((τ_B s).m * U).trace.re) +
        ∑ s : S, (p s : ℝ) * ((τ_B s).m * ((U - (y s : ℂ) • 1) * (U - (y s : ℂ) • 1))).trace.re := by
    intro θ
    let Pold := optPred p oldState θ x
    let Qcand : Matrix (d_old × dB) (d_old × dB) ℂ :=
      Pold ⊗ₖ (1 : Matrix dB dB ℂ) + (1 : Matrix d_old d_old ℂ) ⊗ₖ U
    have hmin := (adjoint_pair_normal_eq p newState θ (fun t => x t + y t)).2.2.2 Qcand
    have hle_cand : pairNormSq p newState
        (fun s => ((J_theta_target θ (fun t => x t + y t) s).1 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).1,
                   (J_theta_target θ (fun t => x t + y t) s).2 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).2)) ≤
        pairNormSq p newState
        (fun s => ((J_theta_target θ (fun t => x t + y t) s).1 - (J_theta θ Qcand s).1,
                   (J_theta_target θ (fun t => x t + y t) s).2 - (J_theta θ Qcand s).2)) := by
      linarith [pairNormSq_nonneg p newState (J_theta θ (optPred p newState θ (fun t => x t + y t) - Qcand))]
    let A : S → Matrix (d_old × dB) (d_old × dB) ℂ × Matrix (d_old × dB) (d_old × dB) ℂ :=
      fun s => (((J_theta_target θ x s).1 - (J_theta θ Pold s).1) ⊗ₖ (1 : Matrix dB dB ℂ),
                ((J_theta_target θ x s).2 - (J_theta θ Pold s).2) ⊗ₖ (1 : Matrix dB dB ℂ))
    let B : S → Matrix (d_old × dB) (d_old × dB) ℂ × Matrix (d_old × dB) (d_old × dB) ℂ :=
      fun s => ((1 : Matrix d_old d_old ℂ) ⊗ₖ ((Real.sin θ : ℂ) • ((y s : ℂ) • 1 - U)),
                (1 : Matrix d_old d_old ℂ) ⊗ₖ ((Real.cos θ : ℂ) • ((y s : ℂ) • 1 - U)))
    have hsplit : (fun s => ((J_theta_target θ (fun t => x t + y t) s).1 - (J_theta θ Qcand s).1,
                             (J_theta_target θ (fun t => x t + y t) s).2 - (J_theta θ Qcand s).2)) =
        fun s => ((A s).1 + (B s).1, (A s).2 + (B s).2) := by
      funext s
      ext i j <;> (
        simp only [A, B, Qcand, J_theta_target, J_theta, hU, Matrix.conjTranspose_add,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          smul_eq_mul, Prod.ext_iff]
        by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
          simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, one_mul,
            mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add] <;>
          (push_cast; ring))
    have hexp : pairNormSq p newState (fun s => ((A s).1 + (B s).1, (A s).2 + (B s).2)) =
        pairNormSq p newState A + 2 * pairInner p newState A B + pairNormSq p newState B := by
      unfold pairNormSq
      rw [pairInner_add_left, pairInner_add_right, pairInner_add_right, pairInner_symm p newState B A]
      ring
    have hA_norm : pairNormSq p newState A = pairNormSq p oldState
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ Pold s).1,
                   (J_theta_target θ x s).2 - (J_theta θ Pold s).2)) := by
      unfold pairNormSq
      let U0 : S → Matrix d_old d_old ℂ × Matrix d_old d_old ℂ :=
        fun s => ((J_theta_target θ x s).1 - (J_theta θ Pold s).1,
                  (J_theta_target θ x s).2 - (J_theta θ Pold s).2)
      have hA_eq : A = fun s => ((U0 s).1 ⊗ₖ (1 : Matrix dB dB ℂ), (U0 s).2 ⊗ₖ (1 : Matrix dB dB ℂ)) := rfl
      rw [hA_eq, pairInner_tensor_right]
      congr 1; funext s; exact MState.traceRight_prod_eq (oldState s) (τ_B s)
    have hB_norm : pairNormSq p newState B =
        ∑ s : S, (p s : ℝ) * ((τ_B s).m * ((U - (y s : ℂ) • 1) * (U - (y s : ℂ) • 1))).trace.re := by
      unfold pairNormSq pairInner
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hcomp : ∀ c : ℝ,
          ((newState s).m * ((1 : Matrix d_old d_old ℂ) ⊗ₖ ((c : ℂ) • ((y s : ℂ) • 1 - U)))ᴴ *
            ((1 : Matrix d_old d_old ℂ) ⊗ₖ ((c : ℂ) • ((y s : ℂ) • 1 - U)))).trace.re =
          c ^ 2 * ((τ_B s).m * ((U - (y s : ℂ) • 1) * (U - (y s : ℂ) • 1))).trace.re := by
        intro c
        change (((oldState s).m ⊗ₖ (τ_B s).m) * (1 ⊗ₖ ((c : ℂ) • ((y s : ℂ) • 1 - U)))ᴴ *
            (1 ⊗ₖ ((c : ℂ) • ((y s : ℂ) • 1 - U)))).trace.re = _
        have hdiffH : ((y s : ℂ) • (1 : Matrix dB dB ℂ) - U)ᴴ = (y s : ℂ) • 1 - U := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hU,
            Complex.star_def, Complex.conj_ofReal]
        have hsq_eq : ((y s : ℂ) • (1 : Matrix dB dB ℂ) - U) * ((y s : ℂ) • 1 - U) =
            (U - (y s : ℂ) • 1) * (U - (y s : ℂ) • 1) := by
          rw [← neg_sub U ((y s : ℂ) • 1), Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
          hdiffH, Complex.star_def, Complex.conj_ofReal, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, Matrix.trace_kronecker,
          (oldState s).tr', one_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc, hsq_eq]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul]
        ring
      change ((newState s).m * (B s).1ᴴ * (B s).1).trace.re +
          ((newState s).m * (B s).2ᴴ * (B s).2).trace.re = _
      dsimp only [B]
      rw [hcomp (Real.sin θ), hcomp (Real.cos θ)]
      linear_combination ((τ_B s).m * ((U - (y s : ℂ) • 1) * (U - (y s : ℂ) • 1))).trace.re *
        Real.sin_sq_add_cos_sq θ
    have hAB_inner : 2 * pairInner p newState A B =
        ∑ s : S, (p s : ℝ) * (2 * (x s - ((oldState s).m * Pold).trace.re)) *
          (y s - ((τ_B s).m * U).trace.re) := by
      unfold pairInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have htrB : ((τ_B s).m * ((y s : ℂ) • 1 - U)).trace =
          (((y s - ((τ_B s).m * U).trace.re) : ℝ) : ℂ) := by
        have him : ((τ_B s).m * U).trace.im = 0 := by
          have hτH : (τ_B s).mᴴ = (τ_B s).m := (τ_B s).M.H
          have hc : star ((τ_B s).m * U).trace = ((τ_B s).m * U).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hτH, hU,
              Matrix.trace_mul_comm]
          have := congrArg Complex.im hc
          simp only [Complex.star_def, Complex.conj_im] at this
          linarith
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul, (τ_B s).tr', mul_one]
        exact Complex.ext (by simp) (by simp [him])
      have h1 : ((newState s).m * (A s).1ᴴ * (B s).1).trace.re =
          (Real.sin θ) ^ 2 * (x s - ((oldState s).m * Pold).trace.re) *
            (y s - ((τ_B s).m * U).trace.re) := by
        have hA1 : (A s).1 = ((Real.sin θ : ℂ) • ((x s : ℂ) • (1 : Matrix d_old d_old ℂ) - Pold)) ⊗ₖ
            (1 : Matrix dB dB ℂ) := by
          simp only [A, J_theta_target, J_theta, Complex.ofReal_mul, ← smul_smul, ← smul_sub]
        rw [hA1]
        change (((oldState s).m ⊗ₖ (τ_B s).m) *
            (((Real.sin θ : ℂ) • ((x s : ℂ) • 1 - Pold)) ⊗ₖ 1)ᴴ *
            (1 ⊗ₖ ((Real.sin θ : ℂ) • ((y s : ℂ) • 1 - U)))).trace.re = _
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
          Matrix.trace_kronecker, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, htrB]
        have hconjP : ((oldState s).m * ((x s : ℂ) • 1 - Pold)ᴴ).trace.re =
            x s - ((oldState s).m * Pold).trace.re := by
          have holdH : (oldState s).mᴴ = (oldState s).m := (oldState s).M.H
          have hc : star ((oldState s).m * ((x s : ℂ) • 1 - Pold)ᴴ).trace =
              ((oldState s).m * ((x s : ℂ) • 1 - Pold)).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              holdH, Matrix.trace_mul_comm]
          have hre := congrArg Complex.re hc
          simp only [Complex.star_def, Complex.conj_re] at hre
          rw [hre, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
            Matrix.trace_smul, smul_eq_mul, (oldState s).tr', mul_one, Complex.sub_re,
            Complex.ofReal_re]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, zero_mul, add_zero]
        rw [hconjP]; ring
      have h2 : ((newState s).m * (A s).2ᴴ * (B s).2).trace.re =
          (Real.cos θ) ^ 2 * (x s - ((oldState s).m * Pold).trace.re) *
            (y s - ((τ_B s).m * U).trace.re) := by
        have hA2 : (A s).2 = ((Real.cos θ : ℂ) • ((x s : ℂ) • (1 : Matrix d_old d_old ℂ) - Poldᴴ)) ⊗ₖ
            (1 : Matrix dB dB ℂ) := by
          simp only [A, J_theta_target, J_theta, Complex.ofReal_mul, ← smul_smul, ← smul_sub]
        rw [hA2]
        change (((oldState s).m ⊗ₖ (τ_B s).m) *
            (((Real.cos θ : ℂ) • ((x s : ℂ) • 1 - Poldᴴ)) ⊗ₖ 1)ᴴ *
            (1 ⊗ₖ ((Real.cos θ : ℂ) • ((y s : ℂ) • 1 - U)))).trace.re = _
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
          Matrix.trace_kronecker, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, htrB,
          Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul, (oldState s).tr', mul_one]
        simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
        ring
      rw [h1, h2]
      linear_combination 2 * (p s : ℝ) * (x s - ((oldState s).m * Pold).trace.re) *
        (y s - ((τ_B s).m * U).trace.re) * Real.sin_sq_add_cos_sq θ
    rw [hsplit, hexp, hA_norm, hAB_inner, hB_norm] at hle_cand
    exact hle_cand
  -- Integrate hθ_bound over θ ∈ [0, π/2] with weight 2 / π
  have hcont_L : Continuous (fun θ : ℝ => pairNormSq p newState
      (fun s => ((J_theta_target θ (fun t => x t + y t) s).1 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).1,
                 (J_theta_target θ (fun t => x t + y t) s).2 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).2))) := by
    have heq := funext fun θ => (adjoint_pair_normal_eq p newState θ (fun t => x t + y t)).2.2.1
    rw [heq]
    exact continuous_const.sub (Complex.continuous_re.comp
      ((continuous_const.mul (optPred_continuous p newState _)).matrix_trace))
  have hcont_R1 : Continuous (fun θ : ℝ => pairNormSq p oldState
      (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p oldState θ x) s).1,
                 (J_theta_target θ x s).2 - (J_theta θ (optPred p oldState θ x) s).2))) := by
    have heq := funext fun θ => (adjoint_pair_normal_eq p oldState θ x).2.2.1
    rw [heq]
    exact continuous_const.sub (Complex.continuous_re.comp
      ((continuous_const.mul (optPred_continuous p oldState x)).matrix_trace))
  have hcont_R2 : Continuous (fun θ : ℝ => ∑ s : S, (p s : ℝ) *
      (2 * (x s - ((oldState s).m * optPred p oldState θ x).trace.re)) * (y s - ((τ_B s).m * U).trace.re)) :=
    continuous_finsetSum Finset.univ fun s _ =>
      (continuous_const.mul (continuous_const.mul (continuous_const.sub
        (Complex.continuous_re.comp ((continuous_const.mul (optPred_continuous p oldState x)).matrix_trace))))).mul
          continuous_const
  let C_var : ℝ := ∑ s : S, (p s : ℝ) * ((τ_B s).m * ((U - (y s : ℂ) • 1) * (U - (y s : ℂ) • 1))).trace.re
  have hcont_R12 : Continuous (fun θ : ℝ =>
      pairNormSq p oldState
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p oldState θ x) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (optPred p oldState θ x) s).2)) +
      ∑ s : S, (p s : ℝ) * (2 * (x s - ((oldState s).m * optPred p oldState θ x).trace.re)) *
        (y s - ((τ_B s).m * U).trace.re)) := hcont_R1.add hcont_R2
  have hcont_rhs : Continuous (fun θ : ℝ =>
      pairNormSq p oldState
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p oldState θ x) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (optPred p oldState θ x) s).2)) +
      ∑ s : S, (p s : ℝ) * (2 * (x s - ((oldState s).m * optPred p oldState θ x).trace.re)) *
        (y s - ((τ_B s).m * U).trace.re) + C_var) := hcont_R12.add continuous_const
  have hmono := intervalIntegral.integral_mono_on (half_pos Real.pi_pos).le
    (hcont_L.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
    (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
    fun θ _ => hθ_bound θ
  rw [intervalIntegral.integral_add (hcont_R12.intervalIntegrable _ _) (intervalIntegrable_const (c := C_var)),
    intervalIntegral.integral_add (hcont_R1.intervalIntegrable _ _) (hcont_R2.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 / Real.pi)
  rw [(two_kernels_pgm_identity p newState _).2, (two_kernels_pgm_identity p oldState x).2]
  have hpi : (2 / Real.pi) * (Real.pi / 2 * C_var) = C_var := by
    field_simp [Real.pi_pos.ne']
  linarith

/-- **Lemma D.2, Assertion 4a (Target-update variance bound, discrete new-stop distribution, `sec_information.tex:179–184`)**:
    If Hermitian test `U t` on the new replay `τ_B t` has conditional mean `y(χ)` when averaged over
    the new stop `t ~ q`, then
    `E_{t ~ q}[V_j(x + y)] ≤ V_{j-1}(x) + E_{t ~ q, χ}[Tr(τ_B(t, χ) (U t - y(χ) I)²)]`. -/
theorem lem_gain_target_update_discrete {k : ℕ} {T_stop d_prev dB : Type}
    [Fintype T_stop] [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k)) (q : ProbDistribution T_stop)
    (τ_prev : SignVec k → MState d_prev) (τ_B : T_stop → SignVec k → MState dB)
    (U : T_stop → Matrix dB dB ℂ) (hU : ∀ t, (U t)ᴴ = U t)
    (x y : SignVec k → ℝ)
    (hunbiased : ∀ s : SignVec k, ∑ t : T_stop, (q t : ℝ) * ((τ_B t s).m * U t).trace.re = y s) :
    ∑ t : T_stop, (q t : ℝ) * replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y s) ≤
      replayRisk p τ_prev x +
      ∑ t : T_stop, (q t : ℝ) * ∑ s : SignVec k, (p s : ℝ) *
        ((τ_B t s).m * ((U t - (y s : ℂ) • 1) * (U t - (y s : ℂ) • 1))).trace.re := by
  -- For every h ∈ [0, 1], average pgmRisk_target_update_pointwise over t ~ q; cross term vanishes!
  have hfixed_h : ∀ h : ℝ,
      ∑ t : T_stop, (q t : ℝ) * pgmRisk p (fun s => recState k h s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B t s)) (fun s => x s + y s) ≤
        pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev s) x +
        ∑ t : T_stop, (q t : ℝ) * ∑ s : SignVec k, (p s : ℝ) *
          ((τ_B t s).m * ((U t - (y s : ℂ) • 1) * (U t - (y s : ℂ) • 1))).trace.re := by
    intro h
    let oldS : SignVec k → MState (QubitVec k × d_prev) := fun s => recState k h s ⊗ᴹ τ_prev s
    have hpt : ∀ t : T_stop,
        pgmRisk p (fun s => recState k h s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B t s)) (fun s => x s + y s) ≤
          pgmRisk p oldS x +
          ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
            ∑ s : SignVec k, (p s : ℝ) * (2 * (x s - ((oldS s).m * optPred p oldS θ x).trace.re)) *
              (y s - ((τ_B t s).m * U t).trace.re)) +
          ∑ s : SignVec k, (p s : ℝ) * ((τ_B t s).m * ((U t - (y s : ℂ) • 1) * (U t - (y s : ℂ) • 1))).trace.re := by
      intro t
      rw [pgmRisk_assoc p (recState k h) τ_prev (τ_B t)]
      exact pgmRisk_target_update_pointwise p oldS (τ_B t) (U t) (hU t) x y
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt t) (prob_nonneg q t)
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, q.normalized, one_mul] at hsum_le
    -- Show cross term sums to 0 by hunbiased
    have hcross0 : ∑ t : T_stop, (q t : ℝ) * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ∑ s : SignVec k, (p s : ℝ) * (2 * (x s - ((oldS s).m * optPred p oldS θ x).trace.re)) *
            (y s - ((τ_B t s).m * U t).trace.re)) = 0 := by
      have hcont : ∀ (t : T_stop) (s : SignVec k), IntervalIntegrable
          (fun θ : ℝ => (p s : ℝ) * (2 * (x s - ((oldS s).m * optPred p oldS θ x).trace.re)) *
            (y s - ((τ_B t s).m * U t).trace.re)) MeasureTheory.volume 0 (Real.pi / 2) := fun t s =>
        ((continuous_const.mul (continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp
          ((continuous_const.mul (optPred_continuous p oldS x)).matrix_trace))))).mul
            continuous_const).intervalIntegrable _ _
      have hpull : ∀ t : T_stop,
          (q t : ℝ) * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
              ∑ s : SignVec k, (p s : ℝ) * (2 * (x s - ((oldS s).m * optPred p oldS θ x).trace.re)) *
                (y s - ((τ_B t s).m * U t).trace.re)) =
          ∑ s : SignVec k, ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
              (p s : ℝ) * (2 * (x s - ((oldS s).m * optPred p oldS θ x).trace.re))) *
            ((q t : ℝ) * (y s - ((τ_B t s).m * U t).trace.re)) := by
        intro t
        rw [intervalIntegral.integral_finsetSum fun s _ => hcont t s, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [intervalIntegral.integral_mul_const]; ring
      simp_rw [hpull]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [← Finset.mul_sum]
      have h0 : ∑ t : T_stop, (q t : ℝ) * (y s - ((τ_B t s).m * U t).trace.re) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.normalized, one_mul, hunbiased s, sub_self]
      rw [h0, mul_zero]
    rw [hcross0, add_zero] at hsum_le
    exact hsum_le
  -- Integrate hfixed_h against 3 h² dh on [0, 1]
  have hint_t : ∀ t : T_stop, IntervalIntegrable
      (fun h => (q t : ℝ) * (3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B t s)) (fun s => x s + y s)))
      MeasureTheory.volume 0 1 := fun t =>
    (intervalIntegrable_replayRisk_integrand p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y s)).const_mul (q t : ℝ)
  have hL_eq : ∑ t : T_stop, (q t : ℝ) * replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y s) =
      ∫ h in (0 : ℝ)..1, ∑ t : T_stop, (q t : ℝ) * (3 * h ^ 2 *
        pgmRisk p (fun s => recState k h s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B t s)) (fun s => x s + y s)) := by
    rw [intervalIntegral.integral_finsetSum fun t _ => hint_t t]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold replayRisk
    rw [intervalIntegral.integral_const_mul]
  rw [hL_eq]
  have hcont_var_h : Continuous (fun h : ℝ =>
      3 * h ^ 2 * ∑ t : T_stop, (q t : ℝ) * ∑ s : SignVec k, (p s : ℝ) *
        ((τ_B t s).m * ((U t - (y s : ℂ) • 1) * (U t - (y s : ℂ) • 1))).trace.re) :=
    (continuous_const.mul (continuous_id.pow 2)).mul continuous_const
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_finsetSum Finset.univ _ fun t _ => hint_t t)
    ((intervalIntegrable_replayRisk_integrand p τ_prev x).add
      (hcont_var_h.intervalIntegrable (μ := MeasureTheory.volume) 0 1))
    fun h _ => by
      have h1 := mul_le_mul_of_nonneg_left (hfixed_h h) (by positivity : 0 ≤ 3 * h ^ 2)
      rw [Finset.mul_sum] at h1
      have hrew : ∑ t : T_stop, 3 * h ^ 2 * ((q t : ℝ) *
            pgmRisk p (fun s => recState k h s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B t s)) (fun s => x s + y s)) =
          ∑ t : T_stop, (q t : ℝ) * (3 * h ^ 2 *
            pgmRisk p (fun s => recState k h s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B t s)) (fun s => x s + y s)) :=
        Finset.sum_congr rfl fun t _ => by ring
      rw [hrew] at h1; linarith
  rw [intervalIntegral.integral_add (intervalIntegrable_replayRisk_integrand p τ_prev x)
    (hcont_var_h.intervalIntegrable (μ := MeasureTheory.volume) 0 1),
    intervalIntegral.integral_mul_const, integral_three_sq, one_mul] at hmono
  exact hmono

/-- **Lemma D.2, Assertion 4b (Target-update variance bound, continuous uniform stop `t ∈ [0, 1]`, `sec_information.tex:179–184`)**:
    For a uniform stop `t ∈ [0, 1]` with `τ_B t s = evolveState (H_s) t σ₀` and continuous Hermitian
    test `U t` having conditional mean `∫_0^1 Tr(τ_B(t, χ) U t) dt = y(χ)`,
    `∫_0^1 V_j(x + y) dt ≤ V_{j-1}(x) + ∫_0^1 E_χ[Tr(τ_B(t, χ) (U t - y(χ) I)²)] dt`. -/
theorem lem_gain_target_update_uniform {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k))
    (τ_prev : SignVec k → MState d_prev) (σ₀ : MState dB)
    (H_s : SignVec k → HermitianMat dB ℂ)
    (U : ℝ → Matrix dB dB ℂ) (hU_herm : ∀ t, (U t)ᴴ = U t) (hU_cont : Continuous U)
    (x y : SignVec k → ℝ)
    (hunbiased : ∀ s : SignVec k,
      ∫ t in (0 : ℝ)..1, ((evolveState (H_s s) t σ₀).m * U t).trace.re = y s) :
    let τ_B : ℝ → SignVec k → MState dB := fun t s => evolveState (H_s s) t σ₀
    ∫ t in (0 : ℝ)..1, replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y s) ≤
      replayRisk p τ_prev x +
      ∫ t in (0 : ℝ)..1, ∑ s : SignVec k, (p s : ℝ) *
        ((τ_B t s).m * ((U t - (y s : ℂ) • 1) * (U t - (y s : ℂ) • 1))).trace.re := by
  intro τ_B
  let oldS : ℝ → SignVec k → MState (QubitVec k × d_prev) := fun h s => recState k h s ⊗ᴹ τ_prev s
  let newS : ℝ → ℝ → SignVec k → MState ((QubitVec k × d_prev) × dB) := fun h t s => oldS h s ⊗ᴹ τ_B t s
  obtain ⟨hcont_τB_s, _, hcont_Vnew_all⟩ := continuousOn_pgmRisk_rec_evolve p τ_prev σ₀ H_s
  have hcont_Vnew_ht : ContinuousOn (fun ht : ℝ × ℝ => pgmRisk p (newS ht.1 ht.2) (fun s => x s + y s))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := hcont_Vnew_all (fun s => x s + y s)
  have hcont_var : Continuous (fun t : ℝ => ∑ s : SignVec k, (p s : ℝ) *
      ((τ_B t s).m * ((U t - (y s : ℂ) • 1) * (U t - (y s : ℂ) • 1))).trace.re) :=
    continuous_finsetSum Finset.univ fun s _ =>
      continuous_const.mul (Complex.continuous_re.comp
        (continuousOn_univ.mp
          (continuousOn_matrix_trace (continuousOn_matrix_mul (hcont_τB_s s).continuousOn
            (continuousOn_matrix_mul (hU_cont.sub continuous_const).continuousOn
              (hU_cont.sub continuous_const).continuousOn)))))
  have hVnew_int : MeasureTheory.IntegrableOn
      (Function.uncurry fun h t : ℝ => 3 * h ^ 2 * pgmRisk p (newS h t) (fun s => x s + y s))
      (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc (0 : ℝ) 1) := by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : ContinuousOn (Function.uncurry fun h t : ℝ => 3 * h ^ 2 * pgmRisk p (newS h t) (fun s => x s + y s))
        (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) :=
      ((continuous_const.mul (continuous_fst.pow 2)).continuousOn).mul
        (hcont_Vnew_ht.mono fun ht hht => ⟨hht.1.1, trivial⟩)
    refine MeasureTheory.IntegrableOn.of_bound ?_
      (hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc))
      (3 * probExpect p (fun s => (x s + y s) ^ 2)) ?_
    · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]; simp [Real.volume_Ioc]
    · refine (MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
        (Filter.Eventually.of_forall fun ht hht => ?_)
      have hnn := pgmRisk_nonneg p (newS ht.1 ht.2) (fun s => x s + y s)
      have hle := pgmRisk_le_expect_sq p (newS ht.1 ht.2) (fun s => x s + y s)
      have hh2 : ht.1 ^ 2 ≤ 1 := by nlinarith [hht.1.1, hht.1.2]
      have hE_nn : 0 ≤ probExpect p (fun s => (x s + y s) ^ 2) := probExpect_nonneg p fun s => sq_nonneg _
      change ‖3 * ht.1 ^ 2 * pgmRisk p (newS ht.1 ht.2) (fun s => x s + y s)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
      nlinarith [sq_nonneg ht.1]
  -- Swap (t, h), apply pointwise bound for each h > 0, and integrate over t ∈ [0, 1]
  have hL_swap : ∫ t in (0 : ℝ)..1, replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y s) =
      ∫ h in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, 3 * h ^ 2 * pgmRisk p (newS h t) (fun s => x s + y s) := by
    have hcongr : ∀ t : ℝ, replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y s) =
        ∫ h in (0 : ℝ)..1, 3 * h ^ 2 * pgmRisk p (newS h t) (fun s => x s + y s) := fun t => by
      unfold replayRisk
      exact intervalIntegral.integral_congr fun h _ => by rw [pgmRisk_assoc p (recState k h) τ_prev (τ_B t)]
    simp_rw [hcongr]
    exact (MeasureTheory.intervalIntegral_intervalIntegral_swap hVnew_int).symm
  rw [hL_swap]
  have hfixed_h : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..1, 3 * h ^ 2 * pgmRisk p (newS h t) (fun s => x s + y s) ≤
        3 * h ^ 2 * pgmRisk p (oldS h) x +
        3 * h ^ 2 * ∫ t in (0 : ℝ)..1, ∑ s : SignVec k, (p s : ℝ) *
          ((τ_B t s).m * ((U t - (y s : ℂ) • 1) * (U t - (y s : ℂ) • 1))).trace.re := by
    intro h hh
    have hV_t : Continuous (fun t : ℝ => pgmRisk p (newS h t) (fun s => x s + y s)) :=
      continuous_slice_right_of_continuousOn
        (fun h' t => pgmRisk p (newS h' t) (fun s => x s + y s)) h hh.1 hcont_Vnew_ht
    have hcont_cross : ∀ s : SignVec k, Continuous (fun t : ℝ => y s - ((τ_B t s).m * U t).trace.re) := fun s =>
      continuous_const.sub (Complex.continuous_re.comp
        (continuousOn_univ.mp
          (continuousOn_matrix_trace (continuousOn_matrix_mul (hcont_τB_s s).continuousOn hU_cont.continuousOn))))
    have hpull_cross : ∀ t : ℝ,
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
            ∑ s : SignVec k, (p s : ℝ) * (2 * (x s - ((oldS h s).m * optPred p (oldS h) θ x).trace.re)) *
              (y s - ((τ_B t s).m * U t).trace.re) =
        ∑ s : SignVec k, ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (p s : ℝ) * (2 * (x s - ((oldS h s).m * optPred p (oldS h) θ x).trace.re))) *
          (y s - ((τ_B t s).m * U t).trace.re) := by
      intro t
      have hcont_s : ∀ s : SignVec k, IntervalIntegrable
          (fun θ : ℝ => (p s : ℝ) * (2 * (x s - ((oldS h s).m * optPred p (oldS h) θ x).trace.re)) *
            (y s - ((τ_B t s).m * U t).trace.re)) MeasureTheory.volume 0 (Real.pi / 2) := fun s =>
        ((continuous_const.mul (continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp
          ((continuous_const.mul (optPred_continuous p (oldS h) x)).matrix_trace))))).mul
            continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum fun s _ => hcont_s s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [intervalIntegral.integral_mul_const]; ring
    have hcont_cross_sum : Continuous (fun t : ℝ =>
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ∑ s : SignVec k, (p s : ℝ) * (2 * (x s - ((oldS h s).m * optPred p (oldS h) θ x).trace.re)) *
            (y s - ((τ_B t s).m * U t).trace.re)) := by
      simp_rw [hpull_cross]
      exact continuous_finsetSum Finset.univ fun s _ => continuous_const.mul (hcont_cross s)
    have hcross_int0 : ∫ t in (0 : ℝ)..1,
        ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ∑ s : SignVec k, (p s : ℝ) * (2 * (x s - ((oldS h s).m * optPred p (oldS h) θ x).trace.re)) *
            (y s - ((τ_B t s).m * U t).trace.re)) = 0 := by
      simp_rw [hpull_cross]
      have hcont_term : ∀ s : SignVec k, Continuous (fun t : ℝ =>
          ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (p s : ℝ) * (2 * (x s - ((oldS h s).m * optPred p (oldS h) θ x).trace.re))) *
          (y s - ((τ_B t s).m * U t).trace.re)) := fun s => continuous_const.mul (hcont_cross s)
      rw [intervalIntegral.integral_finsetSum fun s _ => (hcont_term s).intervalIntegrable _ _]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hcont_trU : Continuous (fun t : ℝ => ((τ_B t s).m * U t).trace.re) :=
        Complex.continuous_re.comp (continuousOn_univ.mp
          (continuousOn_matrix_trace (continuousOn_matrix_mul (hcont_τB_s s).continuousOn hU_cont.continuousOn)))
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (intervalIntegrable_const (c := y s)) (hcont_trU.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, one_smul, hunbiased s, sub_self, mul_zero]
    have hcont_c_cross : Continuous (fun t : ℝ =>
        pgmRisk p (oldS h) x +
        ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ∑ s : SignVec k, (p s : ℝ) * (2 * (x s - ((oldS h s).m * optPred p (oldS h) θ x).trace.re)) *
            (y s - ((τ_B t s).m * U t).trace.re))) :=
      continuous_const.add hcont_cross_sum
    have hcont_rhs : Continuous (fun t : ℝ =>
        pgmRisk p (oldS h) x +
        ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ∑ s : SignVec k, (p s : ℝ) * (2 * (x s - ((oldS h s).m * optPred p (oldS h) θ x).trace.re)) *
            (y s - ((τ_B t s).m * U t).trace.re)) +
        ∑ s : SignVec k, (p s : ℝ) * ((τ_B t s).m * ((U t - (y s : ℂ) • 1) * (U t - (y s : ℂ) • 1))).trace.re) :=
      hcont_c_cross.add hcont_var
    have hmono_t := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hV_t.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      fun t _ => pgmRisk_target_update_pointwise p (oldS h) (τ_B t) (U t) (hU_herm t) x y
    rw [intervalIntegral.integral_add (hcont_c_cross.intervalIntegrable _ _) (hcont_var.intervalIntegrable _ _),
      intervalIntegral.integral_add (intervalIntegrable_const (c := pgmRisk p (oldS h) x))
        (hcont_cross_sum.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, one_smul, hcross_int0, add_zero] at hmono_t
    rw [intervalIntegral.integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hmono_t (by positivity : 0 ≤ 3 * h ^ 2)
    linarith
  have hint_Lh : IntervalIntegrable (fun h : ℝ => ∫ t in (0 : ℝ)..1, 3 * h ^ 2 * pgmRisk p (newS h t) (fun s => x s + y s))
      MeasureTheory.volume 0 1 :=
    (intervalIntegrable_integral_of_integrableOn_sq
      (fun h t => 3 * h ^ 2 * pgmRisk p (newS h t) (fun s => x s + y s)) hVnew_int).1
  have hcont_var_h : Continuous (fun h : ℝ =>
      3 * h ^ 2 * ∫ t in (0 : ℝ)..1, ∑ s : SignVec k, (p s : ℝ) *
        ((τ_B t s).m * ((U t - (y s : ℂ) • 1) * (U t - (y s : ℂ) • 1))).trace.re) :=
    (continuous_const.mul (continuous_id.pow 2)).mul continuous_const
  have hmono_h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hint_Lh
    ((intervalIntegrable_replayRisk_integrand p τ_prev x).add
      (hcont_var_h.intervalIntegrable (μ := MeasureTheory.volume) 0 1))
    fun h hh => by
      by_cases hh0 : h = 0
      · subst hh0; simp
      · exact hfixed_h h ⟨lt_of_le_of_ne hh.1 (Ne.symm hh0), hh.2⟩
  rw [intervalIntegral.integral_add (intervalIntegrable_replayRisk_integrand p τ_prev x)
      (hcont_var_h.intervalIntegrable (μ := MeasureTheory.volume) 0 1),
    intervalIntegral.integral_mul_const, integral_three_sq, one_mul] at hmono_h
  exact hmono_h

/-- **Lemma D.2 (`lem_gain`, `lem:gain`, `sec_information.tex:155–184`)**:
    Master statement bundling all four assertions of Lemma D.2 on genuine `MState`, `HermitianMat`,
    `POVM` (pretty good measurement), `unitaryEvol`, and von Neumann entropy `Sᵥₙ`:
    1. `V_j` and `Γ_j` are PSD quadratic forms with `V_j(x) ≤ E_χ[x²]`.
    2. Information-Rademacher bound (`eq:information-rademacher`) with explicit constant `4 e⁸`.
    3. Entropy-prediction bounds (`eq:entropy-prediction` via `eq:bridge-integral`): Holevo bound
       `G_j ≤ (3 / π) I(χ : B_j)` and uniform-stop field bound `G_j ≤ 2 √3 |λ| √(E_j Γ_j(x))`.
    4. Target-update variance bound for unbiased Hermitian tests on the new replay. -/
theorem lem_gain :
    -- (1) PSD quadratic forms with V_j(x) ≤ E[x²]
    (∀ {k : ℕ} {d_prev dB : Type} [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
      (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev) (τ_B : SignVec k → MState dB),
      IsPSDQuadForm (replayRisk p τ_prev) ∧
      IsPSDQuadForm (replayGain p τ_prev τ_B) ∧
      (∀ x : SignVec k → ℝ, replayRisk p τ_prev x ≤ probExpect p (fun s => (x s) ^ 2))) ∧
    -- (2) Information-Rademacher bound (`eq:information-rademacher`)
    (∀ {k r : ℕ} {Ω : Type} [Fintype Ω] {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
      (pub : ProbDistribution Ω) (τ : Ω → ∀ j, SignVec k → MState (d j))
      (d_coeff : Ω → Fin k → ℝ) (Q : Ω → Matrix (ReplayReg d r) (ReplayReg d r) ℂ)
      (_hQ : ∀ ω, (Q ω)ᴴ = Q ω),
      let p := uniformSigns k
      let n : Ω → SignVec k → ℝ := fun ω s => ∑ a : Fin k, d_coeff ω a * signCoord a s
      (∑ ω : Ω, (pub ω : ℝ) * ∑ s : SignVec k, (p s : ℝ) * n ω s *
          ((replayPrefix (τ ω) r s).m * Q ω).trace.re) ^ 2 ≤
        (4 * Real.exp 8) *
          (∑ ω : Ω, (pub ω : ℝ) * ∑ s : SignVec k, (p s : ℝ) *
            ((replayPrefix (τ ω) r s).m * (Q ω * Q ω)).trace.re) *
          (∑ ω : Ω, (pub ω : ℝ) * ∑ j ∈ Finset.range r, replayGamma p (τ ω) j (n ω))) ∧
    -- (3a) Holevo bound (`eq:entropy-prediction`)
    (∀ {k : ℕ} {Ω d_prev dB : Type} [Fintype Ω] [Fintype d_prev] [DecidableEq d_prev]
      [Fintype dB] [DecidableEq dB]
      (pub : ProbDistribution Ω) (p : ProbDistribution (SignVec k))
      (τ_prev : Ω → SignVec k → MState d_prev) (τ_B : Ω → SignVec k → MState dB),
      ∑ ω : Ω, (pub ω : ℝ) * ∑ a : Fin k, replayGain p (τ_prev ω) (τ_B ω) (signCoord a) ≤
        (3 / Real.pi) * ∑ ω : Ω, (pub ω : ℝ) * holevoInfo p (τ_B ω)) ∧
    -- (3b) Uniform-stop field bound (`eq:bridge-integral`, `eq:entropy-prediction`)
    (∀ {k : ℕ} {Ω ι d_prev dB : Type} [Fintype Ω] [Fintype ι]
      [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
      (pub : ProbDistribution Ω) (p : ProbDistribution (SignVec k))
      (τ_prev : Ω → SignVec k → MState d_prev) (σ₀ : Ω → MState dB)
      (H₀ : Ω → HermitianMat dB ℂ) (lam : ℝ)
      (x : Ω → ι → SignVec k → ℝ) (T : Ω → ι → HermitianMat dB ℂ),
      let H_tot : Ω → SignVec k → HermitianMat dB ℂ :=
        fun ω s => H₀ ω + ∑ i : ι, (lam * x ω i s) • T ω i
      let τ_B : Ω → ℝ → SignVec k → MState dB := fun ω t s => evolveState (H_tot ω s) t (σ₀ ω)
      let E_j : ℝ := ∑ ω : Ω, (pub ω : ℝ) * ∫ t in (0 : ℝ)..1,
        ∑ i : ι, ∑ s : SignVec k, (p s : ℝ) * ((τ_B ω t s).m * ((T ω i).mat * (T ω i).mat)).trace.re
      let Γ_x : ℝ := ∑ ω : Ω, (pub ω : ℝ) * ∑ i : ι,
        ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (x ω i)
      let G_j : ℝ := ∑ ω : Ω, (pub ω : ℝ) * ∑ a : Fin k,
        ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (signCoord a)
      let BridgeI : ℝ := ∑ ω : Ω, (pub ω : ℝ) * ∫ t in (0 : ℝ)..1,
        ∫ h in (0 : ℝ)..1, h * condInfoJ p (fun s => recState k h s ⊗ᴹ τ_prev ω s) (τ_B ω t)
      (BridgeI ≤ Real.pi * |lam| * Real.sqrt (E_j * Γ_x / 3)) ∧
      (G_j ≤ 2 * Real.sqrt 3 * |lam| * Real.sqrt (E_j * Γ_x))) ∧
    -- (4) Target-update variance bound (discrete & uniform stops)
    ((∀ {k : ℕ} {T_stop d_prev dB : Type} [Fintype T_stop]
      [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
      (p : ProbDistribution (SignVec k)) (q : ProbDistribution T_stop)
      (τ_prev : SignVec k → MState d_prev) (τ_B : T_stop → SignVec k → MState dB)
      (U : T_stop → Matrix dB dB ℂ) (_hU : ∀ t, (U t)ᴴ = U t)
      (x y : SignVec k → ℝ)
      (_hunbiased : ∀ s : SignVec k, ∑ t : T_stop, (q t : ℝ) * ((τ_B t s).m * U t).trace.re = y s),
      ∑ t : T_stop, (q t : ℝ) * replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y s) ≤
        replayRisk p τ_prev x +
        ∑ t : T_stop, (q t : ℝ) * ∑ s : SignVec k, (p s : ℝ) *
          ((τ_B t s).m * ((U t - (y s : ℂ) • 1) * (U t - (y s : ℂ) • 1))).trace.re) ∧
     (∀ {k : ℕ} {d_prev dB : Type} [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
      (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev) (σ₀ : MState dB)
      (H_s : SignVec k → HermitianMat dB ℂ)
      (U : ℝ → Matrix dB dB ℂ) (_hU_herm : ∀ t, (U t)ᴴ = U t) (_hU_cont : Continuous U)
      (x y : SignVec k → ℝ)
      (_hunbiased : ∀ s : SignVec k, ∫ t in (0 : ℝ)..1, ((evolveState (H_s s) t σ₀).m * U t).trace.re = y s),
      let τ_B : ℝ → SignVec k → MState dB := fun t s => evolveState (H_s s) t σ₀
      ∫ t in (0 : ℝ)..1, replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y s) ≤
        replayRisk p τ_prev x +
        ∫ t in (0 : ℝ)..1, ∑ s : SignVec k, (p s : ℝ) *
          ((τ_B t s).m * ((U t - (y s : ℂ) • 1) * (U t - (y s : ℂ) • 1))).trace.re)) :=
  ⟨fun p τ_prev τ_B => lem_gain_quad_form p τ_prev τ_B,
   fun pub τ d_coeff Q hQ => lem_gain_information_rademacher pub τ d_coeff Q hQ,
   fun pub p τ_prev τ_B => lem_gain_holevo_bound pub p τ_prev τ_B,
   fun pub p τ_prev σ₀ H₀ lam x T => lem_gain_entropy_prediction pub p τ_prev σ₀ H₀ lam x T,
   ⟨fun p q τ_prev τ_B U hU x y hunbiased =>
      lem_gain_target_update_discrete p q τ_prev τ_B U hU x y hunbiased,
    fun p τ_prev σ₀ H_s U hU_herm hU_cont x y hunbiased =>
      lem_gain_target_update_uniform p τ_prev σ₀ H_s U hU_herm hU_cont x y hunbiased⟩⟩

end LemGainCore

end WUP.InfoGain
