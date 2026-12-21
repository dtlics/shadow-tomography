import WUP.Foundations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import QuantumInfo.Entropy.VonNeumann
import QuantumInfo.Entropy.SSA
import QuantumInfo.ForMathlib.HermitianMat.LogExp
import QuantumInfo.ForMathlib.HermitianMat.Sqrt

/-!
# Information Gain, Fresh-Input Reuse, Rotation Schedule & Lemma D.2 (`WUP.InfoGain`)

Formalization of Appendices C.1 and D.1–D.2 of *What Uncertainty Protects*
(independent of `WUP.WeakMeasurement`):

1. **Proposition C.1 (`prop_reuse`, `prop:reuse`)**: ideal fresh-input reuse obstruction
   `≥ 1 / (d + 1)` via backward `(d + 1)`-coloring and `d + 2` pairwise anticommuting Paulis.
2. **Affine-path unified bound (`affine_path_unified_bound`) & circular rotation schedule
   (`circular_rotation_schedule`)**: `eq:affine-path`, `eq:unified-bound`, `eq:rotation`,
   `w_j = ‖p_j‖_1 + ‖p_j‖^2 / 2`, `‖p_j‖^2 ≤ w_j / 32`, `‖p_j‖ ≤ w_j`, `∑ |a_{jk}| = O(s)`,
   and `eq:rotation-sums` with `L = 4r - 2g`.
3. **Uniform interval noise coupling (`uniform_interval_noise_coupling`)**: exact
   `Unif[-2, 2]` law of `Z = Y + (1 + μ Y) D' - μ`, discrete cell-midpoint rounding with
   positive-integer cell count `√N_{ji} / τ_j ∈ ℕ⁺`, and `L^2` remainder bound
   `√B_k ‖z_k‖_{L^2} ≲ √E_k` (`eq:reuse-decomp`, `eq:common-coupling`).
4. **N-spin sub-Gaussian MGF ODE (`n_spin_subgaussian_mgf`)**: `sec_estimator.tex:279–285`.
5. **Lemma D.2 (`lem_gain`, `lem:gain`)**: full matrix/entropy proof from
   `sec_information.tex:276–463` including `adjoint_pair_normal_eq` (`eq:prediction-normal`),
   `controlled_entropy_deriv` (`eq:controlled-entropy`), `two_kernels_pgm_identity`
   (`eq:two-kernels`), `record_h_derivative_immsse`, and all four assertions of `lem_gain`.
-/

noncomputable section

namespace WUP.InfoGain

open BigOperators Matrix Finset
open WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

/-! ## Section 1: Proposition C.1 (`prop_reuse`) — Ideal Fresh-Input Reuse Obstruction -/

section PropReuse

/-- Backward `(d + 1)`-coloring of a DAG where each earlier index `s` is used by
    at most `d` later indices `t > s`. -/
lemma exists_backward_coloring (T d : ℕ) (β : Fin T → Fin T → ℝ)
    (hdeg : ∀ s : Fin T, (Finset.univ.filter (fun t : Fin T => s < t ∧ β t s ≠ 0)).card ≤ d) :
    ∃ col : Fin T → Fin (d + 1), ∀ t s : Fin T, s < t → β t s ≠ 0 → col s ≠ col t := by
  have haux : ∀ k : ℕ, k ≤ T →
      ∃ col : Fin T → Fin (d + 1),
        ∀ t s : Fin T, T - k ≤ s.val → s < t → β t s ≠ 0 → col s ≠ col t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 0, ?_⟩
      intro t s hs _ _
      omega
    | succ k ih =>
      intro hk
      obtain ⟨col₀, hcol₀⟩ := ih (by omega)
      let s₀ : Fin T := ⟨T - (k + 1), by omega⟩
      let later : Finset (Fin T) := Finset.univ.filter (fun t : Fin T => s₀ < t ∧ β t s₀ ≠ 0)
      let used : Finset (Fin (d + 1)) := later.image col₀
      have hcard : used.card < Fintype.card (Fin (d + 1)) := by
        calc used.card
            ≤ later.card := Finset.card_image_le
          _ ≤ d := hdeg s₀
          _ < d + 1 := Nat.lt_succ_self d
          _ = Fintype.card (Fin (d + 1)) := by simp
      have hne : (Finset.univ \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin (d + 1))) ⊆ used :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ] at hle
        omega
      obtain ⟨c, hc⟩ := hne
      have hc_not : c ∉ used := (Finset.mem_sdiff.mp hc).2
      refine ⟨Function.update col₀ s₀ c, ?_⟩
      intro t s hs hst hβ
      have ht_ne : t ≠ s₀ := by
        intro hts
        subst hts
        have hlt : s.val < s₀.val := hst
        dsimp [s₀] at hlt
        omega
      rw [Function.update_of_ne ht_ne]
      by_cases hss : s = s₀
      · subst hss
        rw [Function.update_self]
        intro hceq
        apply hc_not
        rw [hceq]
        exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hst, hβ⟩, rfl⟩
      · rw [Function.update_of_ne hss]
        have hs_ge : T - k ≤ s.val := by
          have : s.val ≠ T - (k + 1) := fun h => hss (Fin.ext h)
          omega
        exact hcol₀ t s hs_ge hst hβ
  obtain ⟨col, hcol⟩ := haux T le_rfl
  exact ⟨col, fun t s hst hβ => hcol t s (by omega) hst hβ⟩

/-- For any Hermitian involution `H` (`H^2 = 1`), `exp(-i t H) = cos t • 1 - i sin t • H`. -/
theorem unitaryEvol_of_sq_one {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (hsq : H.mat * H.mat = 1) (t : ℝ) :
    unitaryEvol H t =
      (Real.cos t : ℂ) • (1 : Matrix d d ℂ) - (Complex.I * (Real.sin t : ℂ)) • H.mat := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix d d ℂ)
  let g : ℝ → Matrix d d ℂ := fun s =>
    (Real.cos s : ℂ) • (1 : Matrix d d ℂ) - (Complex.I * (Real.sin s : ℂ)) • H.mat
  let f : ℝ → Matrix d d ℂ := fun s => (unitaryEvol H s)ᴴ * g s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (((-Complex.I) • H.mat) * g s) s := by
    intro s
    have hcos : HasDerivAt (fun x : ℝ => (Real.cos x : ℂ)) (-(Real.sin s : ℂ)) s := by
      simpa using (Real.hasDerivAt_cos s).ofReal_comp
    have hsin : HasDerivAt (fun x : ℝ => (Real.sin x : ℂ)) (Real.cos s : ℂ) s := by
      simpa using (Real.hasDerivAt_sin s).ofReal_comp
    have h1 : HasDerivAt (fun x : ℝ => (Real.cos x : ℂ) • (1 : Matrix d d ℂ))
        ((-(Real.sin s : ℂ)) • (1 : Matrix d d ℂ)) s :=
      hcos.smul_const (1 : Matrix d d ℂ)
    have h2 : HasDerivAt (fun x : ℝ => (Complex.I * (Real.sin x : ℂ)) • H.mat)
        ((Complex.I * (Real.cos s : ℂ)) • H.mat) s :=
      (hsin.const_mul Complex.I).smul_const H.mat
    have hsub : HasDerivAt g
        ((-(Real.sin s : ℂ)) • (1 : Matrix d d ℂ) - (Complex.I * (Real.cos s : ℂ)) • H.mat) s :=
      h1.sub h2
    refine hsub.congr_deriv ?_
    simp only [g, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, hsq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -((Real.sin s : ℂ) * (1 : Matrix d d ℂ) i j) * Complex.I_mul_I
  have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have hu := hasDerivAt_unitaryEvol_conjTranspose H s
    have hmul : HasDerivAt f _ s := hu.mul (hg_deriv s)
    refine hmul.congr_deriv ?_
    simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.neg_mul,
      Matrix.mul_neg]
    abel
  have hf_const : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
      (fun s => (hf_deriv s).deriv) t 0
  have hf0 : f 0 = 1 := by simp [f, g]
  rw [hf0] at hf_const
  have hu : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H t)
  calc unitaryEvol H t
      = unitaryEvol H t * f t := by rw [hf_const, Matrix.mul_one]
    _ = (unitaryEvol H t * (unitaryEvol H t)ᴴ) * g t := by simp only [f, Matrix.mul_assoc]
    _ = g t := by rw [hu, Matrix.one_mul]

/-- Helper: `(1 ± P) / 2` is positive semidefinite for any Pauli string `P`. -/
lemma pauli_proj_nonneg {n : ℕ} (P : PauliString n) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (0 : HermitianMat (QubitVec n) ℂ) ≤
      (1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + s • pauliHerm P) := by
  rw [HermitianMat.zero_le_iff]
  set M : Matrix (QubitVec n) (QubitVec n) ℂ :=
    (1 / 2 : ℂ) • ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) + (s : ℂ) • pauliMat P)
  have hMH : Mᴴ = M := by
    simp only [M, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Complex.star_def, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
    rw [show (pauliMat P)ᴴ = pauliMat P from pauliMat_hermitian P]
  have hMsq : Mᴴ * M = ((1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + s • pauliHerm P)).mat := by
    rw [hMH]
    simp only [M, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
      smul_smul, pauliMat_sq_one]
    ext x y
    simp only [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one, pauliHerm_mat,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rcases hs with rfl | rfl <;> push_cast <;> ring
  rw [← hMsq]
  exact Matrix.posSemidef_conjTranspose_mul_self M

/-- Projective `±1`-valued `QuantumTest` measuring an `n`-qubit Pauli string `P`. -/
def pauliProjectiveTest {n : ℕ} (P : PauliString n) : QuantumTest (QubitVec n) where
  X := Bool
  instFintype := inferInstance
  instDecidableEq := inferInstance
  povm :=
    { mats := fun b =>
        (1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + (if b then (1 : ℝ) else -1) • pauliHerm P)
      nonneg := fun b => pauli_proj_nonneg P (if b then 1 else -1) (by cases b <;> simp)
      normalized := by
        ext x y
        simp only [Fintype.sum_bool, HermitianMat.mat_add, HermitianMat.mat_smul,
          HermitianMat.mat_one, pauliHerm_mat, ↓reduceIte, Bool.false_eq_true,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast
        ring }
  val := fun b => if b then 1 else -1

lemma pauliProjectiveTest_R {n : ℕ} (P : PauliString n) :
    (pauliProjectiveTest P).R = pauliHerm P := by
  unfold QuantumTest.R pauliProjectiveTest
  dsimp only
  rw [Fintype.sum_bool]
  ext x y
  simp only [↓reduceIte, Bool.false_eq_true, HermitianMat.mat_add,
    HermitianMat.mat_smul, HermitianMat.mat_one, pauliHerm_mat, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul]
  push_cast
  ring

lemma pauliProjectiveTest_D {n : ℕ} (P : PauliString n) :
    (pauliProjectiveTest P).D = (1 : HermitianMat (QubitVec n) ℂ) := by
  unfold QuantumTest.D pauliProjectiveTest
  dsimp only
  rw [Fintype.sum_bool]
  ext x y
  simp only [↓reduceIte, Bool.false_eq_true, HermitianMat.mat_add,
    HermitianMat.mat_smul, HermitianMat.mat_one, pauliHerm_mat, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul]
  push_cast
  ring

/-- Eigenstate `ρ = (I + P) / 2^n` of a non-identity `n`-qubit Pauli string `P`. -/
def pauliEigenState {n : ℕ} (P : PauliString n) (hP : P ≠ fun _ => .I) : MState (QubitVec n) where
  M := ((2 ^ n : ℝ)⁻¹) • ((1 : HermitianMat (QubitVec n) ℂ) + pauliHerm P)
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    set c : ℝ := Real.sqrt (((2 ^ n : ℝ)⁻¹) * 2)
    set M : Matrix (QubitVec n) (QubitVec n) ℂ :=
      ((c / 2 : ℝ) : ℂ) • ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) + pauliMat P)
    have hMH : Mᴴ = M := by
      simp only [M, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
      rw [show (pauliMat P)ᴴ = pauliMat P from pauliMat_hermitian P]
    have hc2 : c ^ 2 = ((2 ^ n : ℝ)⁻¹) * 2 := Real.sq_sqrt (by positivity)
    have hMsq : Mᴴ * M =
        (((2 ^ n : ℝ)⁻¹) • ((1 : HermitianMat (QubitVec n) ℂ) + pauliHerm P)).mat := by
      rw [hMH]
      simp only [M, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul,
        Matrix.mul_one, pauliMat_sq_one]
      ext x y
      simp only [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one, pauliHerm_mat,
        Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      have hc2_c : (c : ℂ) ^ 2 = (2⁻¹ : ℂ) ^ n * 2 := by
        have h : (c : ℂ) ^ 2 = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * 2 := by exact_mod_cast hc2
        simpa [inv_pow] using h
      push_cast
      rw [← inv_pow]
      linear_combination
        ((1 / 2 : ℂ) * (1 : Matrix (QubitVec n) (QubitVec n) ℂ) x y +
          (1 / 2 : ℂ) * pauliMat P x y) * hc2_c
    rw [← hMsq]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    simp only [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one, pauliHerm_mat,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, pauliMat_trace, hP, ↓reduceIte,
      add_zero, Fintype.card_fun, Fintype.card_fin, show Fintype.card Qubit = 2 from rfl,
      Complex.real_smul, RCLike.re_to_complex]
    rw [show ((2 ^ n : ℕ) : ℂ) = ((2 ^ n : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact inv_mul_cancel₀ (by positivity)

lemma pauliEigenState_exp_val_self {n : ℕ} (P : PauliString n) (hP : P ≠ fun _ => .I) :
    (pauliEigenState P hP).exp_val (pauliHerm P) = 1 := by
  change RCLike.re (((pauliEigenState P hP).M.mat * pauliMat P).trace) = 1
  simp only [pauliEigenState, HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one,
    pauliHerm_mat, Matrix.smul_mul, add_mul, Matrix.one_mul, pauliMat_sq_one, Matrix.trace_smul,
    Matrix.trace_add, pauliMat_trace, hP, ↓reduceIte, zero_add, Matrix.trace_one,
    Fintype.card_fun, Fintype.card_fin, show Fintype.card Qubit = 2 from rfl,
    Complex.real_smul, RCLike.re_to_complex]
  rw [show ((2 ^ n : ℕ) : ℂ) = ((2 ^ n : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact inv_mul_cancel₀ (by positivity)

lemma pauliMat_trace_mul_anticomm {n : ℕ} {P Q : PauliString n}
    (hanti : pauliSymplectic P Q = 1) :
    (pauliMat P * pauliMat Q).trace = 0 := by
  have h1 := pauliMat_anticomm_of_symplectic_one hanti
  have htr : (pauliMat P * pauliMat Q).trace = -(pauliMat P * pauliMat Q).trace := by
    calc (pauliMat P * pauliMat Q).trace
        = (-(pauliMat Q * pauliMat P)).trace := by rw [h1]
      _ = -(pauliMat Q * pauliMat P).trace := Matrix.trace_neg _
      _ = -(pauliMat P * pauliMat Q).trace := by rw [Matrix.trace_mul_comm]
  have h2 : (2 : ℂ) * (pauliMat P * pauliMat Q).trace = 0 := by
    linear_combination htr
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma pauliEigenState_exp_val_anticomm {n : ℕ} {P Q : PauliString n}
    (hP : P ≠ fun _ => .I) (hQ : Q ≠ fun _ => .I) (hanti : pauliSymplectic P Q = 1) :
    (pauliEigenState P hP).exp_val (pauliHerm Q) = 0 := by
  change RCLike.re (((pauliEigenState P hP).M.mat * pauliMat Q).trace) = 0
  simp only [pauliEigenState, HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one,
    pauliHerm_mat, Matrix.smul_mul, add_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add,
    pauliMat_trace, hQ, ↓reduceIte, zero_add, pauliMat_trace_mul_anticomm hanti, smul_zero, map_zero]

lemma majoranaPauli_ne_id {n : ℕ} (k : Fin (2 * n)) :
    majoranaPauli n k ≠ fun _ => .I := by
  intro h
  have hj : k.val / 2 < n := by omega
  have hk := congrFun h ⟨k.val / 2, hj⟩
  unfold majoranaPauli at hk
  dsimp at hk
  simp only [lt_irrefl, ↓reduceIte] at hk
  split_ifs at hk

/-- **Proposition C.1 (`prop:reuse`, `sec_estimator.tex:8–29`)**:
    In the ideal fresh loss-preservation model, for any fixed scalar linear prediction rules
    `c_t = α_t b + ∑_{s < t} β_{t, s} m_s` in which each earlier mean vector enters at most `d`
    later predictions, there exist `d + 1` Pauli projective tests on `n = d + 1` qubits, an
    initial state `ρ₀ = (I + P₀) / 2^n` with `V_0 - v = 1`, and unitary moves `U_t = exp(π P_{c_t} P₀ / 4)`
    producing output states `ρ_t = U_t ρ₀ U_t†` that preserve each chosen loss `ℓ(c_t)` exactly
    (in fact `U_t` commutes with `Q(c_t)`), such that every convex average of the output means
    has squared drift at least `1 / (d + 1)`. -/
theorem prop_reuse (T d : ℕ) (α : Fin T → ℝ) (β : Fin T → Fin T → ℝ)
    (hcausal : ∀ t s : Fin T, ¬ s < t → β t s = 0)
    (hdeg : ∀ s : Fin T, (Finset.univ.filter (fun t : Fin T => s < t ∧ β t s ≠ 0)).card ≤ d) :
    let n := d + 1
    ∃ (tests : Fin (d + 1) → QuantumTest (QubitVec n))
      (ρ₀ : MState (QubitVec n))
      (U : Fin T → Matrix.unitaryGroup (QubitVec n) ℂ),
      let b : Fin (d + 1) → ℝ := fun i => (tests i).testMean ρ₀
      let ρ_out : Fin T → MState (QubitVec n) := fun t => ρ₀.uConj (U t)
      let m : Fin T → Fin (d + 1) → ℝ := fun t i => (tests i).testMean (ρ_out t)
      let pred : Fin T → Fin (d + 1) → ℝ :=
        fun t i => α t * b i + ∑ s : Fin T, β t s * m s i
      totalVar tests ρ₀ - minVariance tests = 1 ∧
      (∀ t : Fin T,
        (U t : Matrix (QubitVec n) (QubitVec n) ℂ) * (lossOp tests (pred t)).mat =
          (lossOp tests (pred t)).mat * (U t : Matrix (QubitVec n) (QubitVec n) ℂ) ∧
        lossVal tests (ρ_out t) (pred t) = lossVal tests ρ₀ (pred t)) ∧
      (∀ w : Fin T → ℝ, (∀ t, 0 ≤ w t) → (∑ t : Fin T, w t = 1) →
        1 / ((d + 1 : ℕ) : ℝ) ≤
          ∑ i : Fin (d + 1), ((∑ t : Fin T, w t * m t i) - b i) ^ 2) := by
  intro n
  let P : Fin (d + 2) → PauliString n :=
    fun k => majoranaPauli n ⟨k.val, by omega⟩
  have hP_ne_I : ∀ k : Fin (d + 2), P k ≠ fun _ => .I :=
    fun k => majoranaPauli_ne_id ⟨k.val, by omega⟩
  have hP_anti : ∀ k l : Fin (d + 2), k ≠ l → pauliSymplectic (P k) (P l) = 1 := by
    intro k l hkl
    apply majoranaPauli_symplectic_of_ne
    intro h
    apply hkl
    exact Fin.ext (by simpa using congrArg Fin.val h)
  let tests : Fin (d + 1) → QuantumTest (QubitVec n) :=
    fun i => pauliProjectiveTest (P i.succ)
  let ρ₀ : MState (QubitVec n) := pauliEigenState (P 0) (hP_ne_I 0)
  obtain ⟨col, hcol⟩ := exists_backward_coloring T d β hdeg
  have hH_herm : ∀ i : Fin (d + 1),
      (Complex.I • (pauliMat (P i.succ) * pauliMat (P 0))).IsHermitian := by
    intro i
    have hanti := pauliMat_anticomm_of_symplectic_one (hP_anti i.succ 0 (Fin.succ_ne_zero i))
    change (Complex.I • (pauliMat (P i.succ) * pauliMat (P 0)))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      show (pauliMat (P 0))ᴴ = pauliMat (P 0) from pauliMat_hermitian _,
      show (pauliMat (P i.succ))ᴴ = pauliMat (P i.succ) from pauliMat_hermitian _,
      Complex.star_def, Complex.conj_I]
    have hcomm : pauliMat (P 0) * pauliMat (P i.succ) = -(pauliMat (P i.succ) * pauliMat (P 0)) := by
      rw [hanti, neg_neg]
    rw [hcomm, smul_neg, neg_smul, neg_neg]
  let Hgen : Fin (d + 1) → HermitianMat (QubitVec n) ℂ :=
    fun i => ⟨Complex.I • (pauliMat (P i.succ) * pauliMat (P 0)), hH_herm i⟩
  have hH_sq : ∀ i : Fin (d + 1), (Hgen i).mat * (Hgen i).mat = 1 := by
    intro i
    have hanti := pauliMat_anticomm_of_symplectic_one (hP_anti 0 i.succ (Fin.succ_ne_zero i).symm)
    change (Complex.I • (pauliMat (P i.succ) * pauliMat (P 0))) *
        (Complex.I • (pauliMat (P i.succ) * pauliMat (P 0))) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
    calc (-1 : ℂ) • (pauliMat (P i.succ) * pauliMat (P 0) * (pauliMat (P i.succ) * pauliMat (P 0)))
        = (-1 : ℂ) • (pauliMat (P i.succ) * (pauliMat (P 0) * pauliMat (P i.succ)) * pauliMat (P 0)) := by
          simp only [Matrix.mul_assoc]
      _ = (-1 : ℂ) • (pauliMat (P i.succ) * (-(pauliMat (P i.succ) * pauliMat (P 0))) * pauliMat (P 0)) := by
          rw [hanti]
      _ = (pauliMat (P i.succ) * pauliMat (P i.succ)) * (pauliMat (P 0) * pauliMat (P 0)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_smul, one_smul, neg_neg,
            Matrix.mul_assoc]
      _ = 1 := by simp [pauliMat_sq_one]
  let Ucol : Fin (d + 1) → Matrix.unitaryGroup (QubitVec n) ℂ :=
    fun i => ⟨unitaryEvol (Hgen i) (Real.pi / 4), unitaryEvol_unitary (Hgen i) (Real.pi / 4)⟩
  have hUcol_eq : ∀ i : Fin (d + 1),
      (Ucol i : Matrix (QubitVec n) (QubitVec n) ℂ) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
          ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) + pauliMat (P i.succ) * pauliMat (P 0)) := by
    intro i
    change unitaryEvol (Hgen i) (Real.pi / 4) = _
    rw [unitaryEvol_of_sq_one (Hgen i) (hH_sq i) (Real.pi / 4),
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hHmat : (Hgen i).mat = Complex.I • (pauliMat (P i.succ) * pauliMat (P 0)) := rfl
    rw [hHmat]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -((Real.sqrt 2 / 2 : ℝ) : ℂ) *
      (pauliMat (P i.succ) * pauliMat (P 0)) x y * Complex.I_mul_I
  have hUcol_conj : ∀ i : Fin (d + 1),
      ρ₀.uConj (Ucol i) = pauliEigenState (P i.succ) (hP_ne_I i.succ) := by
    intro i
    apply MState.ext_m
    change (Ucol i : Matrix _ _ ℂ) * ρ₀.m * (Ucol i : Matrix _ _ ℂ)ᴴ =
      (pauliEigenState (P i.succ) (hP_ne_I i.succ)).m
    have hU := hUcol_eq i
    have hUH : (Ucol i : Matrix _ _ ℂ)ᴴ =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
          ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) - pauliMat (P i.succ) * pauliMat (P 0)) := by
      rw [hU, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Complex.star_def, Complex.conj_ofReal,
        show (pauliMat (P 0))ᴴ = pauliMat (P 0) from pauliMat_hermitian _,
        show (pauliMat (P i.succ))ᴴ = pauliMat (P i.succ) from pauliMat_hermitian _,
        pauliMat_anticomm_of_symplectic_one (hP_anti 0 i.succ (Fin.succ_ne_zero i).symm),
        sub_eq_add_neg]
    have hsq2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have hreal : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
        have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        linarith [show (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 by ring]
      rw [hreal]
      norm_num
    have hP0_rot :
        (Ucol i : Matrix _ _ ℂ) * pauliMat (P 0) * (Ucol i : Matrix _ _ ℂ)ᴴ =
          pauliMat (P i.succ) := by
      rw [hUH, hU]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2]
      have hmid :
          ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) + pauliMat (P i.succ) * pauliMat (P 0)) *
              pauliMat (P 0) *
            ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) - pauliMat (P i.succ) * pauliMat (P 0)) =
            (2 : ℂ) • pauliMat (P i.succ) := by
        have h1 :
            ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) + pauliMat (P i.succ) * pauliMat (P 0)) *
              pauliMat (P 0) = pauliMat (P 0) + pauliMat (P i.succ) := by
          rw [add_mul, Matrix.one_mul, Matrix.mul_assoc, pauliMat_sq_one, Matrix.mul_one]
        rw [h1, mul_sub, Matrix.mul_one, add_mul]
        have h2 : pauliMat (P 0) * (pauliMat (P i.succ) * pauliMat (P 0)) = -pauliMat (P i.succ) := by
          rw [← Matrix.mul_assoc,
            pauliMat_anticomm_of_symplectic_one (hP_anti 0 i.succ (Fin.succ_ne_zero i).symm),
            Matrix.neg_mul, Matrix.mul_assoc, pauliMat_sq_one, Matrix.mul_one]
        have h3 : pauliMat (P i.succ) * (pauliMat (P i.succ) * pauliMat (P 0)) = pauliMat (P 0) := by
          rw [← Matrix.mul_assoc, pauliMat_sq_one, Matrix.one_mul]
        rw [h2, h3, two_smul]
        abel
      rw [hmid, smul_smul]
      norm_num
    have h1_rot : (Ucol i).val * (1 : Matrix _ _ ℂ) * (Ucol i).valᴴ = 1 := by
      rw [Matrix.mul_one]
      exact (Matrix.mem_unitaryGroup_iff (A := (Ucol i).val)).mp (Ucol i).2
    simp only [ρ₀, pauliEigenState, MState.m, HermitianMat.mat_smul, HermitianMat.mat_add,
      HermitianMat.mat_one, pauliHerm_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, h1_rot, hP0_rot]
  have hUcol_comm : ∀ i j : Fin (d + 1), j ≠ i →
      (Ucol i : Matrix _ _ ℂ) * pauliMat (P j.succ) =
        pauliMat (P j.succ) * (Ucol i : Matrix _ _ ℂ) := by
    intro i j hji
    rw [hUcol_eq i]
    simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one]
    congr 2
    have h1 := pauliMat_anticomm_of_symplectic_one (hP_anti 0 j.succ (Fin.succ_ne_zero j).symm)
    have h2 := pauliMat_anticomm_of_symplectic_one
      (hP_anti i.succ j.succ (fun h => hji (Fin.succ_inj.mp h).symm))
    calc pauliMat (P i.succ) * pauliMat (P 0) * pauliMat (P j.succ)
        = pauliMat (P i.succ) * (pauliMat (P 0) * pauliMat (P j.succ)) := by rw [Matrix.mul_assoc]
      _ = pauliMat (P i.succ) * (-(pauliMat (P j.succ) * pauliMat (P 0))) := by rw [h1]
      _ = -((pauliMat (P i.succ) * pauliMat (P j.succ)) * pauliMat (P 0)) := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((-(pauliMat (P j.succ) * pauliMat (P i.succ))) * pauliMat (P 0)) := by rw [h2]
      _ = pauliMat (P j.succ) * (pauliMat (P i.succ) * pauliMat (P 0)) := by
          simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  refine ⟨tests, ρ₀, fun t => Ucol (col t), ?_⟩
  have hb : ∀ i : Fin (d + 1), (tests i).testMean ρ₀ = 0 := by
    intro i
    change ρ₀.exp_val (tests i).R = 0
    rw [show (tests i).R = pauliHerm (P i.succ) from pauliProjectiveTest_R (P i.succ)]
    exact pauliEigenState_exp_val_anticomm (hP_ne_I 0) (hP_ne_I i.succ)
      (hP_anti 0 i.succ (Fin.succ_ne_zero i).symm)
  have hm : ∀ t : Fin T, ∀ i : Fin (d + 1),
      (tests i).testMean (ρ₀.uConj (Ucol (col t))) = if col t = i then 1 else 0 := by
    intro t i
    rw [hUcol_conj (col t)]
    change (pauliEigenState (P (col t).succ) _).exp_val (tests i).R = _
    rw [show (tests i).R = pauliHerm (P i.succ) from pauliProjectiveTest_R (P i.succ)]
    by_cases hci : col t = i
    · subst hci
      simp [pauliEigenState_exp_val_self]
    · simp only [hci, ↓reduceIte]
      exact pauliEigenState_exp_val_anticomm (hP_ne_I (col t).succ) (hP_ne_I i.succ)
        (hP_anti (col t).succ i.succ (fun h => hci (Fin.succ_inj.mp h)))
  have hvar_formula : ∀ σ : MState (QubitVec n),
      totalVar tests σ = ((d + 1 : ℕ) : ℝ) - ∑ i : Fin (d + 1), (σ.exp_val (pauliHerm (P i.succ))) ^ 2 := by
    intro σ
    unfold totalVar QuantumTest.testVar QuantumTest.testMean
    simp_rw [show ∀ i, (tests i).D = (1 : HermitianMat (QubitVec n) ℂ) from
        fun i => pauliProjectiveTest_D (P i.succ),
      show ∀ i, (tests i).R = pauliHerm (P i.succ) from
        fun i => pauliProjectiveTest_R (P i.succ),
      MState.exp_val_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · have hV0 : totalVar tests ρ₀ = ((d + 1 : ℕ) : ℝ) := by
      rw [hvar_formula]
      have h0 : ∀ i : Fin (d + 1), ρ₀.exp_val (pauliHerm (P i.succ)) = 0 := by
        intro i
        have := hb i
        rwa [QuantumTest.testMean, show (tests i).R = pauliHerm (P i.succ) from
          pauliProjectiveTest_R (P i.succ)] at this
      simp [h0]
    have hv_ge : (d : ℝ) ≤ minVariance tests := by
      unfold minVariance
      refine le_csInf ⟨totalVar tests ρ₀, ρ₀, rfl⟩ ?_
      rintro _ ⟨σ, rfl⟩
      rw [hvar_formula]
      have hunc := (pauli_anticomm_uncertainty (fun i : Fin (d + 1) => P i.succ)
        (fun i j hij => hP_anti i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))).2 σ
      push_cast
      linarith
    have hv_le : minVariance tests ≤ (d : ℝ) := by
      let ρ₁ : MState (QubitVec n) := pauliEigenState (P (0 : Fin (d + 1)).succ) (hP_ne_I _)
      have hle := minVariance_le_totalVar tests ρ₁
      have hV1 : totalVar tests ρ₁ = (d : ℝ) := by
        rw [hvar_formula]
        have hsum : ∑ i : Fin (d + 1), (ρ₁.exp_val (pauliHerm (P i.succ))) ^ 2 = 1 := by
          rw [Finset.sum_eq_single (0 : Fin (d + 1))]
          · rw [pauliEigenState_exp_val_self]; norm_num
          · intro i _ hi
            rw [pauliEigenState_exp_val_anticomm (hP_ne_I _) (hP_ne_I _)
              (hP_anti _ _ (fun h => hi (Fin.succ_inj.mp h).symm))]
            norm_num
          · simp
        rw [hsum]
        push_cast
        ring
      linarith
    have hv : minVariance tests = (d : ℝ) := le_antisymm hv_le hv_ge
    rw [hV0, hv]
    push_cast
    ring
  · intro t
    have hpred_zero : α t * (tests (col t)).testMean ρ₀ +
        ∑ s : Fin T, β t s * (tests (col t)).testMean (ρ₀.uConj (Ucol (col s))) = 0 := by
      rw [hb (col t), mul_zero, zero_add]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hst : s < t
      · by_cases hβ : β t s = 0
        · simp [hβ]
        · have hne : col s ≠ col t := hcol t s hst hβ
          rw [hm s (col t), ite_eq_right_iff.mpr (fun h => (hne h).elim), mul_zero]
      · rw [hcausal t s hst, zero_mul]
    set c : Fin (d + 1) → ℝ := fun i =>
      α t * (tests i).testMean ρ₀ +
        ∑ s : Fin T, β t s * (tests i).testMean (ρ₀.uConj (Ucol (col s)))
    have hc_col : c (col t) = 0 := hpred_zero
    have hcomm : (Ucol (col t) : Matrix _ _ ℂ) * (lossOp tests c).mat =
        (lossOp tests c).mat * (Ucol (col t) : Matrix _ _ ℂ) := by
      unfold lossOp
      simp only [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul,
        show (tests j).D = (1 : HermitianMat (QubitVec n) ℂ) from pauliProjectiveTest_D (P j.succ),
        show (tests j).R = pauliHerm (P j.succ) from pauliProjectiveTest_R (P j.succ),
        HermitianMat.mat_one, pauliHerm_mat,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
      by_cases hj : j = col t
      · subst hj
        simp [hc_col]
      · rw [hUcol_comm (col t) j hj]
    refine ⟨hcomm, ?_⟩
    unfold lossVal
    change RCLike.re (((ρ₀.uConj (Ucol (col t))).m * (lossOp tests c).mat).trace) =
      RCLike.re ((ρ₀.m * (lossOp tests c).mat).trace)
    congr 1
    change ((Ucol (col t) : Matrix _ _ ℂ) * ρ₀.m * (Ucol (col t) : Matrix _ _ ℂ)ᴴ *
      (lossOp tests c).mat).trace = _
    have hUU : (Ucol (col t)).valᴴ * (Ucol (col t)).val = 1 :=
      (Matrix.mem_unitaryGroup_iff' (A := (Ucol (col t)).val)).mp (Ucol (col t)).2
    have hR : (Ucol (col t)).val * (Ucol (col t)).valᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff (A := (Ucol (col t)).val)).mp (Ucol (col t)).2
    have hcomm' : (Ucol (col t) : Matrix _ _ ℂ)ᴴ * (lossOp tests c).mat =
        (lossOp tests c).mat * (Ucol (col t) : Matrix _ _ ℂ)ᴴ := by
      calc (Ucol (col t) : Matrix _ _ ℂ)ᴴ * (lossOp tests c).mat
          = (Ucol (col t) : Matrix _ _ ℂ)ᴴ * (lossOp tests c).mat *
              ((Ucol (col t) : Matrix _ _ ℂ) * (Ucol (col t) : Matrix _ _ ℂ)ᴴ) := by
            rw [hR, Matrix.mul_one]
        _ = (Ucol (col t) : Matrix _ _ ℂ)ᴴ *
              ((lossOp tests c).mat * (Ucol (col t) : Matrix _ _ ℂ)) *
              (Ucol (col t) : Matrix _ _ ℂ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (lossOp tests c).mat * (Ucol (col t) : Matrix _ _ ℂ)ᴴ := by
            rw [← hcomm]
            simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    calc ((Ucol (col t) : Matrix _ _ ℂ) * ρ₀.m * (Ucol (col t) : Matrix _ _ ℂ)ᴴ *
            (lossOp tests c).mat).trace
        = ((Ucol (col t) : Matrix _ _ ℂ) * ρ₀.m *
            ((lossOp tests c).mat * (Ucol (col t) : Matrix _ _ ℂ)ᴴ)).trace := by
          rw [Matrix.mul_assoc, hcomm']
      _ = (((Ucol (col t) : Matrix _ _ ℂ) * (ρ₀.m * (lossOp tests c).mat)) *
            (Ucol (col t) : Matrix _ _ ℂ)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((Ucol (col t) : Matrix _ _ ℂ)ᴴ *
            ((Ucol (col t) : Matrix _ _ ℂ) * (ρ₀.m * (lossOp tests c).mat))).trace :=
          Matrix.trace_mul_comm _ _
      _ = (ρ₀.m * (lossOp tests c).mat).trace := by
          rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  · intro w _ hw_sum
    let avg : Fin (d + 1) → ℝ :=
      fun i => ∑ t : Fin T, w t * (tests i).testMean (ρ₀.uConj (Ucol (col t)))
    have havg_sum : ∑ i : Fin (d + 1), avg i = 1 := by
      simp only [avg, hm]
      rw [Finset.sum_comm]
      have hterm : ∀ t : Fin T, ∑ i : Fin (d + 1), w t * (if col t = i then (1 : ℝ) else 0) = w t := by
        intro t
        rw [Finset.sum_eq_single (col t)]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · simp
      simp_rw [hterm]
      exact hw_sum
    have hcs : (∑ i : Fin (d + 1), (1 : ℝ) * avg i) ^ 2 ≤
        (∑ _i : Fin (d + 1), (1 : ℝ) ^ 2) * (∑ i : Fin (d + 1), (avg i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) avg
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, havg_sum] at hcs
    have hsum_eq :
        ∑ i : Fin (d + 1), ((∑ t : Fin T, w t * (tests i).testMean (ρ₀.uConj (Ucol (col t)))) -
            (tests i).testMean ρ₀) ^ 2 = ∑ i : Fin (d + 1), (avg i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb i, sub_zero]
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hd_pos, hsum_eq]
    linarith

end PropReuse

/-! ## Section 2: Affine-Path Unified Bound & Circular Rotation Schedule (`sec_estimator.tex:37–137`) -/

section AffinePathAndRotation

/-- Frobenius norm squared of a row-by-test matrix `M : ιR → ι → ℝ`. -/
def frobSq {ιR ι : Type*} [Fintype ιR] [Fintype ι] (M : ιR → ι → ℝ) : ℝ :=
  ∑ q : ιR, ∑ i : ι, (M q i) ^ 2

/-- Euclidean norm squared of a row-weight vector `p : ιR → ℝ`. -/
def vecNormSq {ιR : Type*} [Fintype ιR] (p : ιR → ℝ) : ℝ :=
  ∑ q : ιR, (p q) ^ 2

/-- L1 norm of a row-weight vector `p : ιR → ℝ`. -/
def vecL1 {ιR : Type*} [Fintype ιR] (p : ιR → ℝ) : ℝ :=
  ∑ q : ιR, |p q|

/-- Inner product of two vectors on `ι`. -/
def vecDot {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, u i * v i

/-- Cumulative row-weight vector `P_j = ∑_{k ≤ j} p_k` (`eq:affine-path`). -/
def cumWeight {T : ℕ} {ιR : Type*} (p : Fin (T + 1) → ιR → ℝ) (j : Fin (T + 1)) : ιR → ℝ :=
  fun q => ∑ k ∈ Finset.univ.filter (· ≤ j), p k q

/-- Gram matrix `K_{jk} = p_jᵀ p_k` (`eq:affine-path`). -/
def pathGram {T : ℕ} {ιR : Type*} [Fintype ιR] (p : Fin (T + 1) → ιR → ℝ)
    (j k : Fin (T + 1)) : ℝ :=
  vecDot (p j) (p k)

/-- Step weight `w_j = -p_jᵀ P_{j-1}` for `j > 0` (`eq:affine-path`). -/
def pathWeight {T : ℕ} {ιR : Type*} [Fintype ιR] (p : Fin (T + 1) → ιR → ℝ)
    (j : Fin (T + 1)) : ℝ :=
  -(∑ q : ιR, p j q * ∑ k ∈ Finset.univ.filter (· < j), p k q)

/-- Prediction coefficient `a_{jk} = -K_{jk} / w_j` (`eq:affine-path`). -/
def pathCoeff {T : ℕ} {ιR : Type*} [Fintype ιR] (p : Fin (T + 1) → ιR → ℝ)
    (j k : Fin (T + 1)) : ℝ :=
  -(pathGram p j k) / pathWeight p j

/-- Affine prediction `ĉ_j = ∑_{k < j} a_{jk} y_k` (`eq:affine-path`). -/
def pathPred {T : ℕ} {ιR ι : Type*} [Fintype ιR] (p : Fin (T + 1) → ιR → ℝ)
    (y : Fin (T + 1) → ι → ℝ) (j : Fin (T + 1)) : ι → ℝ :=
  fun i => ∑ k ∈ Finset.univ.filter (· < j), pathCoeff p j k * y k i

/-- Accumulated weighted-drift matrix `F_j = ∑_{k ≤ j} p_k ⊗ f_k`. -/
def driftMatrix {T : ℕ} {ιR ι : Type*} (p : Fin (T + 1) → ιR → ℝ)
    (f : Fin (T + 1) → ι → ℝ) (j : Fin (T + 1)) : ιR → ι → ℝ :=
  fun q i => ∑ k ∈ Finset.univ.filter (· ≤ j), p k q * f k i

lemma pathCoeff_sum_eq_one {T : ℕ} {ιR : Type*} [Fintype ιR]
    (p : Fin (T + 1) → ιR → ℝ) (j : Fin (T + 1)) (hw : pathWeight p j ≠ 0) :
    ∑ k ∈ Finset.univ.filter (· < j), pathCoeff p j k = 1 := by
  unfold pathCoeff pathGram vecDot
  rw [← Finset.sum_div, Finset.sum_neg_distrib, div_eq_one_iff_eq hw]
  unfold pathWeight
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]

/-- **Affine-Path Unified Bound (`eq:affine-path`, `eq:unified-bound`, `sec_estimator.tex:52–67`)**:
    For any step `j > 0` with `w_j ≠ 0`, `f k = m k - b`, and
    `Δ_j = (V_σ + ‖m_j - ĉ_j‖^2) - (V_ω + ‖b - ĉ_j‖^2)`:
    `‖F_j‖^2 - ‖F_{j-1}‖^2 + (w_j - ‖p_j‖^2) ‖f_j‖^2 = w_j (V_ω - V_σ + Δ_j) - 2 ∑_{k < j} K_{jk} ⟨f_j, y_k - m_k⟩`. -/
theorem affine_path_unified_bound {T : ℕ} {ιR ι : Type*} [Fintype ιR] [Fintype ι]
    (p : Fin (T + 1) → ιR → ℝ)
    (b : ι → ℝ) (m y : Fin (T + 1) → ι → ℝ)
    (j : Fin (T + 1)) (hj : 0 < j.val) (hw : pathWeight p j ≠ 0)
    (V_ω V_σ : ℝ) :
    let jPrev : Fin (T + 1) := ⟨j.val - 1, by omega⟩
    let f : Fin (T + 1) → ι → ℝ := fun k i => m k i - b i
    let cHat : ι → ℝ := pathPred p y j
    let Δ_j : ℝ := (V_σ + ∑ i : ι, (m j i - cHat i) ^ 2) - (V_ω + ∑ i : ι, (b i - cHat i) ^ 2)
    frobSq (driftMatrix p f j) - frobSq (driftMatrix p f jPrev) +
        (pathWeight p j - vecNormSq (p j)) * vecNormSq (f j) =
      pathWeight p j * (V_ω - V_σ + Δ_j) -
        2 * ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * vecDot (f j) (fun i => y k i - m k i) := by
  intro jPrev f cHat Δ_j
  have hle_split : ∀ k : Fin (T + 1), k ≤ j ↔ k = j ∨ k ≤ jPrev := by
    intro k
    simp only [Fin.le_def, Fin.ext_iff, jPrev]
    omega
  have hlt_iff : ∀ k : Fin (T + 1), k < j ↔ k ≤ jPrev := by
    intro k
    simp only [Fin.lt_def, Fin.le_def, jPrev]
    omega
  have hfilter_eq : Finset.univ.filter (· < j) = Finset.univ.filter (· ≤ jPrev) := by
    ext k; simp [hlt_iff]
  have hF_step : ∀ q i, driftMatrix p f j q i = driftMatrix p f jPrev q i + p j q * f j i := by
    intro q i
    unfold driftMatrix
    have hset : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· ≤ jPrev)) := by
      ext k; simp [hle_split]
    have hnotmem : j ∉ Finset.univ.filter (· ≤ jPrev) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, jPrev]
      omega
    rw [hset, Finset.sum_insert hnotmem, add_comm]
  have hfrob_diff : frobSq (driftMatrix p f j) - frobSq (driftMatrix p f jPrev) =
      2 * (∑ q : ιR, ∑ i : ι, driftMatrix p f jPrev q i * (p j q * f j i)) +
        vecNormSq (p j) * vecNormSq (f j) := by
    unfold frobSq vecNormSq
    rw [← Finset.sum_sub_distrib]
    have hq : ∀ q : ιR,
        (∑ i : ι, (driftMatrix p f j q i) ^ 2) - (∑ i : ι, (driftMatrix p f jPrev q i) ^ 2) =
          2 * (∑ i : ι, driftMatrix p f jPrev q i * (p j q * f j i)) +
            (p j q) ^ 2 * ∑ i : ι, (f j i) ^ 2 := by
      intro q
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hF_step q i]
      ring
    simp_rw [hq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have ha_sum : ∑ k ∈ Finset.univ.filter (· < j), pathCoeff p j k = 1 :=
    pathCoeff_sum_eq_one p j hw
  have hwc : ∀ i : ι, pathWeight p j * (cHat i - b i) =
      -(∑ k ∈ Finset.univ.filter (· < j), pathGram p j k * (y k i - m k i)) -
        ∑ q : ιR, p j q * driftMatrix p f jPrev q i := by
    intro i
    have hc_sub : cHat i - b i = ∑ k ∈ Finset.univ.filter (· < j), pathCoeff p j k * (y k i - b i) := by
      unfold cHat pathPred
      have hb_eq : b i = (∑ k ∈ Finset.univ.filter (· < j), pathCoeff p j k) * b i := by
        rw [ha_sum, one_mul]
      conv_lhs => rhs; rw [hb_eq]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hc_sub, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.univ.filter (· < j),
        pathWeight p j * (pathCoeff p j k * (y k i - b i)) =
          -(pathGram p j k * (y k i - m k i)) - pathGram p j k * f k i := by
      intro k _
      unfold pathCoeff
      have hdiv : pathWeight p j * (-pathGram p j k / pathWeight p j) = -pathGram p j k := by
        field_simp [hw]
      calc pathWeight p j * (-pathGram p j k / pathWeight p j * (y k i - b i))
          = (pathWeight p j * (-pathGram p j k / pathWeight p j)) * (y k i - b i) := by ring
        _ = (-pathGram p j k) * (y k i - b i) := by rw [hdiv]
        _ = -(pathGram p j k * (y k i - m k i)) - pathGram p j k * (m k i - b i) := by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    unfold pathGram vecDot driftMatrix
    rw [hfilter_eq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => by ring
  have hDelta : pathWeight p j * (V_ω - V_σ + Δ_j) =
      pathWeight p j * vecNormSq (f j) -
        2 * ∑ i : ι, (pathWeight p j * (cHat i - b i)) * f j i := by
    have hV : V_ω - V_σ + Δ_j =
        ∑ i : ι, ((f j i) ^ 2 - 2 * (cHat i - b i) * f j i) := by
      dsimp only [Δ_j, f]
      have h1 : V_ω - V_σ + ((V_σ + ∑ i : ι, (m j i - cHat i) ^ 2) -
          (V_ω + ∑ i : ι, (b i - cHat i) ^ 2)) =
          ∑ i : ι, ((m j i - cHat i) ^ 2 - (b i - cHat i) ^ 2) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hV, Finset.mul_sum]
    unfold vecNormSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hfrob_diff, hDelta]
  simp_rw [hwc]
  have hsum_cross :
      ∑ i : ι, (-(∑ k ∈ Finset.univ.filter (· < j), pathGram p j k * (y k i - m k i)) -
          ∑ q : ιR, p j q * driftMatrix p f jPrev q i) * f j i =
        -(∑ k ∈ Finset.univ.filter (· < j),
            pathGram p j k * vecDot (f j) (fun i => y k i - m k i)) -
          ∑ q : ιR, ∑ i : ι, driftMatrix p f jPrev q i * (p j q * f j i) := by
    simp_rw [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold vecDot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_cross]
  ring

/-- Quantum-test corollary of `affine_path_unified_bound`, substituting
    `Δ_j = lossVal tests σ_j ĉ_j - lossVal tests ω ĉ_j` via `loss_bias_variance`. -/
theorem affine_path_unified_bound_quantum {d : Type} [Fintype d] [DecidableEq d]
    {T : ℕ} {ιR ι : Type*} [Fintype ιR] [Fintype ι]
    (tests : ι → QuantumTest d) (ω : MState d) (σ : Fin (T + 1) → MState d)
    (p : Fin (T + 1) → ιR → ℝ) (y : Fin (T + 1) → ι → ℝ)
    (j : Fin (T + 1)) (hj : 0 < j.val) (hw : pathWeight p j ≠ 0) :
    let b : ι → ℝ := fun i => (tests i).testMean ω
    let m : Fin (T + 1) → ι → ℝ := fun k i => (tests i).testMean (σ k)
    let jPrev : Fin (T + 1) := ⟨j.val - 1, by omega⟩
    let f : Fin (T + 1) → ι → ℝ := fun k i => m k i - b i
    let cHat : ι → ℝ := pathPred p y j
    let Δ_j : ℝ := lossVal tests (σ j) cHat - lossVal tests ω cHat
    frobSq (driftMatrix p f j) - frobSq (driftMatrix p f jPrev) +
        (pathWeight p j - vecNormSq (p j)) * vecNormSq (f j) =
      pathWeight p j * (totalVar tests ω - totalVar tests (σ j) + Δ_j) -
        2 * ∑ k ∈ Finset.univ.filter (· < j),
          pathGram p j k * vecDot (f j) (fun i => y k i - m k i) := by
  intro b m jPrev f cHat Δ_j
  have hΔ : Δ_j =
      (totalVar tests (σ j) + ∑ i : ι, (m j i - cHat i) ^ 2) -
        (totalVar tests ω + ∑ i : ι, (b i - cHat i) ^ 2) := by
    dsimp only [Δ_j, m, b]
    rw [loss_bias_variance tests (σ j) cHat, loss_bias_variance tests ω cHat]
  rw [hΔ]
  exact affine_path_unified_bound p b m y j hj hw (totalVar tests ω) (totalVar tests (σ j))

/-! ### Circular Rotation Schedule (`eq:rotation`, `eq:rotation-sums`, `sec_estimator.tex:83–136`) -/

/-- Steps per turn `s = 256 ⌈r / γ⌉`. -/
def rotStep (r : ℕ) (γ : ℝ) : ℕ :=
  256 * Nat.ceil ((r : ℝ) / γ)

/-- Turn radius parameter `R_q = 4r - 2q`. -/
def rotRadius (r q : ℕ) : ℝ :=
  (4 * r : ℝ) - 2 * (q : ℝ)

/-- Rational circle arc `v₁(R, t) = ((1 - t^2)(R - 1) - 2t) / (1 + t^2)`. -/
def arcV1 (R t : ℝ) : ℝ :=
  ((1 - t ^ 2) * (R - 1) - 2 * t) / (1 + t ^ 2)

/-- Rational circle arc `v₂(R, t) = (2t(R - 1) + (1 - t^2)) / (1 + t^2)`. -/
def arcV2 (R t : ℝ) : ℝ :=
  (2 * t * (R - 1) + (1 - t ^ 2)) / (1 + t ^ 2)

lemma arc_norm_sq (R t : ℝ) :
    (arcV1 R t) ^ 2 + (arcV2 R t) ^ 2 = (R - 1) ^ 2 + 1 := by
  unfold arcV1 arcV2
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

lemma arcV1_pos {R t : ℝ} (hR : 4 ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ (R - 2) / R) :
    0 < arcV1 R t := by
  unfold arcV1
  apply div_pos _ (by positivity)
  have hRpos : 0 < R := by linarith
  have hR2ne : R - 2 ≠ 0 := by linarith
  have hEnd : 0 < (1 - ((R - 2) / R) ^ 2) * (R - 1) - 2 * ((R - 2) / R) := by
    have heq : (1 - ((R - 2) / R) ^ 2) * (R - 1) - 2 * ((R - 2) / R) =
        (2 * R ^ 2 - 4 * R + 4) / R ^ 2 := by
      field_simp [hRpos.ne']; ring
    rw [heq]
    apply div_pos _ (by positivity)
    nlinarith
  have hR2pos : 0 < (R - 2) / R := div_pos (by linarith) hRpos
  set lam := t / ((R - 2) / R)
  have hdiff : ((1 - t ^ 2) * (R - 1) - 2 * t) -
      ((1 - lam) * (R - 1) +
        lam * ((1 - ((R - 2) / R) ^ 2) * (R - 1) - 2 * ((R - 2) / R))) =
      (R - 1) * t * ((R - 2) / R - t) := by
    dsimp [lam]
    field_simp [hRpos.ne', hR2ne]
    ring
  have hconv : 0 < (1 - lam) * (R - 1) +
      lam * ((1 - ((R - 2) / R) ^ 2) * (R - 1) - 2 * ((R - 2) / R)) := by
    have hlam0 : 0 ≤ lam := div_nonneg ht0 hR2pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hR2pos).mpr ht1
    by_cases h0 : t = 0
    · simp [lam, h0]; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
      have hlampos : 0 < lam := div_pos htpos hR2pos
      nlinarith [mul_pos hlampos hEnd]
  have hquad : 0 ≤ (R - 1) * t * ((R - 2) / R - t) := by
    have : 0 ≤ t * ((R - 2) / R - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
    nlinarith
  linarith

lemma arcV2_pos {R t : ℝ} (hR : 4 ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ (R - 2) / R) :
    0 < arcV2 R t := by
  unfold arcV2
  apply div_pos _ (by positivity)
  have hRpos : 0 < R := by linarith
  have ht_lt1 : t < 1 := lt_of_le_of_lt ht1 ((div_lt_one hRpos).mpr (by linarith))
  nlinarith

lemma arc_step_exact (R t₁ t₂ : ℝ) (h12 : 1 + t₁ * t₂ ≠ 0) :
    let δ := (t₂ - t₁) / (1 + t₁ * t₂)
    arcV1 R t₂ - arcV1 R t₁ = -(2 * δ / (1 + δ ^ 2)) * (δ * arcV1 R t₁ + arcV2 R t₁) ∧
    arcV2 R t₂ - arcV2 R t₁ = (2 * δ / (1 + δ ^ 2)) * (arcV1 R t₁ - δ * arcV2 R t₁) ∧
    (arcV1 R t₂ - arcV1 R t₁) ^ 2 + (arcV2 R t₂ - arcV2 R t₁) ^ 2 =
      (4 * δ ^ 2 / (1 + δ ^ 2)) * ((R - 1) ^ 2 + 1) := by
  intro δ
  have hd1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + t₂ ^ 2 ≠ 0 := by positivity
  have hdδ : 1 + δ ^ 2 ≠ 0 := by positivity
  have h1d2 : 1 + δ ^ 2 = (1 + t₁ ^ 2) * (1 + t₂ ^ 2) / (1 + t₁ * t₂) ^ 2 := by
    dsimp [δ]
    rw [div_pow, one_add_div (pow_ne_zero 2 h12)]
    congr 1; ring
  have h2d : 2 * δ / (1 + δ ^ 2) =
      2 * (t₂ - t₁) * (1 + t₁ * t₂) / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by
    rw [h1d2]; dsimp [δ]
    field_simp [h12, hd1, hd2]
  have h1 : arcV1 R t₂ - arcV1 R t₁ = -(2 * δ / (1 + δ ^ 2)) * (δ * arcV1 R t₁ + arcV2 R t₁) := by
    have hnum : δ * arcV1 R t₁ + arcV2 R t₁ =
        ((t₂ - t₁) * ((1 - t₁ ^ 2) * (R - 1) - 2 * t₁) +
          (1 + t₁ * t₂) * ((1 - t₁ ^ 2) + 2 * t₁ * (R - 1))) /
        ((1 + t₁ * t₂) * (1 + t₁ ^ 2)) := by
      dsimp only [δ]; unfold arcV1 arcV2
      rw [← mul_div_mul_comm, div_add_div _ _ (mul_ne_zero h12 hd1) hd1,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero h12 hd1) hd1) (mul_ne_zero h12 hd1)]
      ring
    rw [h2d, hnum]; unfold arcV1
    rw [div_sub_div _ _ hd2 hd1, neg_mul, ← mul_div_mul_comm, ← neg_div,
      div_eq_div_iff (mul_ne_zero hd2 hd1) (mul_ne_zero (mul_ne_zero hd1 hd2) (mul_ne_zero h12 hd1))]
    ring
  have h2 : arcV2 R t₂ - arcV2 R t₁ = (2 * δ / (1 + δ ^ 2)) * (arcV1 R t₁ - δ * arcV2 R t₁) := by
    have hnum : arcV1 R t₁ - δ * arcV2 R t₁ =
        ((1 + t₁ * t₂) * ((1 - t₁ ^ 2) * (R - 1) - 2 * t₁) -
          (t₂ - t₁) * ((1 - t₁ ^ 2) + 2 * t₁ * (R - 1))) /
        ((1 + t₁ * t₂) * (1 + t₁ ^ 2)) := by
      dsimp only [δ]; unfold arcV1 arcV2
      rw [← mul_div_mul_comm, div_sub_div _ _ hd1 (mul_ne_zero h12 hd1),
        div_eq_div_iff (mul_ne_zero hd1 (mul_ne_zero h12 hd1)) (mul_ne_zero h12 hd1)]
      ring
    rw [h2d, hnum]; unfold arcV2
    rw [div_sub_div _ _ hd2 hd1, ← mul_div_mul_comm,
      div_eq_div_iff (mul_ne_zero hd2 hd1) (mul_ne_zero (mul_ne_zero hd1 hd2) (mul_ne_zero h12 hd1))]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hnsq := arc_norm_sq R t₁
  have hstep : (-(2 * δ / (1 + δ ^ 2)) * (δ * arcV1 R t₁ + arcV2 R t₁)) ^ 2 +
      ((2 * δ / (1 + δ ^ 2)) * (arcV1 R t₁ - δ * arcV2 R t₁)) ^ 2 =
      (4 * δ ^ 2 / (1 + δ ^ 2)) * ((arcV1 R t₁) ^ 2 + (arcV2 R t₁) ^ 2) := by
    field_simp [hdδ]
    ring
  rw [hstep, hnsq]

lemma arc_step_signs {R t₁ t₂ : ℝ} (hR : 4 ≤ R) (ht0 : 0 ≤ t₁) (ht12 : t₁ < t₂)
    (ht2 : t₂ ≤ (R - 2) / R) :
    arcV1 R t₂ - arcV1 R t₁ < 0 ∧ 0 < arcV2 R t₂ - arcV2 R t₁ := by
  have hv1_deriv : ∀ t : ℝ, HasDerivAt (arcV1 R) (-(2 * arcV2 R t / (1 + t ^ 2))) t := by
    intro t
    unfold arcV1 arcV2
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun x : ℝ => (1 - x ^ 2) * (R - 1) - 2 * x)
        ((-2 * t) * (R - 1) - 2) t := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
        simpa [pow_one] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
      have hb := ha.mul_const (R - 1)
      have hc : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      exact hb.fun_sub hc
    have hden_d : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      simpa [pow_one] using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)
    refine (hnum.fun_div hden_d hden).congr_deriv ?_
    field_simp [hden]; ring
  have hv2_deriv : ∀ t : ℝ, HasDerivAt (arcV2 R) (2 * arcV1 R t / (1 + t ^ 2)) t := by
    intro t
    unfold arcV1 arcV2
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun x : ℝ => 2 * x * (R - 1) + (1 - x ^ 2))
        (2 * (R - 1) - 2 * t) t := by
      have ha : HasDerivAt (fun x : ℝ => 2 * x * (R - 1)) (2 * (R - 1)) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (R - 1)
      have hb : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
        simpa [pow_one] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
      simpa [sub_eq_add_neg] using ha.fun_add hb
    have hden_d : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      simpa [pow_one] using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)
    refine (hnum.fun_div hden_d hden).congr_deriv ?_
    field_simp [hden]; ring
  have hdiff_pos : 0 < t₂ - t₁ := sub_pos.mpr ht12
  have h1 : arcV1 R t₂ - arcV1 R t₁ < 0 := by
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (arcV1 R)
      (fun t => -(2 * arcV2 R t / (1 + t ^ 2))) ht12
      (fun t _ => (hv1_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => hv1_deriv t)
    have hc_pos : 0 < arcV2 R c := arcV2_pos hR (ht0.trans hc.1.le) (hc.2.le.trans ht2)
    have hneg : -(2 * arcV2 R c / (1 + c ^ 2)) < 0 := by rw [neg_lt_zero]; positivity
    have hmul : arcV1 R t₂ - arcV1 R t₁ = (-(2 * arcV2 R c / (1 + c ^ 2))) * (t₂ - t₁) := by
      rw [hmv, div_mul_cancel₀ _ hdiff_pos.ne']
    nlinarith
  have h2 : 0 < arcV2 R t₂ - arcV2 R t₁ := by
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (arcV2 R)
      (fun t => 2 * arcV1 R t / (1 + t ^ 2)) ht12
      (fun t _ => (hv2_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => hv2_deriv t)
    have hc_pos : 0 < arcV1 R c := arcV1_pos hR (ht0.trans hc.1.le) (hc.2.le.trans ht2)
    have hpos : 0 < 2 * arcV1 R c / (1 + c ^ 2) := by positivity
    have hmul : arcV2 R t₂ - arcV2 R t₁ = (2 * arcV1 R c / (1 + c ^ 2)) * (t₂ - t₁) := by
      rw [hmv, div_mul_cancel₀ _ hdiff_pos.ne']
    nlinarith
  exact ⟨h1, h2⟩

lemma arc_at_zero (R : ℝ) : arcV1 R 0 = R - 1 ∧ arcV2 R 0 = 1 := by
  simp [arcV1, arcV2]

lemma arc_at_end {R : ℝ} (hR : 4 ≤ R) :
    arcV1 R ((R - 2) / R) = 1 ∧ arcV2 R ((R - 2) / R) = R - 1 := by
  have hRne : R ≠ 0 := by linarith
  have hden : 1 + ((R - 2) / R) ^ 2 ≠ 0 := by positivity
  constructor
  · unfold arcV1
    rw [div_eq_iff hden]
    field_simp [hRne]; ring
  · unfold arcV2
    rw [div_eq_iff hden]
    field_simp [hRne]; ring

/-- Cumulative row-weight vector `P_j` of the circular rotation schedule (`eq:rotation`). -/
def rotP (r g : ℕ) (γ : ℝ) (j : Fin (g * rotStep r γ + 1)) : Fin (g + 1) → ℝ :=
  if j.val = 0 then
    fun coord => if coord.val = 0 then (4 * r : ℝ) else 0
  else
    let s := rotStep r γ
    let q := (j.val - 1) / s
    let step := (j.val - 1) % s + 1
    let R := rotRadius r q
    let t := ((R - 2) / R) * ((step : ℝ) / (s : ℝ))
    fun coord =>
      if coord.val < q then 2
      else if coord.val = q then 1 + arcV1 R t
      else if coord.val = q + 1 then -1 + arcV2 R t
      else 0

/-- Step vector `p_j = P_j - P_{j-1}` (with `p_0 = P_0`) of the circular rotation schedule. -/
def rotp (r g : ℕ) (γ : ℝ) (j : Fin (g * rotStep r γ + 1)) : Fin (g + 1) → ℝ :=
  if hj : j.val = 0 then rotP r g γ j
  else fun coord => rotP r g γ j coord - rotP r g γ ⟨j.val - 1, by omega⟩ coord

lemma rotP_eq_cumWeight (r g : ℕ) (γ : ℝ) (j : Fin (g * rotStep r γ + 1)) :
    cumWeight (rotp r g γ) j = rotP r g γ j := by
  funext coord
  unfold cumWeight
  have haux : ∀ m (hm : m < g * rotStep r γ + 1),
      ∑ k ∈ Finset.univ.filter (· ≤ (⟨m, hm⟩ : Fin (g * rotStep r γ + 1))),
        rotp r g γ k coord = rotP r g γ ⟨m, hm⟩ coord := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hset : Finset.univ.filter (· ≤ (⟨0, hm⟩ : Fin (g * rotStep r γ + 1))) = {⟨0, hm⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]; omega
      rw [hset, Finset.sum_singleton]
      simp [rotp]
    | succ m ih =>
      intro hm
      let jCur : Fin (g * rotStep r γ + 1) := ⟨m + 1, hm⟩
      let jPrev : Fin (g * rotStep r γ + 1) := ⟨m, by omega⟩
      have hset : Finset.univ.filter (· ≤ jCur) = insert jCur (Finset.univ.filter (· ≤ jPrev)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff, jCur, jPrev]; omega
      have hnot : jCur ∉ Finset.univ.filter (· ≤ jPrev) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, jCur, jPrev]; omega
      rw [hset, Finset.sum_insert hnot, ih (by omega)]
      simp only [rotp, jCur, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      ring
  exact haux j.val j.isLt

lemma rotStep_bounds {r : ℕ} {γ : ℝ} (hr : 1 ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    0 < rotStep r γ ∧
      256 * ((r : ℝ) / γ) ≤ (rotStep r γ : ℝ) ∧
      (rotStep r γ : ℝ) ≤ 512 * ((r : ℝ) / γ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil_ge : (r : ℝ) / γ ≤ (Nat.ceil ((r : ℝ) / γ) : ℝ) := Nat.le_ceil _
  have hceil_lt : (Nat.ceil ((r : ℝ) / γ) : ℝ) < (r : ℝ) / γ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hr_pos.le hγ0.le)
  have hrγ_ge1 : (1 : ℝ) ≤ (r : ℝ) / γ := by
    rw [one_le_div hγ0]
    exact hγ1.trans (by exact_mod_cast hr)
  have hge : 256 * ((r : ℝ) / γ) ≤ (rotStep r γ : ℝ) := by
    unfold rotStep; push_cast; linarith
  have hle : (rotStep r γ : ℝ) ≤ 512 * ((r : ℝ) / γ) := by
    unfold rotStep; push_cast; linarith
  have hpos : 0 < rotStep r γ := by
    have : (0 : ℝ) < (rotStep r γ : ℝ) := lt_of_lt_of_le (by positivity) hge
    exact Nat.cast_pos.mp this
  exact ⟨hpos, hge, hle⟩

/-- Exact turn-aligned formula for `rotP` at `j = q * s + step` (including `step = 0`). -/
lemma rotP_turn_eval {r g : ℕ} {γ : ℝ} (_hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ)
    (q step : ℕ) (hq : q < g) (hstep : step ≤ rotStep r γ)
    (hj : q * rotStep r γ + step < g * rotStep r γ + 1) :
    let s := rotStep r γ
    let R := rotRadius r q
    let t := ((R - 2) / R) * ((step : ℝ) / (s : ℝ))
    ∀ coord : Fin (g + 1),
      rotP r g γ ⟨q * s + step, hj⟩ coord =
        if coord.val < q then 2
        else if coord.val = q then 1 + arcV1 R t
        else if coord.val = q + 1 then -1 + arcV2 R t
        else 0 := by
  intro s R t coord
  have hs_pos : 0 < s := by
    dsimp [s, rotStep]
    have hr : (0 : ℝ) < (r : ℝ) / γ := div_pos (Nat.cast_pos.mpr (by omega)) hγ0
    have hceil : 1 ≤ Nat.ceil ((r : ℝ) / γ) := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
    omega
  by_cases hst0 : step = 0
  · subst hst0
    have ht0 : t = 0 := by simp [t]
    rw [ht0, (arc_at_zero R).1, (arc_at_zero R).2]
    by_cases hq0 : q = 0
    · subst hq0
      have hR0 : R = 4 * (r : ℝ) := by simp [R, rotRadius]
      rw [hR0]
      simp only [rotP, zero_mul, add_zero, ↓reduceIte, Nat.not_lt_zero]
      by_cases hc0 : coord.val = 0
      · simp [hc0]
      · by_cases hc1 : coord.val = 1
        · simp [hc1]
        · simp [hc0, hc1]
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hmul_ne : q * s ≠ 0 := Nat.mul_ne_zero hq0 hs_pos.ne'
      have heq : q * s - 1 = s * (q - 1) + (s - 1) := by
        have hqs : q * s = s * (q - 1) + s := by
          cases q with
          | zero => contradiction
          | succ q' => simp only [Nat.add_sub_cancel, Nat.succ_mul, mul_comm]
        omega
      have hdiv : (q * s - 1) / s = q - 1 := by
        rw [heq, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (q * s - 1) % s + 1 = s := by
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have hRprev : 4 ≤ rotRadius r (q - 1) := by
        unfold rotRadius
        have h1 : ((q - 1 : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show q - 1 + 1 ≤ r by omega)
        have h2 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
        linarith
      have hRlink : rotRadius r (q - 1) - 2 = R := by
        unfold R rotRadius
        have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := (Nat.cast_sub hq1).trans (by simp)
        rw [hsub]; ring
      have hlhs : rotP r g γ ⟨q * s + 0, hj⟩ coord =
          if coord.val < (q * s - 1) / s then 2
          else if coord.val = (q * s - 1) / s then
            1 + arcV1 (rotRadius r ((q * s - 1) / s))
              ((rotRadius r ((q * s - 1) / s) - 2) / rotRadius r ((q * s - 1) / s) *
                ((((q * s - 1) % s + 1 : ℕ) : ℝ) / (s : ℝ)))
          else if coord.val = (q * s - 1) / s + 1 then
            -1 + arcV2 (rotRadius r ((q * s - 1) / s))
              ((rotRadius r ((q * s - 1) / s) - 2) / rotRadius r ((q * s - 1) / s) *
                ((((q * s - 1) % s + 1 : ℕ) : ℝ) / (s : ℝ)))
          else 0 := by
        unfold rotP
        simp only [add_zero, hmul_ne, ↓reduceIte]
        rfl
      rw [hlhs, hdiv, hmod, div_self (Nat.cast_ne_zero.mpr hs_pos.ne'), mul_one,
        (arc_at_end hRprev).1, (arc_at_end hRprev).2, Nat.sub_add_cancel hq1]
      by_cases hc1 : coord.val < q - 1
      · have hc2 : coord.val < q := by omega
        simp only [eq_true hc1, eq_true hc2, ↓reduceIte]
      · by_cases hc2 : coord.val = q - 1
        · have hc3 : coord.val < q := by omega
          simp only [eq_false hc1, eq_true hc2, eq_true hc3, ↓reduceIte]; norm_num
        · by_cases hc3 : coord.val = q
          · have hc4 : ¬ coord.val < q := by omega
            simp only [eq_false hc1, eq_false hc2, eq_true hc3, eq_false hc4, ↓reduceIte]
            linarith [hRlink]
          · have hc4 : ¬ coord.val < q := by omega
            by_cases hc5 : coord.val = q + 1
            · simp only [eq_false hc1, eq_false hc2, eq_false hc3, eq_false hc4, eq_true hc5, ↓reduceIte]
              norm_num
            · simp only [eq_false hc1, eq_false hc2, eq_false hc3, eq_false hc4, eq_false hc5, ↓reduceIte]
  · have hstep_pos : 1 ≤ step := Nat.pos_of_ne_zero hst0
    have hne0 : q * s + step ≠ 0 := by omega
    have heq : q * s + step - 1 = s * q + (step - 1) := by rw [mul_comm]; omega
    have hdiv : (q * s + step - 1) / s = q := by
      rw [heq, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (q * s + step - 1) % s + 1 = step := by
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    have hlhs : rotP r g γ ⟨q * s + step, hj⟩ coord =
        if coord.val < (q * s + step - 1) / s then 2
        else if coord.val = (q * s + step - 1) / s then
          1 + arcV1 (rotRadius r ((q * s + step - 1) / s))
            ((rotRadius r ((q * s + step - 1) / s) - 2) / rotRadius r ((q * s + step - 1) / s) *
              ((((q * s + step - 1) % s + 1 : ℕ) : ℝ) / (s : ℝ)))
        else if coord.val = (q * s + step - 1) / s + 1 then
          -1 + arcV2 (rotRadius r ((q * s + step - 1) / s))
            ((rotRadius r ((q * s + step - 1) / s) - 2) / rotRadius r ((q * s + step - 1) / s) *
              ((((q * s + step - 1) % s + 1 : ℕ) : ℝ) / (s : ℝ)))
        else 0 := by
      unfold rotP
      simp only [hne0, ↓reduceIte]
      rfl
    rw [hlhs, hdiv, hmod]

/-- Coordinate formula and increment signs for `rotp` at any `j > 0`. -/
lemma rotp_step_coords {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) :
    let s := rotStep r γ
    let q := (j.val - 1) / s
    let step := (j.val - 1) % s + 1
    let R := rotRadius r q
    let t₁ := ((R - 2) / R) * (((step - 1 : ℕ) : ℝ) / (s : ℝ))
    let t₂ := ((R - 2) / R) * ((step : ℝ) / (s : ℝ))
    q < g ∧ 1 ≤ step ∧ step ≤ s ∧ 4 ≤ R ∧ R ≤ 4 * (r : ℝ) ∧ 2 * (r : ℝ) + 2 ≤ R ∧
    (∀ coord : Fin (g + 1),
      rotp r g γ j coord =
        if coord.val = q then arcV1 R t₂ - arcV1 R t₁
        else if coord.val = q + 1 then arcV2 R t₂ - arcV2 R t₁
        else 0) ∧
    arcV1 R t₂ - arcV1 R t₁ < 0 ∧
    0 < arcV2 R t₂ - arcV2 R t₁ := by
  intro s q step R t₁ t₂
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs_pos_nat : 0 < s := (rotStep_bounds hr1 hγ0 hγ1).1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  have hj_le : j.val ≤ g * s := Nat.lt_succ_iff.mp j.isLt
  have hq_lt : q < g := (Nat.div_lt_iff_lt_mul hs_pos_nat).mpr (by omega)
  have hstep1 : 1 ≤ step := by dsimp [step]; omega
  have hstep_le : step ≤ s := by
    dsimp [step]; have := Nat.mod_lt (j.val - 1) hs_pos_nat; omega
  have hR_ge2r2 : 2 * (r : ℝ) + 2 ≤ R := by
    unfold R rotRadius
    have : (q : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show q + 1 ≤ r by omega)
    linarith
  have hR_ge4 : 4 ≤ R := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    linarith
  have hR_le4r : R ≤ 4 * (r : ℝ) := by
    unfold R rotRadius; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hdm : q * s + (j.val - 1) % s = j.val - 1 := by
    dsimp [q]; rw [mul_comm]; exact Nat.div_add_mod (j.val - 1) s
  have hj_eq : j.val = q * s + step := by dsimp [step]; omega
  have hjPrev_eq : j.val - 1 = q * s + (step - 1) := by dsimp [step]; omega
  have hPcur := rotP_turn_eval hg hgr hγ0 q step hq_lt hstep_le (hj_eq ▸ j.isLt)
  have hPprev := rotP_turn_eval hg hgr hγ0 q (step - 1) hq_lt (by omega)
    (hjPrev_eq ▸ (show j.val - 1 < g * s + 1 by omega))
  have hcoord : ∀ coord : Fin (g + 1),
      rotp r g γ j coord =
        if coord.val = q then arcV1 R t₂ - arcV1 R t₁
        else if coord.val = q + 1 then arcV2 R t₂ - arcV2 R t₁
        else 0 := by
    intro coord
    have hjne : j.val ≠ 0 := hj.ne'
    simp only [rotp, hjne, ↓reduceDIte]
    have h1 : rotP r g γ j coord = rotP r g γ ⟨q * s + step, hj_eq ▸ j.isLt⟩ coord := by
      congr 1; exact Fin.ext hj_eq
    have h2 : rotP r g γ ⟨j.val - 1, by omega⟩ coord =
        rotP r g γ ⟨q * s + (step - 1), hjPrev_eq ▸ (show j.val - 1 < g * s + 1 by omega)⟩ coord := by
      congr 1; exact Fin.ext hjPrev_eq
    rw [h1, h2, hPcur coord, hPprev coord]
    by_cases hc0 : coord.val < q
    · have hne1 : coord.val ≠ q := by omega
      have hne2 : coord.val ≠ q + 1 := by omega
      simp only [eq_true hc0, eq_false hne1, eq_false hne2, ↓reduceIte, sub_self]
    · by_cases hc1 : coord.val = q
      · simp only [eq_false hc0, eq_true hc1, ↓reduceIte, R, t₁, t₂, s]; ring
      · by_cases hc2 : coord.val = q + 1
        · simp only [eq_false hc0, eq_false hc1, eq_true hc2, ↓reduceIte, R, t₁, t₂, s]; ring
        · simp only [eq_false hc0, eq_false hc1, eq_false hc2, ↓reduceIte, sub_self]
  have ht0 : 0 ≤ t₁ := by
    dsimp [t₁]
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (Nat.cast_nonneg _) hs_pos.le)
  have ht12 : t₁ < t₂ := by
    dsimp [t₁, t₂]
    apply mul_lt_mul_of_pos_left _ (div_pos (by linarith) (by linarith))
    apply div_lt_div_of_pos_right _ hs_pos
    exact_mod_cast (show step - 1 < step by omega)
  have ht2 : t₂ ≤ (R - 2) / R := by
    dsimp [t₂]
    have hle1 : (step : ℝ) / (s : ℝ) ≤ 1 := (div_le_one hs_pos).mpr (by exact_mod_cast hstep_le)
    calc ((R - 2) / R) * ((step : ℝ) / (s : ℝ))
        ≤ ((R - 2) / R) * 1 := mul_le_mul_of_nonneg_left hle1 (div_nonneg (by linarith) (by linarith))
      _ = (R - 2) / R := mul_one _
  have hsigns := arc_step_signs hR_ge4 ht0 ht12 ht2
  exact ⟨hq_lt, hstep1, hstep_le, hR_ge4, hR_le4r, hR_ge2r2, hcoord, hsigns.1, hsigns.2⟩

/-- Per-step norm and weight bounds for the circular rotation schedule. -/
lemma rotp_step_geom {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) :
    let s := rotStep r γ
    let q := (j.val - 1) / s
    let R := rotRadius r q
    let p := rotp r g γ
    pathWeight p j = vecL1 (p j) + vecNormSq (p j) / 2 ∧
    (r : ℝ) / (2 * (s : ℝ)) ≤ Real.sqrt (vecNormSq (p j)) ∧
    Real.sqrt (vecNormSq (p j)) ≤ 2 * R / (s : ℝ) ∧
    Real.sqrt (vecNormSq (p j)) ≤ γ / 32 ∧
    γ / 1024 ≤ pathWeight p j ∧
    pathWeight p j ≤ γ / 16 ∧
    Real.sqrt (vecNormSq (p j)) ≤ pathWeight p j ∧
    vecNormSq (p j) ≤ pathWeight p j / 32 := by
  intro s q R p
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_bounds : 0 < s ∧ 256 * ((r : ℝ) / γ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 512 * ((r : ℝ) / γ) :=
    rotStep_bounds hr1 hγ0 hγ1
  obtain ⟨hs_pos_nat, hs_ge, hs_le⟩ := hs_bounds
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  let step := (j.val - 1) % s + 1
  let t₁ := ((R - 2) / R) * (((step - 1 : ℕ) : ℝ) / (s : ℝ))
  let t₂ := ((R - 2) / R) * ((step : ℝ) / (s : ℝ))
  have hcoords : q < g ∧ 1 ≤ step ∧ step ≤ s ∧ 4 ≤ R ∧ R ≤ 4 * (r : ℝ) ∧ 2 * (r : ℝ) + 2 ≤ R ∧
      (∀ coord : Fin (g + 1), p j coord =
        if coord.val = q then arcV1 R t₂ - arcV1 R t₁
        else if coord.val = q + 1 then arcV2 R t₂ - arcV2 R t₁
        else 0) ∧
      arcV1 R t₂ - arcV1 R t₁ < 0 ∧
      0 < arcV2 R t₂ - arcV2 R t₁ :=
    rotp_step_coords hg hgr hγ0 hγ1 j hj
  obtain ⟨hq_lt, hstep1, hstep_le, hR_ge4, hR_le4r, hR_ge2r2, hcoord, hneg1, hpos2⟩ := hcoords
  let cq : Fin (g + 1) := ⟨q, by omega⟩
  let cq1 : Fin (g + 1) := ⟨q + 1, by omega⟩
  have hcq_ne : cq ≠ cq1 := by intro h; have := congrArg Fin.val h; dsimp [cq, cq1] at this; omega
  have hsum2 : ∀ (F : Fin (g + 1) → ℝ), (∀ c : Fin (g + 1), c ≠ cq → c ≠ cq1 → F c = 0) →
      ∑ c : Fin (g + 1), F c = F cq + F cq1 := by
    intro F hF
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cq)]
    have hmem : cq1 ∈ Finset.univ.erase cq := Finset.mem_erase.mpr ⟨hcq_ne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hz : ∑ c ∈ (Finset.univ.erase cq).erase cq1, F c = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      exact hF c (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 (Finset.mem_erase.mp hc).1
    rw [hz, add_zero]
  have hpcq : p j cq = arcV1 R t₂ - arcV1 R t₁ := by
    have h := hcoord cq; simpa only [cq, ↓reduceIte] using h
  have hpcq1 : p j cq1 = arcV2 R t₂ - arcV2 R t₁ := by
    have h := hcoord cq1
    have hne : q + 1 ≠ q := by omega
    simpa only [cq1, hne, ↓reduceIte] using h
  have hp_other : ∀ c : Fin (g + 1), c ≠ cq → c ≠ cq1 → p j c = 0 := by
    intro c h1 h2
    have hv1 : c.val ≠ q := fun h => h1 (Fin.ext h)
    have hv2 : c.val ≠ q + 1 := fun h => h2 (Fin.ext h)
    have h := hcoord c
    simpa only [hv1, hv2, ↓reduceIte] using h
  have hnormSq : vecNormSq (p j) = (arcV1 R t₂ - arcV1 R t₁) ^ 2 + (arcV2 R t₂ - arcV2 R t₁) ^ 2 := by
    unfold vecNormSq
    rw [hsum2 _ (fun c h1 h2 => by simp [hp_other c h1 h2]), hpcq, hpcq1]
  have hl1 : vecL1 (p j) = -(arcV1 R t₂ - arcV1 R t₁) + (arcV2 R t₂ - arcV2 R t₁) := by
    unfold vecL1
    rw [hsum2 _ (fun c h1 h2 => by simp [hp_other c h1 h2]), hpcq, hpcq1,
      abs_of_neg hneg1, abs_of_pos hpos2]
  have hw_eq : pathWeight p j = vecL1 (p j) + vecNormSq (p j) / 2 := by
    unfold pathWeight
    have hj_lt : j.val < g * s + 1 := j.isLt
    have hjPrev_lt : j.val - 1 < g * s + 1 := by omega
    have hPprev_sum : ∀ c : Fin (g + 1),
        ∑ k ∈ Finset.univ.filter (· < j), p k c = rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ c := by
      intro c
      have hfilt : Finset.univ.filter (· < j) =
          Finset.univ.filter (· ≤ (⟨j.val - 1, hjPrev_lt⟩ : Fin (g * s + 1))) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]; omega
      rw [hfilt]
      exact congrFun (rotP_eq_cumWeight r g γ ⟨j.val - 1, hjPrev_lt⟩) c
    simp_rw [hPprev_sum]
    rw [hsum2 _ (fun c h1 h2 => by simp [hp_other c h1 h2])]
    have hdm : q * s + (j.val - 1) % s = j.val - 1 := by
      dsimp [q]; rw [mul_comm]; exact Nat.div_add_mod (j.val - 1) s
    have hjPrev_eq : j.val - 1 = q * s + (step - 1) := by dsimp [step]; omega
    have hPprev_eval := rotP_turn_eval hg hgr hγ0 q (step - 1) hq_lt (by omega)
      (hjPrev_eq ▸ hjPrev_lt)
    have hPq : rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ cq = 1 + arcV1 R t₁ := by
      have h1 : rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ cq =
          rotP r g γ ⟨q * s + (step - 1), hjPrev_eq ▸ hjPrev_lt⟩ cq := by
        congr 1; exact Fin.ext hjPrev_eq
      rw [h1]
      have hlt : ¬ q < q := lt_irrefl q
      have hev := hPprev_eval cq
      simpa only [cq, hlt, ↓reduceIte, R, t₁, s] using hev
    have hPq1 : rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ cq1 = -1 + arcV2 R t₁ := by
      have h1 : rotP r g γ ⟨j.val - 1, hjPrev_lt⟩ cq1 =
          rotP r g γ ⟨q * s + (step - 1), hjPrev_eq ▸ hjPrev_lt⟩ cq1 := by
        congr 1; exact Fin.ext hjPrev_eq
      rw [h1]
      have hlt : ¬ q + 1 < q := by omega
      have hne : q + 1 ≠ q := by omega
      have hev := hPprev_eval cq1
      simpa only [cq1, hlt, hne, ↓reduceIte, R, t₁, s] using hev
    rw [hpcq, hpcq1, hPq, hPq1, hl1, hnormSq]
    have hn1 := arc_norm_sq R t₁
    have hn2 := arc_norm_sq R t₂
    have hident : (arcV1 R t₂ - arcV1 R t₁) ^ 2 + (arcV2 R t₂ - arcV2 R t₁) ^ 2 =
        ((arcV1 R t₂) ^ 2 + (arcV2 R t₂) ^ 2) + ((arcV1 R t₁) ^ 2 + (arcV2 R t₁) ^ 2) -
          2 * (arcV1 R t₂ * arcV1 R t₁ + arcV2 R t₂ * arcV2 R t₁) := by ring
    linarith only [hn1, hn2, hident]
  have ht1_nn : 0 ≤ t₁ := by
    dsimp [t₁]; exact mul_nonneg (div_nonneg (by linarith only [hR_ge4]) (by linarith only [hR_ge4]))
      (div_nonneg (Nat.cast_nonneg _) hs_pos.le)
  have ht2_le1 : t₂ ≤ (R - 2) / R := by
    dsimp [t₂]
    have hle1 : (step : ℝ) / (s : ℝ) ≤ 1 := (div_le_one hs_pos).mpr (by exact_mod_cast hstep_le)
    calc ((R - 2) / R) * ((step : ℝ) / (s : ℝ))
        ≤ ((R - 2) / R) * 1 := mul_le_mul_of_nonneg_left hle1
            (div_nonneg (by linarith only [hR_ge4]) (by linarith only [hR_ge4]))
      _ = (R - 2) / R := mul_one _
  have ht2_lt1 : t₂ < 1 :=
    lt_of_le_of_lt ht2_le1 ((div_lt_one (by linarith only [hR_ge4])).mpr (by linarith only [hR_ge4]))
  have ht1_lt_t2 : t₁ < t₂ := by
    dsimp [t₁, t₂]
    apply mul_lt_mul_of_pos_left _ (div_pos (by linarith only [hR_ge4]) (by linarith only [hR_ge4]))
    apply div_lt_div_of_pos_right _ hs_pos
    exact_mod_cast (show step - 1 < step by omega)
  have ht_diff : t₂ - t₁ = ((R - 2) / R) / (s : ℝ) := by
    dsimp [t₁, t₂]
    have hcast : ((step - 1 : ℕ) : ℝ) = (step : ℝ) - 1 := by
      rw [Nat.cast_sub hstep1]; simp
    rw [hcast]; ring
  have h1t1t2_ge1 : 1 ≤ 1 + t₁ * t₂ := by nlinarith only [ht1_nn, ht1_lt_t2]
  have h1t1t2_le2 : 1 + t₁ * t₂ ≤ 2 := by nlinarith only [ht1_nn, ht1_lt_t2, ht2_lt1]
  set δ := (t₂ - t₁) / (1 + t₁ * t₂)
  have hnsq_eq : vecNormSq (p j) = (4 * δ ^ 2 / (1 + δ ^ 2)) * ((R - 1) ^ 2 + 1) := by
    rw [hnormSq]; exact (arc_step_exact R t₁ t₂ (by linarith only [h1t1t2_ge1])).2.2
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr ht1_lt_t2) (by linarith only [h1t1t2_ge1])
  have hδ_le : δ ≤ 1 / (s : ℝ) := by
    dsimp [δ]
    calc (t₂ - t₁) / (1 + t₁ * t₂)
        ≤ (t₂ - t₁) / 1 := div_le_div_of_nonneg_left (sub_pos.mpr ht1_lt_t2).le zero_lt_one h1t1t2_ge1
      _ = ((R - 2) / R) / (s : ℝ) := by rw [div_one, ht_diff]
      _ ≤ 1 / (s : ℝ) := div_le_div_of_nonneg_right
          ((div_le_one (by linarith only [hR_ge4])).mpr (by linarith only [hR_ge4])) hs_pos.le
  have hδ_ge : 1 / (4 * (s : ℝ)) ≤ δ := by
    dsimp [δ]
    have hR2R : (1 / 2 : ℝ) ≤ (R - 2) / R := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [hR_ge4])]; linarith only [hR_ge4]
    calc 1 / (4 * (s : ℝ))
        = ((1 / 2 : ℝ) / (s : ℝ)) / 2 := by ring
      _ ≤ (((R - 2) / R) / (s : ℝ)) / 2 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hR2R hs_pos.le) (by norm_num)
      _ = (t₂ - t₁) / 2 := by rw [ht_diff]
      _ ≤ (t₂ - t₁) / (1 + t₁ * t₂) :=
          div_le_div_of_nonneg_left (sub_pos.mpr ht1_lt_t2).le (by linarith only [h1t1t2_ge1]) h1t1t2_le2
  have hδ_le1 : δ ≤ 1 := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos_nat
    exact hδ_le.trans ((div_le_one hs_pos).mpr hs1)
  have hnorm_le_2Rs : Real.sqrt (vecNormSq (p j)) ≤ 2 * R / (s : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [hnsq_eq]
    have h1 : 4 * δ ^ 2 / (1 + δ ^ 2) ≤ 4 * (1 / (s : ℝ)) ^ 2 := by
      calc 4 * δ ^ 2 / (1 + δ ^ 2)
          ≤ 4 * δ ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one (by nlinarith only [sq_nonneg δ])
        _ = 4 * δ ^ 2 := div_one _
        _ ≤ 4 * (1 / (s : ℝ)) ^ 2 := by gcongr
    have h2 : (R - 1) ^ 2 + 1 ≤ R ^ 2 := by nlinarith only [hR_ge4]
    calc (4 * δ ^ 2 / (1 + δ ^ 2)) * ((R - 1) ^ 2 + 1)
        ≤ (4 * (1 / (s : ℝ)) ^ 2) * R ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 * R / (s : ℝ)) ^ 2 := by ring
  have hnorm_le_γ32 : Real.sqrt (vecNormSq (p j)) ≤ γ / 32 := by
    calc Real.sqrt (vecNormSq (p j))
        ≤ 2 * R / (s : ℝ) := hnorm_le_2Rs
      _ ≤ 2 * (4 * (r : ℝ)) / (256 * ((r : ℝ) / γ)) :=
          div_le_div₀ (by positivity) (by linarith only [hR_le4r]) (by positivity) hs_ge
      _ = γ / 32 := by field_simp [hr_pos.ne', hγ0.ne']; ring
  have hnn : 0 ≤ vecNormSq (p j) := by unfold vecNormSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm_ge : (r : ℝ) / (2 * (s : ℝ)) ≤ Real.sqrt (vecNormSq (p j)) := by
    rw [Real.le_sqrt (by positivity) hnn, hnsq_eq]
    have h1 : 2 * δ ^ 2 ≤ 4 * δ ^ 2 / (1 + δ ^ 2) := by
      have hδ2_le1 : δ ^ 2 ≤ 1 := by nlinarith only [hδ_pos, hδ_le1]
      rw [le_div_iff₀ (by positivity)]; nlinarith only [sq_nonneg δ, hδ2_le1]
    have h2 : (2 * (r : ℝ)) ^ 2 ≤ (R - 1) ^ 2 + 1 := by nlinarith only [hR_ge2r2, hr_pos]
    have hδ2 : (1 / (4 * (s : ℝ))) ^ 2 ≤ δ ^ 2 := by gcongr
    calc ((r : ℝ) / (2 * (s : ℝ))) ^ 2
        = 2 * (1 / (4 * (s : ℝ))) ^ 2 * (2 * (r : ℝ) ^ 2) := by ring
      _ ≤ 2 * δ ^ 2 * ((2 * (r : ℝ)) ^ 2) := by nlinarith only [hδ2, sq_nonneg (r : ℝ)]
      _ ≤ (4 * δ ^ 2 / (1 + δ ^ 2)) * ((R - 1) ^ 2 + 1) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  have hl1_nn : 0 ≤ vecL1 (p j) := by unfold vecL1; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnorm_le_l1 : Real.sqrt (vecNormSq (p j)) ≤ vecL1 (p j) := by
    rw [Real.sqrt_le_iff]
    refine ⟨hl1_nn, ?_⟩
    rw [hnormSq, hl1]; nlinarith only [hneg1, hpos2]
  have hnorm_le_w : Real.sqrt (vecNormSq (p j)) ≤ pathWeight p j := by linarith only [hw_eq, hnorm_le_l1, hnn]
  have hw_ge : γ / 1024 ≤ pathWeight p j := by
    calc γ / 1024
        = (r : ℝ) / (2 * (512 * ((r : ℝ) / γ))) := by field_simp [hr_pos.ne', hγ0.ne']; ring
      _ ≤ (r : ℝ) / (2 * (s : ℝ)) :=
          div_le_div_of_nonneg_left hr_pos.le (by positivity) (by linarith only [hs_le])
      _ ≤ Real.sqrt (vecNormSq (p j)) := hnorm_ge
      _ ≤ pathWeight p j := hnorm_le_w
  have hsq : vecNormSq (p j) = (Real.sqrt (vecNormSq (p j))) ^ 2 := (Real.sq_sqrt hnn).symm
  have hw_le : pathWeight p j ≤ γ / 16 := by
    have hnsq_le : vecNormSq (p j) ≤ (γ / 32) ^ 2 := by
      rw [hsq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_le_γ32 2
    have hl1_sq : (vecL1 (p j)) ^ 2 ≤ 2 * (γ / 32) ^ 2 := by
      have h1 : (vecL1 (p j)) ^ 2 ≤ 2 * vecNormSq (p j) := by
        rw [hl1, hnormSq]
        nlinarith only [sq_nonneg ((arcV1 R t₂ - arcV1 R t₁) + (arcV2 R t₂ - arcV2 R t₁))]
      linarith only [h1, hnsq_le]
    have hl1_le : vecL1 (p j) ≤ 3 / 2 * (γ / 32) := by nlinarith only [hl1_sq, hl1_nn, hγ0]
    have hγ2 : γ ^ 2 ≤ γ := by nlinarith only [hγ0, hγ1]
    nlinarith only [hw_eq, hl1_le, hnsq_le, hγ2, hγ0]
  have hnsq_le_w32 : vecNormSq (p j) ≤ pathWeight p j / 32 := by
    have hnorm_le_132 : Real.sqrt (vecNormSq (p j)) ≤ 1 / 32 := by linarith only [hnorm_le_γ32, hγ1]
    rw [hsq]
    nlinarith only [hnorm_le_132, hnorm_le_w, Real.sqrt_nonneg (vecNormSq (p j))]
  exact ⟨hw_eq, hnorm_ge, hnorm_le_2Rs, hnorm_le_γ32, hw_ge, hw_le, hnorm_le_w, hnsq_le_w32⟩

/-- `∑_{k < j} |a_{jk}| ≤ 2 s` for the circular rotation schedule. -/
lemma rotp_coeff_l1_bound {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) :
    ∑ k ∈ Finset.univ.filter (· < j), |pathCoeff (rotp r g γ) j k| ≤ 2 * (rotStep r γ : ℝ) := by
  let q := (j.val - 1) / rotStep r γ
  have hr1 : 1 ≤ r := le_trans hg hgr
  obtain ⟨hs_pos_nat, _, _⟩ := rotStep_bounds hr1 hγ0 hγ1
  obtain ⟨_, _, _, _, hw_ge, _, hnorm_le_w, _⟩ := rotp_step_geom hg hgr hγ0 hγ1 j hj
  have hw_pos : 0 < pathWeight (rotp r g γ) j := lt_of_lt_of_le (by positivity) hw_ge
  obtain ⟨_, _, _, _, _, _, hj_coord, hj_neg, hj_pos⟩ := rotp_step_coords hg hgr hγ0 hγ1 j hj
  have ha_sign : ∀ k ∈ Finset.univ.filter (· < j),
      (k.val ≤ q * rotStep r γ → 0 ≤ pathCoeff (rotp r g γ) j k) ∧
      (q * rotStep r γ < k.val → pathCoeff (rotp r g γ) j k ≤ 0 ∧ -pathCoeff (rotp r g γ) j k ≤ γ / 32) := by
    intro k hk
    have hkj : k.val < j.val := Fin.lt_def.mp (Finset.mem_filter.mp hk).2
    constructor
    · intro hkle
      unfold pathCoeff
      apply div_nonneg _ hw_pos.le
      rw [neg_nonneg]
      unfold pathGram vecDot
      by_cases hk0 : k.val = 0
      · have hp0 : ∀ c : Fin (g + 1), rotp r g γ k c = if c.val = 0 then (4 * r : ℝ) else 0 := by
          intro c; simp only [rotp, hk0, ↓reduceDIte, rotP, ↓reduceIte]
        simp_rw [hp0]
        rw [Finset.sum_eq_single (0 : Fin (g + 1))]
        · simp only [Fin.val_zero, ↓reduceIte]
          rw [hj_coord 0]
          by_cases hq0 : q = 0
          · have hq0' : (j.val - 1) / rotStep r γ = 0 := hq0
            have h0eq : (0 : ℕ) = (j.val - 1) / rotStep r γ := hq0'.symm
            simp only [Fin.val_zero, eq_true h0eq, ↓reduceIte]
            nlinarith only [hj_neg, Nat.cast_nonneg (α := ℝ) r]
          · have hne0 : (0 : ℕ) ≠ (j.val - 1) / rotStep r γ := Ne.symm hq0
            have hne1 : (0 : ℕ) ≠ (j.val - 1) / rotStep r γ + 1 := Nat.zero_ne_add_one _
            simp only [Fin.val_zero, eq_false hne0, eq_false hne1, ↓reduceIte, zero_mul, le_refl]
        · intro c _ hc; have hne : c.val ≠ 0 := fun h => hc (Fin.ext h); simp [hne]
        · simp
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        obtain ⟨_, _, _, _, _, _, hk_coord, hk_neg, hk_pos2⟩ :=
          rotp_step_coords hg hgr hγ0 hγ1 k hk_pos
        let qk := (k.val - 1) / rotStep r γ
        have hqk_lt : qk < q := (Nat.div_lt_iff_lt_mul hs_pos_nat).mpr (by omega)
        refine Finset.sum_nonpos fun c _ => ?_
        rw [hj_coord c, hk_coord c]
        by_cases hc1 : c.val = q
        · have hc1' : c.val = (j.val - 1) / rotStep r γ := hc1
          by_cases hqk1 : q = qk + 1
          · have hne : c.val ≠ (k.val - 1) / rotStep r γ := by dsimp [qk] at hqk_lt; omega
            have hqk1' : c.val = (k.val - 1) / rotStep r γ + 1 := by dsimp [qk] at hqk1; omega
            simp only [eq_true hc1', eq_false hne, eq_true hqk1', ↓reduceIte]
            nlinarith only [hj_neg, hk_pos2]
          · have hne1 : c.val ≠ (k.val - 1) / rotStep r γ := by dsimp [qk] at hqk_lt; omega
            have hne2 : c.val ≠ (k.val - 1) / rotStep r γ + 1 := by dsimp [qk] at hqk1; omega
            simp only [eq_true hc1', eq_false hne1, eq_false hne2, ↓reduceIte, mul_zero, le_refl]
        · have hc1' : c.val ≠ (j.val - 1) / rotStep r γ := hc1
          by_cases hc2 : c.val = q + 1
          · have hc2' : c.val = (j.val - 1) / rotStep r γ + 1 := hc2
            have hne1 : c.val ≠ (k.val - 1) / rotStep r γ := by dsimp [qk] at hqk_lt; omega
            have hne2 : c.val ≠ (k.val - 1) / rotStep r γ + 1 := by dsimp [qk] at hqk_lt; omega
            simp only [eq_false hc1', eq_true hc2', eq_false hne1, eq_false hne2, ↓reduceIte,
              mul_zero, le_refl]
          · have hc2' : c.val ≠ (j.val - 1) / rotStep r γ + 1 := hc2
            simp only [eq_false hc1', eq_false hc2', ↓reduceIte, zero_mul, le_refl]
    · intro hkgt
      have hk_pos : 0 < k.val := by omega
      obtain ⟨_, _, _, _, _, _, hk_coord, hk_neg, hk_pos2⟩ :=
        rotp_step_coords hg hgr hγ0 hγ1 k hk_pos
      have hdm : q * rotStep r γ + (j.val - 1) % rotStep r γ = j.val - 1 := by
        dsimp [q]; rw [mul_comm]; exact Nat.div_add_mod (j.val - 1) (rotStep r γ)
      have hj_le_qs : j.val ≤ (q + 1) * rotStep r γ := by
        have := Nat.mod_lt (j.val - 1) hs_pos_nat
        rw [Nat.succ_mul]; omega
      have hqk_eq : (k.val - 1) / rotStep r γ = (j.val - 1) / rotStep r γ := by
        have h1 : q ≤ (k.val - 1) / rotStep r γ := (Nat.le_div_iff_mul_le hs_pos_nat).mpr (by omega)
        have h2 : (k.val - 1) / rotStep r γ < q + 1 :=
          (Nat.div_lt_iff_lt_mul hs_pos_nat).mpr (by omega)
        dsimp [q] at h1 h2; omega
      have hK_nn : 0 ≤ pathGram (rotp r g γ) j k := by
        unfold pathGram vecDot
        refine Finset.sum_nonneg fun c _ => ?_
        rw [hj_coord c, hk_coord c, hqk_eq]
        by_cases hc1 : c.val = (j.val - 1) / rotStep r γ
        · simp only [eq_true hc1, ↓reduceIte]
          rw [hqk_eq] at hk_neg
          nlinarith only [hj_neg, hk_neg]
        · by_cases hc2 : c.val = (j.val - 1) / rotStep r γ + 1
          · simp only [eq_false hc1, eq_true hc2, ↓reduceIte]
            rw [hqk_eq] at hk_pos2
            nlinarith only [hj_pos, hk_pos2]
          · simp only [eq_false hc1, eq_false hc2, ↓reduceIte, mul_zero, le_refl]
      have hK_cs : pathGram (rotp r g γ) j k ≤
          Real.sqrt (vecNormSq (rotp r g γ j)) * Real.sqrt (vecNormSq (rotp r g γ k)) := by
        unfold pathGram vecDot
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (rotp r g γ j) (rotp r g γ k)
        have hnj : 0 ≤ vecNormSq (rotp r g γ j) := by
          unfold vecNormSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnk : 0 ≤ vecNormSq (rotp r g γ k) := by
          unfold vecNormSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsq : (∑ c : Fin (g + 1), rotp r g γ j c * rotp r g γ k c) ^ 2 ≤
            (Real.sqrt (vecNormSq (rotp r g γ j)) * Real.sqrt (vecNormSq (rotp r g γ k))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hnj, Real.sq_sqrt hnk]; exact hcs
        have hprod_nn : 0 ≤ Real.sqrt (vecNormSq (rotp r g γ j)) * Real.sqrt (vecNormSq (rotp r g γ k)) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith only [hsq, hprod_nn]
      have hk_norm_le : Real.sqrt (vecNormSq (rotp r g γ k)) ≤ γ / 32 :=
        (rotp_step_geom hg hgr hγ0 hγ1 k hk_pos).2.2.2.1
      unfold pathCoeff
      constructor
      · rw [neg_div, neg_nonpos]; exact div_nonneg hK_nn hw_pos.le
      · rw [neg_div, neg_neg, div_le_iff₀ hw_pos]
        calc pathGram (rotp r g γ) j k
            ≤ Real.sqrt (vecNormSq (rotp r g γ j)) * Real.sqrt (vecNormSq (rotp r g γ k)) := hK_cs
          _ ≤ pathWeight (rotp r g γ) j * (γ / 32) :=
              mul_le_mul hnorm_le_w hk_norm_le (Real.sqrt_nonneg _) hw_pos.le
          _ = γ / 32 * pathWeight (rotp r g γ) j := mul_comm _ _
  have ha_sum := pathCoeff_sum_eq_one (rotp r g γ) j hw_pos.ne'
  have hsplit : ∑ k ∈ Finset.univ.filter (· < j), |pathCoeff (rotp r g γ) j k| =
      (∑ k ∈ Finset.univ.filter (· < j), pathCoeff (rotp r g γ) j k) +
        2 * ∑ k ∈ (Finset.univ.filter (· < j)).filter (fun k => q * rotStep r γ < k.val),
          (-pathCoeff (rotp r g γ) j k) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· < j))
      (fun k : Fin (g * rotStep r γ + 1) => q * rotStep r γ < k.val)
      (fun k => |pathCoeff (rotp r g γ) j k|)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· < j))
      (fun k : Fin (g * rotStep r γ + 1) => q * rotStep r γ < k.val)
      (fun k => pathCoeff (rotp r g γ) j k)).symm
    have hA : ∑ k ∈ (Finset.univ.filter (· < j)).filter (fun k => q * rotStep r γ < k.val),
          |pathCoeff (rotp r g γ) j k| =
        ∑ k ∈ (Finset.univ.filter (· < j)).filter (fun k => q * rotStep r γ < k.val),
          (-pathCoeff (rotp r g γ) j k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hm := Finset.mem_filter.mp hk
      exact abs_of_nonpos ((ha_sign k hm.1).2 hm.2).1
    have hB : ∑ k ∈ (Finset.univ.filter (· < j)).filter (fun k => ¬ q * rotStep r γ < k.val),
          |pathCoeff (rotp r g γ) j k| =
        ∑ k ∈ (Finset.univ.filter (· < j)).filter (fun k => ¬ q * rotStep r γ < k.val),
          pathCoeff (rotp r g γ) j k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hm := Finset.mem_filter.mp hk
      exact abs_of_nonneg ((ha_sign k hm.1).1 (by omega))
    rw [h1, h2, hA, hB]
    simp only [Finset.sum_neg_distrib]
    ring
  rw [hsplit, ha_sum]
  have hcard_same : ((Finset.univ.filter (· < j)).filter (fun k => q * rotStep r γ < k.val)).card ≤
      rotStep r γ := by
    have hdm : q * rotStep r γ + (j.val - 1) % rotStep r γ = j.val - 1 := by
      dsimp [q]; rw [mul_comm]; exact Nat.div_add_mod (j.val - 1) (rotStep r γ)
    have hj_le_qs : j.val ≤ (q + 1) * rotStep r γ := by
      have := Nat.mod_lt (j.val - 1) hs_pos_nat
      rw [Nat.succ_mul]; omega
    let f : Fin (g * rotStep r γ + 1) → Fin (rotStep r γ) := fun k =>
      ⟨(k.val - (q * rotStep r γ + 1)) % rotStep r γ, Nat.mod_lt _ hs_pos_nat⟩
    have hinj : Set.InjOn f ↑((Finset.univ.filter (· < j)).filter (fun k => q * rotStep r γ < k.val)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk₁ hk₂
      have h1 : k₁.val - (q * rotStep r γ + 1) < rotStep r γ := by rw [Nat.succ_mul] at hj_le_qs; omega
      have h2 : k₂.val - (q * rotStep r γ + 1) < rotStep r γ := by rw [Nat.succ_mul] at hj_le_qs; omega
      have hv := congrArg Fin.val heq
      dsimp [f] at hv
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
      exact Fin.ext (by omega)
    calc ((Finset.univ.filter (· < j)).filter (fun k => q * rotStep r γ < k.val)).card
        = (((Finset.univ.filter (· < j)).filter (fun k => q * rotStep r γ < k.val)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin (rotStep r γ))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = rotStep r γ := by simp
  have hsum_le : ∑ k ∈ (Finset.univ.filter (· < j)).filter (fun k => q * rotStep r γ < k.val),
        (-pathCoeff (rotp r g γ) j k) ≤ (rotStep r γ : ℝ) * (γ / 32) := by
    calc ∑ k ∈ (Finset.univ.filter (· < j)).filter (fun k => q * rotStep r γ < k.val),
            (-pathCoeff (rotp r g γ) j k)
        ≤ ∑ _k ∈ (Finset.univ.filter (· < j)).filter (fun k => q * rotStep r γ < k.val), (γ / 32) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hm := Finset.mem_filter.mp hk
          exact ((ha_sign k hm.1).2 hm.2).2
      _ = (((Finset.univ.filter (· < j)).filter (fun k => q * rotStep r γ < k.val)).card : ℝ) * (γ / 32) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (rotStep r γ : ℝ) * (γ / 32) := by gcongr
  have hs1 : (1 : ℝ) ≤ (rotStep r γ : ℝ) := by exact_mod_cast hs_pos_nat
  nlinarith only [hsum_le, hs1, hγ0, hγ1]

/-- **Circular Rotation Schedule (`eq:rotation`, `eq:rotation-sums`, `sec_estimator.tex:83–136`)**:
    For integers `r ≥ g ≥ 1` and `0 < γ ≤ 1`, with `s = 256 ⌈r / γ⌉` and `T = g s`:
    1. Cumulative identity `P_j = ∑_{k ≤ j} p_k`.
    2. For every `j > 0` (turn `q = (j - 1) / s`, `R_q = 4r - 2q`):
       `w_j = ‖p_j‖_1 + ‖p_j‖^2 / 2`, `r / (2s) ≤ ‖p_j‖ ≤ 2 R_q / s ≤ γ / 32`,
       `γ / 1024 ≤ w_j ≤ γ / 16`, `‖p_j‖ ≤ w_j`, `‖p_j‖^2 ≤ w_j / 32`,
       and `∑_{k < j} |a_{jk}| ≤ 2 s`.
    3. Final row (`eq:rotation-sums`): `L = (P_T)_g = 4r - 2g ∈ [2r, 4r]`,
       `π_j = (p_j)_g / L ∈ [0, 4 / s]`, and `∑_{j > 0} π_j = 1`. -/
theorem circular_rotation_schedule (r g : ℕ) (γ : ℝ)
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let P := rotP r g γ
    let L := P ⟨T, Nat.lt_succ_self T⟩ ⟨g, Nat.lt_succ_self g⟩
    let π : Fin (T + 1) → ℝ := fun j => p j ⟨g, Nat.lt_succ_self g⟩ / L
    (∀ j, cumWeight p j = P j) ∧
    (∀ j : Fin (T + 1), 0 < j.val →
      let q := (j.val - 1) / s
      let R := rotRadius r q
      pathWeight p j = vecL1 (p j) + vecNormSq (p j) / 2 ∧
      (r : ℝ) / (2 * (s : ℝ)) ≤ Real.sqrt (vecNormSq (p j)) ∧
      Real.sqrt (vecNormSq (p j)) ≤ 2 * R / (s : ℝ) ∧
      Real.sqrt (vecNormSq (p j)) ≤ γ / 32 ∧
      γ / 1024 ≤ pathWeight p j ∧
      pathWeight p j ≤ γ / 16 ∧
      Real.sqrt (vecNormSq (p j)) ≤ pathWeight p j ∧
      vecNormSq (p j) ≤ pathWeight p j / 32 ∧
      ∑ k ∈ Finset.univ.filter (· < j), |pathCoeff p j k| ≤ 2 * (s : ℝ)) ∧
    (L = (4 * r : ℝ) - 2 * (g : ℝ) ∧
      (2 * r : ℝ) ≤ L ∧ L ≤ (4 * r : ℝ) ∧
      (∀ j : Fin (T + 1), 0 < j.val → 0 ≤ π j ∧ π j ≤ 4 / (s : ℝ)) ∧
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), π j = 1) := by
  intro s T p P L π
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hs_pos_nat, _, _⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  refine ⟨rotP_eq_cumWeight r g γ, ?_, ?_⟩
  · intro j hj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := rotp_step_geom hg hgr hγ0 hγ1 j hj
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, rotp_coeff_l1_bound hg hgr hγ0 hγ1 j hj⟩
  · have hT_eq : T = (g - 1) * s + s := by
      dsimp [T]
      cases g with
      | zero => omega
      | succ g' => simp [Nat.succ_mul]
    have hPT := rotP_turn_eval hg hgr hγ0 (g - 1) s (by omega) le_rfl (hT_eq ▸ Nat.lt_succ_self T)
    have hRg1 : 4 ≤ rotRadius r (g - 1) := by
      unfold rotRadius
      have h1 : ((g - 1 : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show g - 1 + 1 ≤ r by omega)
      have h2 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    have hL_eq : L = (4 * r : ℝ) - 2 * (g : ℝ) := by
      dsimp only [L, P]
      have h1 : rotP r g γ ⟨T, Nat.lt_succ_self T⟩ ⟨g, Nat.lt_succ_self g⟩ =
          rotP r g γ ⟨(g - 1) * s + s, hT_eq ▸ Nat.lt_succ_self T⟩ ⟨g, Nat.lt_succ_self g⟩ := by
        congr 1; exact Fin.ext hT_eq
      rw [h1, hPT ⟨g, Nat.lt_succ_self g⟩, div_self hs_pos.ne', mul_one, (arc_at_end hRg1).2]
      have hg1 : ¬ g < g - 1 := by omega
      have hg2 : ¬ g = g - 1 := by omega
      have hg3 : g = g - 1 + 1 := by omega
      simp only [eq_false hg1, eq_false hg2, eq_true hg3, ↓reduceIte]
      unfold rotRadius
      have hsub : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := (Nat.cast_sub hg).trans (by simp)
      rw [hsub]; ring
    have hL_ge : (2 * r : ℝ) ≤ L := by
      rw [hL_eq]
      have : (g : ℝ) ≤ (r : ℝ) := by exact_mod_cast hgr
      linarith
    have hL_le : L ≤ (4 * r : ℝ) := by
      rw [hL_eq]; linarith [Nat.cast_nonneg (α := ℝ) g]
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
    refine ⟨hL_eq, hL_ge, hL_le, ?_, ?_⟩
    · intro j hj
      obtain ⟨hq_lt, _, _, _, hR_le4r, _, hj_coord, _, hj_pos2⟩ :=
        rotp_step_coords hg hgr hγ0 hγ1 j hj
      have hnorm_le := (rotp_step_geom hg hgr hγ0 hγ1 j hj).2.2.1
      dsimp only [π]
      have hpg_nn : 0 ≤ p j ⟨g, Nat.lt_succ_self g⟩ := by
        dsimp only [p]
        rw [hj_coord ⟨g, Nat.lt_succ_self g⟩]
        have hne1 : g ≠ (j.val - 1) / rotStep r γ := by omega
        by_cases h2 : g = (j.val - 1) / rotStep r γ + 1
        · simp only [eq_false hne1, eq_true h2, ↓reduceIte]; exact hj_pos2.le
        · simp only [eq_false hne1, eq_false h2, ↓reduceIte, le_refl]
      refine ⟨div_nonneg hpg_nn hL_pos.le, ?_⟩
      have hpg_le_norm : p j ⟨g, Nat.lt_succ_self g⟩ ≤ Real.sqrt (vecNormSq (p j)) := by
        rw [Real.le_sqrt hpg_nn (by unfold vecNormSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Finset.single_le_sum (f := fun c : Fin (g + 1) => (p j c) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      calc p j ⟨g, Nat.lt_succ_self g⟩ / L
          ≤ Real.sqrt (vecNormSq (p j)) / L := div_le_div_of_nonneg_right hpg_le_norm hL_pos.le
        _ ≤ (2 * rotRadius r ((j.val - 1) / s) / (s : ℝ)) / (2 * (r : ℝ)) :=
            div_le_div₀ (by positivity) hnorm_le (by positivity) hL_ge
        _ ≤ (2 * (4 * (r : ℝ)) / (s : ℝ)) / (2 * (r : ℝ)) := by gcongr
        _ = 4 / (s : ℝ) := by field_simp [hr_pos.ne', hs_pos.ne']
    · dsimp only [π]
      rw [← Finset.sum_div, div_eq_one_iff_eq hL_pos.ne']
      have hfull : ∑ j : Fin (T + 1), p j ⟨g, Nat.lt_succ_self g⟩ = L := by
        have h1 := congrFun (rotP_eq_cumWeight r g γ ⟨T, Nat.lt_succ_self T⟩) ⟨g, Nat.lt_succ_self g⟩
        unfold cumWeight at h1
        have hall : Finset.univ.filter (· ≤ (⟨T, Nat.lt_succ_self T⟩ : Fin (T + 1))) = Finset.univ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
          exact Nat.lt_succ_iff.mp k.isLt
        rw [hall] at h1
        exact h1
      have h0 : p 0 ⟨g, Nat.lt_succ_self g⟩ = 0 := by
        simp only [p, rotp, Fin.val_zero, ↓reduceDIte, rotP, ↓reduceIte]
        have hg0 : g ≠ 0 := by omega
        simp [hg0]
      have hsplit : Finset.univ = insert (0 : Fin (T + 1))
          (Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff, Fin.val_zero]
        exact Nat.eq_zero_or_pos j.val
      have hnot0 : (0 : Fin (T + 1)) ∉ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val) := by
        simp
      rw [hsplit, Finset.sum_insert hnot0, h0, zero_add] at hfull
      exact hfull

end AffinePathAndRotation

/-! ## Section 3: Uniform Interval Noise Coupling (`eq:reuse-decomp`, `eq:common-coupling`) -/

section UniformIntervalCoupling

/-- Coupled variable `Z = Y + (1 + μ Y) D' - μ` (`sec_information.tex:34`). -/
def couplingZ (μ y d' : ℝ) : ℝ :=
  y + (1 + μ * y) * d' - μ

/-- Exact algebraic discrepancy identity (`eq:common-coupling`, `sec_information.tex:50`):
    `Y + D'_τ - Z = μ - μ Y D' + (D'_τ - D')`. -/
theorem coupling_discrepancy_identity (μ y d' d'τ : ℝ) :
    y + d'τ - couplingZ μ y d' = μ - μ * y * d' + (d'τ - d') := by
  unfold couplingZ
  ring

/-- Exact `Unif[-2, 2]` law of `Z = Y + (1 + μ Y) D' - μ` (`sec_information.tex:33–35`):
    when `Y ∈ {-1, +1}` has mean `μ ∈ [-1, 1]` (so `Pr(Y = ±1) = (1 ± μ) / 2`) and
    `D' ~ Unif[-1, 1]` is independent of `Y`, the expectation of any interval-integrable
    test function `φ` on `[-2, 2]` equals the uniform integral `(1/4) ∫_{-2}^2 φ(z) dz`. -/
theorem uniform_interval_coupling_law {μ : ℝ} (hμ0 : -1 ≤ μ) (hμ1 : μ ≤ 1)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ MeasureTheory.volume (-2) 2) :
    ((1 + μ) / 2) * ((1 / 2) * ∫ x in (-1 : ℝ)..1, φ (couplingZ μ 1 x)) +
      ((1 - μ) / 2) * ((1 / 2) * ∫ x in (-1 : ℝ)..1, φ (couplingZ μ (-1) x)) =
    (1 / 4) * ∫ z in (-2 : ℝ)..2, φ z := by
  have hpos_term :
      ((1 + μ) / 2) * ((1 / 2) * ∫ x in (-1 : ℝ)..1, φ (couplingZ μ 1 x)) =
        (1 / 4) * ∫ z in (-2 * μ)..2, φ z := by
    by_cases h1 : 1 + μ = 0
    · have hμ : μ = -1 := by linarith
      subst hμ
      norm_num
    · have hrew : (fun x : ℝ => φ (couplingZ μ 1 x)) = fun x => φ ((1 + μ) * x + (1 - μ)) := by
        funext x; unfold couplingZ; ring_nf
      rw [hrew, intervalIntegral.integral_comp_mul_add φ h1]
      have ha : (1 + μ) * (-1) + (1 - μ) = -2 * μ := by ring
      have hb : (1 + μ) * 1 + (1 - μ) = 2 := by ring
      rw [ha, hb, smul_eq_mul]
      field_simp [h1]; ring
  have hneg_term :
      ((1 - μ) / 2) * ((1 / 2) * ∫ x in (-1 : ℝ)..1, φ (couplingZ μ (-1) x)) =
        (1 / 4) * ∫ z in (-2 : ℝ)..(-2 * μ), φ z := by
    by_cases h2 : 1 - μ = 0
    · have hμ : μ = 1 := by linarith
      subst hμ
      norm_num
    · have hrew : (fun x : ℝ => φ (couplingZ μ (-1) x)) = fun x => φ ((1 - μ) * x + (-1 - μ)) := by
        funext x; unfold couplingZ; ring_nf
      rw [hrew, intervalIntegral.integral_comp_mul_add φ h2]
      have ha : (1 - μ) * (-1) + (-1 - μ) = -2 := by ring
      have hb : (1 - μ) * 1 + (-1 - μ) = -2 * μ := by ring
      rw [ha, hb, smul_eq_mul]
      field_simp [h2]; ring
  rw [hpos_term, hneg_term, ← mul_add, add_comm]
  have hmem : -2 * μ ∈ Set.uIcc (-2 : ℝ) 2 := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact ⟨by linarith, by linarith⟩
  have h1 : IntervalIntegrable φ MeasureTheory.volume (-2) (-2 * μ) :=
    hφ.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem)
  have h2 : IntervalIntegrable φ MeasureTheory.volume (-2 * μ) 2 :=
    hφ.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)
  rw [intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- Exact inversion of `Z = Y + (1 + μ Y) D' - μ` on the two adjoining intervals
    `[-2, -2μ]` (`Y = -1`) and `(-2μ, 2]` (`Y = +1`). -/
theorem couplingZ_invert {μ z : ℝ} (_hμ0 : -1 ≤ μ) (hμ1 : μ ≤ 1)
    (hz0 : -2 ≤ z) (hz1 : z ≤ 2) :
    (z > -2 * μ → ∃ d' ∈ Set.Icc (-1 : ℝ) 1, couplingZ μ 1 d' = z) ∧
    (z ≤ -2 * μ → ∃ d' ∈ Set.Icc (-1 : ℝ) 1, couplingZ μ (-1) d' = z) := by
  constructor
  · intro hgt
    have h1p : 0 < 1 + μ := by linarith
    refine ⟨(z - (1 - μ)) / (1 + μ), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ h1p]; linarith
    · rw [div_le_iff₀ h1p]; linarith
    · unfold couplingZ; field_simp [h1p.ne']; ring
  · intro hle
    by_cases h1m : 1 - μ = 0
    · have hμ : μ = 1 := by linarith
      have hz : z = -2 := by linarith
      refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      unfold couplingZ; linarith
    · have h1mp : 0 < 1 - μ := lt_of_le_of_ne (by linarith) (Ne.symm h1m)
      refine ⟨(z + (1 + μ)) / (1 - μ), ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ h1mp]; linarith
      · rw [div_le_iff₀ h1mp]; linarith
      · unfold couplingZ; field_simp [h1mp.ne']; ring

/-- Mean and second moment of `Unif[-2, 2]`: `E[Z] = 0` and `E[Z^2] = 4 / 3`. -/
lemma unif_neg2_2_moments :
    (1 / 4 : ℝ) * (∫ z in (-2 : ℝ)..2, z) = 0 ∧
    (1 / 4 : ℝ) * (∫ z in (-2 : ℝ)..2, z ^ 2) = 4 / 3 := by
  constructor
  · have h : ∫ z in (-2 : ℝ)..2, z = 0 := by simp
    rw [h, mul_zero]
  · rw [integral_pow]; norm_num

/-- Midpoint of cell `c ∈ Fin M_cell` in the uniform partition of `[-1, 1]` into `M_cell` cells
    of width `2 / M_cell` (`Blueprint §4.2`). -/
def cellMidpoint (M_cell : ℕ) (c : Fin M_cell) : ℝ :=
  -1 + (2 * (c.val : ℝ) + 1) / (M_cell : ℝ)

/-- Rounding map `D' ↦ D'_τ` snapping `x ∈ [-1, 1]` to its uniform cell midpoint
    for positive-integer cell count `M_cell = √N / τ ∈ ℕ⁺`. -/
def roundToCell (M_cell : ℕ) (x : ℝ) : ℝ :=
  let idx := min (M_cell - 1) (Nat.floor ((x + 1) * (M_cell : ℝ) / 2));
  (-1 : ℝ) + (2 * (idx : ℝ) + 1) / (M_cell : ℝ)

lemma cellMidpoint_mem_Icc {M_cell : ℕ} (hM : 0 < M_cell) (c : Fin M_cell) :
    cellMidpoint M_cell c ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold cellMidpoint
  have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
  have hc1 : (c.val : ℝ) + 1 ≤ (M_cell : ℝ) := by exact_mod_cast c.isLt
  constructor
  · have : 0 ≤ (2 * (c.val : ℝ) + 1) / (M_cell : ℝ) := by positivity
    linarith
  · have : (2 * (c.val : ℝ) + 1) / (M_cell : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hMpos]; linarith
    linarith

/-- Symmetric midpoint average vanishes for any positive-integer cell count `M_cell ∈ ℕ⁺`. -/
lemma cellMidpoint_avg_zero {M_cell : ℕ} (hM : 0 < M_cell) :
    (1 / (M_cell : ℝ)) * ∑ c : Fin M_cell, cellMidpoint M_cell c = 0 := by
  have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
  have hsum : ∑ c : Fin M_cell, cellMidpoint M_cell c = 0 := by
    have hpair : 2 * ∑ c : Fin M_cell, cellMidpoint M_cell c = 0 := by
      have hrev : ∑ c : Fin M_cell, cellMidpoint M_cell c =
          ∑ c : Fin M_cell, cellMidpoint M_cell ⟨M_cell - 1 - c.val, by omega⟩ := by
        refine Finset.sum_bij (fun c _ => ⟨M_cell - 1 - c.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro c₁ _ c₂ _ h
          have hv := congrArg Fin.val h; dsimp at hv
          exact Fin.ext (by omega)
        · intro c _
          refine ⟨⟨M_cell - 1 - c.val, by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; dsimp; omega
        · intro c _
          congr 1; apply Fin.ext; dsimp; omega
      have hadd : (∑ c : Fin M_cell, cellMidpoint M_cell c) +
          (∑ c : Fin M_cell, cellMidpoint M_cell ⟨M_cell - 1 - c.val, by omega⟩) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun c _ => ?_
        unfold cellMidpoint
        have hsub : ((M_cell - 1 - c.val : ℕ) : ℝ) = (M_cell : ℝ) - 1 - (c.val : ℝ) := by
          have h1 : c.val ≤ M_cell - 1 := by omega
          rw [Nat.cast_sub h1, Nat.cast_sub hM]; simp
        dsimp only
        rw [hsub]
        field_simp [hMpos.ne']
        ring
      linarith
    linarith
  rw [hsum, mul_zero]

/-- Uniform cell-midpoint rounding error is at most half the mesh width `1 / M_cell = τ / √N`. -/
lemma roundToCell_error_le {M_cell : ℕ} (hM : 0 < M_cell) {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    |roundToCell M_cell x - x| ≤ 1 / (M_cell : ℝ) := by
  unfold roundToCell
  have hMpos : (0 : ℝ) < (M_cell : ℝ) := Nat.cast_pos.mpr hM
  set u := (x + 1) * (M_cell : ℝ) / 2
  have hu0 : 0 ≤ u := by
    dsimp [u]
    have hx_add : 0 ≤ x + 1 := by linarith
    positivity
  have huM : u ≤ (M_cell : ℝ) := by dsimp [u]; nlinarith only [hx1, hMpos]
  by_cases hx_top : x = 1
  · subst hx_top
    have hu_eq : u = (M_cell : ℝ) := by dsimp [u]; ring
    have hfl : Nat.floor u = M_cell := by rw [hu_eq, Nat.floor_natCast]
    have hmin : min (M_cell - 1) (Nat.floor u) = M_cell - 1 := by rw [hfl]; omega
    dsimp only
    rw [hmin]
    have hsub : ((M_cell - 1 : ℕ) : ℝ) = (M_cell : ℝ) - 1 := (Nat.cast_sub hM).trans (by simp)
    rw [hsub]
    have hdiff : -1 + (2 * ((M_cell : ℝ) - 1) + 1) / (M_cell : ℝ) - 1 = -(1 / (M_cell : ℝ)) := by
      field_simp [hMpos.ne']; ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]
  · have hx_lt : x < 1 := lt_of_le_of_ne hx1 hx_top
    have hu_lt : u < (M_cell : ℝ) := by dsimp [u]; nlinarith only [hx_lt, hMpos]
    have hfl_lt : Nat.floor u < M_cell := (Nat.floor_lt hu0).mpr hu_lt
    have hmin : min (M_cell - 1) (Nat.floor u) = Nat.floor u := by omega
    dsimp only
    rw [hmin]
    have hk_le : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu0
    have hk_gt : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
    rw [abs_le]
    have hx_eq : x = -1 + 2 * u / (M_cell : ℝ) := by dsimp [u]; field_simp [hMpos.ne']; ring
    have hdiff : -1 + (2 * (Nat.floor u : ℝ) + 1) / (M_cell : ℝ) - x =
        (2 * (Nat.floor u : ℝ) + 1 - 2 * u) / (M_cell : ℝ) := by
      conv_lhs => rw [hx_eq]
      field_simp [hMpos.ne']; ring
    rw [hdiff]
    constructor
    · rw [← neg_div, div_le_div_iff_of_pos_right hMpos]; linarith
    · rw [div_le_div_iff_of_pos_right hMpos]; linarith

/-- Normalized-sum rounding error across `N` spins is bounded by `τ` when `√N / τ = M_cell ∈ ℕ⁺`. -/
lemma roundToCell_normalized_sum_error {N M_cell : ℕ} {τ : ℝ}
    (hN : 0 < N) (hM : 0 < M_cell) (hτ : 0 < τ)
    (hcount : (M_cell : ℝ) = Real.sqrt (N : ℝ) / τ)
    (d' : Fin N → ℝ) (hd' : ∀ t : Fin N, -1 ≤ d' t ∧ d' t ≤ 1) :
    |(1 / Real.sqrt (N : ℝ)) * ∑ t : Fin N, (roundToCell M_cell (d' t) - d' t)| ≤ τ := by
  have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hinvM : 1 / (M_cell : ℝ) = τ / Real.sqrt (N : ℝ) := by
    rw [hcount]; field_simp [hsqrtN.ne', hτ.ne']
  rw [abs_mul, abs_of_pos (by positivity)]
  calc (1 / Real.sqrt (N : ℝ)) * |∑ t : Fin N, (roundToCell M_cell (d' t) - d' t)|
      ≤ (1 / Real.sqrt (N : ℝ)) * ∑ t : Fin N, |roundToCell M_cell (d' t) - d' t| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / Real.sqrt (N : ℝ)) * ∑ _t : Fin N, (1 / (M_cell : ℝ)) := by
        gcongr with t _
        exact roundToCell_error_le hM (hd' t).1 (hd' t).2
    _ = (1 / Real.sqrt (N : ℝ)) * ((N : ℝ) * (τ / Real.sqrt (N : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul, hinvM]
    _ = τ := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg N)
        field_simp [hsqrtN.ne']
        linarith

/-- Conditional Jensen inequality for finite distributions (`sec_information.tex:58`):
    coarsening from a finer partition `π'` to `π = f ∘ π'` only decreases `E[(E[X | ·] - c)^2]`. -/
theorem cond_jensen_sq_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (q : ProbDistribution β) (f : β → α) (m : β → ℝ) (c : ℝ) :
    let qA := probMap f q
    let condMean : α → ℝ := fun a =>
      if (qA a : ℝ) = 0 then c
      else (∑ b ∈ Finset.univ.filter (fun b => f b = a), (q b : ℝ) * m b) / (qA a : ℝ)
    probExpect qA (fun a => (condMean a - c) ^ 2) ≤ probExpect q (fun b => (m b - c) ^ 2) := by
  intro qA condMean
  unfold probExpect
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset β))
    (t := (Finset.univ : Finset α)) (g := f) (fun _ _ => Finset.mem_univ _)
    (fun b => (q b : ℝ) * (m b - c) ^ 2)
  rw [← hfiber]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : (qA a : ℝ) = 0
  · simp only [ha, zero_mul]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (prob_nonneg q b) (sq_nonneg _)
  · have ha_pos : 0 < (qA a : ℝ) := lt_of_le_of_ne (prob_nonneg qA a) (Ne.symm ha)
    have hqA_eq : (qA a : ℝ) = ∑ b ∈ Finset.univ.filter (fun b => f b = a), (q b : ℝ) := rfl
    have hnum : (qA a : ℝ) * (condMean a - c) =
        ∑ b ∈ Finset.univ.filter (fun b => f b = a), (q b : ℝ) * (m b - c) := by
      simp only [condMean, ha, ↓reduceIte]
      rw [mul_sub, mul_div_cancel₀ _ ha, hqA_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (fun b => f b = a))
      (fun b => Real.sqrt (q b : ℝ)) (fun b => Real.sqrt (q b : ℝ) * (m b - c))
    have h1 : ∑ b ∈ Finset.univ.filter (fun b => f b = a),
        Real.sqrt (q b : ℝ) * (Real.sqrt (q b : ℝ) * (m b - c)) =
        (qA a : ℝ) * (condMean a - c) := by
      rw [hnum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (prob_nonneg q b)]
    have h2 : ∑ b ∈ Finset.univ.filter (fun b => f b = a), (Real.sqrt (q b : ℝ)) ^ 2 = (qA a : ℝ) := by
      rw [hqA_eq]
      refine Finset.sum_congr rfl fun b _ => Real.sq_sqrt (prob_nonneg q b)
    have h3 : ∑ b ∈ Finset.univ.filter (fun b => f b = a),
        (Real.sqrt (q b : ℝ) * (m b - c)) ^ 2 =
        ∑ b ∈ Finset.univ.filter (fun b => f b = a), (q b : ℝ) * (m b - c) ^ 2 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_pow, Real.sq_sqrt (prob_nonneg q b)]
    rw [h1, h2, h3] at hcs
    have hsq_eq : ((qA a : ℝ) * (condMean a - c)) ^ 2 = (qA a : ℝ) * ((qA a : ℝ) * (condMean a - c) ^ 2) := by
      ring
    rw [hsq_eq] at hcs
    exact le_of_mul_le_mul_left hcs ha_pos

private lemma probExpect_finset_sum {α ι : Type*} [Fintype α]
    (p : ProbDistribution α) (s : Finset ι) (f : ι → α → ℝ) :
    probExpect p (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, probExpect p (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probExpect]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [probExpect_add, ih]

/-- **Uniform Interval Noise Coupling & Remainder `L^2` Bound
    (`eq:reuse-decomp`, `eq:common-coupling`, `sec_information.tex:39–62`)**:
    At step `k` with `B_k > 0` conditionally independent shots, `m` positions with `N_i > 0`
    spins each, positive-integer cell counts `M_cell i = √N_i / τ_k ∈ ℕ⁺` (`m τ_k^2 ≤ u_k^2 W`),
    multipliers `|d_i| ≤ 2`, strength `u_k > 0`, and conditional-noise budget
    `∑_{i, t} E[(μ_{it} - d'_{it})^2 + μ_{it}^2 / N_i] ≤ C_noise u_k^2 E_k` (with `W ≤ E_k`):
    1. Each reading decomposes as `y_k = (b + f_k + β_k) + n_k + z_k` with `n_k, z_k` centered;
    2. The coupled remainder satisfies `B_k * ∑_i E[z_{ki}^2] ≤ 3 (C_noise + 1) E_k`, i.e.,
       `√B_k ‖z_k‖_{L^2} ≤ √(3 (C_noise + 1)) √E_k`. -/
theorem uniform_interval_noise_coupling
    {m B_k : ℕ} (hB : 0 < B_k)
    {Ω_Y Ω_D : Type*} [Fintype Ω_Y] [Fintype Ω_D]
    (pY : ProbDistribution Ω_Y) (pD : ProbDistribution Ω_D)
    (N M_cell : Fin m → ℕ) (hN : ∀ i, 0 < N i) (hM : ∀ i, 0 < M_cell i)
    (u_k τ_k W E_k C_noise : ℝ) (hu : 0 < u_k) (hτ : 0 < τ_k)
    (hWE : W ≤ E_k) (hW0 : 0 ≤ W) (hC0 : 0 ≤ C_noise)
    (hcell : ∀ i, (M_cell i : ℝ) = Real.sqrt (N i : ℝ) / τ_k)
    (hmesh : (m : ℝ) * τ_k ^ 2 ≤ u_k ^ 2 * W)
    (d : Fin m → ℝ) (hd : ∀ i, |d i| ≤ 2)
    -- Signs Y ∈ {-1, +1}, prefix means μ_pre, and independent centered offsets D' ∈ [-1, 1]
    (Y : Ω_Y → ∀ i : Fin m, Fin (N i) → ℝ)
    (hY_sign : ∀ ω i t, Y ω i t = 1 ∨ Y ω i t = -1)
    (μ_pre : Ω_Y → ∀ i : Fin m, Fin (N i) → ℝ)
    (d_fixed : ∀ i : Fin m, Fin (N i) → ℝ)
    (hnoise : ∑ i : Fin m, ∑ t : Fin (N i),
      probExpect pY (fun ω => (μ_pre ω i t - d_fixed i t) ^ 2 + (μ_pre ω i t) ^ 2 / (N i : ℝ)) ≤
        C_noise * u_k ^ 2 * E_k)
    (D' : Ω_D → ∀ i : Fin m, Fin (N i) → ℝ)
    (hD'_bound : ∀ ω i t, -1 ≤ D' ω i t ∧ D' ω i t ≤ 1)
    (_hD'_mean : ∀ i t, probExpect pD (fun ω => D' ω i t) = 0)
    (hD'_orth : ∀ i (t₁ t₂ : Fin (N i)), t₁ ≠ t₂ →
      probExpect pD (fun ω => D' ω i t₁ * D' ω i t₂) = 0)
    (hZ_mean : ∀ i, probExpect (probBind pY (fun _ => pD))
      (fun ω => ∑ t : Fin (N i), couplingZ (μ_pre ω.1 i t) (Y ω.1 i t) (D' ω.2 i t)) = 0) :
    -- Per-shot joint law (independent signs & offsets) and B_k i.i.d. shots
    let pShot := probBind pY (fun _ => pD)
    let pBatch := probProdPi (fun _ : Fin B_k => pShot)
    let shotRead : Ω_Y × Ω_D → Fin m → ℝ := fun ω i =>
      (1 / Real.sqrt (N i : ℝ)) * ∑ t : Fin (N i), (Y ω.1 i t + roundToCell (M_cell i) (D' ω.2 i t))
    let shotZ : Ω_Y × Ω_D → Fin m → ℝ := fun ω i =>
      (1 / Real.sqrt (N i : ℝ)) *
        ∑ t : Fin (N i), couplingZ (μ_pre ω.1 i t) (Y ω.1 i t) (D' ω.2 i t)
    let h_mean : Fin m → ℝ := fun i =>
      (d i / (2 * u_k)) * probExpect pShot (fun ω => shotRead ω i)
    let y_k : (Fin B_k → Ω_Y × Ω_D) → Fin m → ℝ := fun xs i =>
      (d i / (2 * u_k * (B_k : ℝ))) * ∑ l : Fin B_k, shotRead (xs l) i
    let n_k : (Fin B_k → Ω_Y × Ω_D) → Fin m → ℝ := fun xs i =>
      (d i / (2 * u_k * (B_k : ℝ))) * ∑ l : Fin B_k, shotZ (xs l) i
    let z_k : (Fin B_k → Ω_Y × Ω_D) → Fin m → ℝ := fun xs i =>
      y_k xs i - h_mean i - n_k xs i
    -- (1) Exact decomposition y_k = h_mean + n_k + z_k with centered n_k and z_k
    (∀ xs i, y_k xs i = h_mean i + n_k xs i + z_k xs i) ∧
    (∀ i, probExpect pBatch (fun xs => n_k xs i) = 0) ∧
    (∀ i, probExpect pBatch (fun xs => z_k xs i) = 0) ∧
    -- (2) L^2 remainder bound: √B_k ‖z_k‖_{L^2} ≤ √(3 (C_noise + 1)) √E_k
    (B_k : ℝ) * (∑ i : Fin m, probExpect pBatch (fun xs => (z_k xs i) ^ 2)) ≤
      3 * (C_noise + 1) * E_k ∧
    Real.sqrt (B_k : ℝ) * Real.sqrt (∑ i : Fin m, probExpect pBatch (fun xs => (z_k xs i) ^ 2)) ≤
      Real.sqrt (3 * (C_noise + 1)) * Real.sqrt E_k := by
  intro pShot pBatch shotRead shotZ h_mean y_k n_k z_k
  have hBpos : (0 : ℝ) < (B_k : ℝ) := Nat.cast_pos.mpr hB
  -- Helper: expectation of a single coordinate of an i.i.d. product
  have hprod_coord : ∀ (l : Fin B_k) (g : Ω_Y × Ω_D → ℝ),
      probExpect pBatch (fun xs => g (xs l)) = probExpect pShot g := by
    intro l g
    let G : Fin B_k → (Ω_Y × Ω_D → ℝ) := fun r x => if r = l then g x else 1
    have hfun : (fun xs : Fin B_k → Ω_Y × Ω_D => g (xs l)) = fun xs => ∏ r : Fin B_k, G r (xs r) := by
      funext xs
      rw [Finset.prod_eq_single l]
      · simp [G]
      · intro r _ hr; simp [G, hr]
      · simp
    rw [hfun, probExpect_prodPi_prod]
    rw [Finset.prod_eq_single l]
    · simp [G]
    · intro r _ hr; simp [G, hr, probExpect_const]
    · simp
  -- Helper: expectation of product of two distinct coordinates in i.i.d. product
  have hprod_pair : ∀ (l₁ l₂ : Fin B_k), l₁ ≠ l₂ → ∀ (g : Ω_Y × Ω_D → ℝ),
      probExpect pBatch (fun xs => g (xs l₁) * g (xs l₂)) = (probExpect pShot g) ^ 2 := by
    intro l₁ l₂ hne g
    let G : Fin B_k → (Ω_Y × Ω_D → ℝ) := fun r x => if r = l₁ ∨ r = l₂ then g x else 1
    have hfun : (fun xs : Fin B_k → Ω_Y × Ω_D => g (xs l₁) * g (xs l₂)) =
        fun xs => ∏ r : Fin B_k, G r (xs r) := by
      funext xs
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₁)]
      have hmem2 : l₂ ∈ Finset.univ.erase l₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hmem2]
      have hrest : ∏ r ∈ (Finset.univ.erase l₁).erase l₂, G r (xs r) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have hr2 : r ≠ l₂ := (Finset.mem_erase.mp hr).1
        have hr1 : r ≠ l₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [G, hr1, hr2]
      rw [hrest, mul_one]
      simp [G]
    rw [hfun, probExpect_prodPi_prod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₁)]
    have hmem2 : l₂ ∈ Finset.univ.erase l₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem2]
    have hrest : ∏ r ∈ (Finset.univ.erase l₁).erase l₂, probExpect pShot (G r) = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      have hr2 : r ≠ l₂ := (Finset.mem_erase.mp hr).1
      have hr1 : r ≠ l₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [G, hr1, hr2, probExpect_const]
    rw [hrest, mul_one]
    simp [G, sq]
  have hshotZ_mean : ∀ i : Fin m, probExpect pShot (fun ω => shotZ ω i) = 0 := by
    intro i
    dsimp [shotZ]
    rw [probExpect_smul, hZ_mean i, mul_zero]
  have hn_mean : ∀ i : Fin m, probExpect pBatch (fun xs => n_k xs i) = 0 := by
    intro i
    dsimp [n_k]
    rw [probExpect_smul, probExpect_finset_sum]
    have h0 : ∑ l : Fin B_k, probExpect pBatch (fun xs => shotZ (xs l) i) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hprod_coord l (fun ω => shotZ ω i), hshotZ_mean i]
    rw [h0, mul_zero]
  have hy_mean : ∀ i : Fin m, probExpect pBatch (fun xs => y_k xs i) = h_mean i := by
    intro i
    dsimp [y_k, h_mean]
    rw [probExpect_smul, probExpect_finset_sum]
    have hsum : ∑ l : Fin B_k, probExpect pBatch (fun xs => shotRead (xs l) i) =
        (B_k : ℝ) * probExpect pShot (fun ω => shotRead ω i) := by
      have hterm : ∀ l : Fin B_k,
          probExpect pBatch (fun xs => shotRead (xs l) i) = probExpect pShot (fun ω => shotRead ω i) :=
        fun l => hprod_coord l (fun ω => shotRead ω i)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    field_simp [hu.ne', hBpos.ne']
  have hz_mean : ∀ i : Fin m, probExpect pBatch (fun xs => z_k xs i) = 0 := by
    intro i
    dsimp [z_k]
    rw [probExpect_sub, probExpect_sub, hy_mean i, probExpect_const, sub_self, zero_sub, hn_mean i,
      neg_zero]
  -- Variance of B_k i.i.d. average of centered shot discrepancy W_i
  have hz_sq_bound : (B_k : ℝ) * (∑ i : Fin m, probExpect pBatch (fun xs => (z_k xs i) ^ 2)) ≤
      3 * (C_noise + 1) * E_k := by
    have hper_i : ∀ i : Fin m,
        (B_k : ℝ) * probExpect pBatch (fun xs => (z_k xs i) ^ 2) ≤
          3 / u_k ^ 2 *
            ((∑ t : Fin (N i), probExpect pY (fun ω => (μ_pre ω i t - d_fixed i t) ^ 2)) +
              (∑ t : Fin (N i), probExpect pY (fun ω => (μ_pre ω i t) ^ 2 / (N i : ℝ))) +
              τ_k ^ 2) := by
      intro i
      let W_raw : Ω_Y × Ω_D → ℝ := fun ω => shotRead ω i - shotZ ω i
      let μ_W : ℝ := probExpect pShot W_raw
      let W_c : Ω_Y × Ω_D → ℝ := fun ω => W_raw ω - μ_W
      have hW_mean : probExpect pShot W_c = 0 := by
        dsimp [W_c]; rw [probExpect_sub, probExpect_const, sub_self]
      have hz_eq : ∀ xs : Fin B_k → Ω_Y × Ω_D,
          z_k xs i = (d i / (2 * u_k * (B_k : ℝ))) * ∑ l : Fin B_k, W_c (xs l) := by
        intro xs
        have hμ_eq : μ_W = probExpect pShot (fun ω => shotRead ω i) := by
          dsimp [μ_W, W_raw]; rw [probExpect_sub, hshotZ_mean i, sub_zero]
        dsimp [z_k, y_k, n_k, h_mean, W_c, W_raw]
        rw [hμ_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hu.ne', hBpos.ne']
        ring
      have hsum_sq : probExpect pBatch (fun xs => (∑ l : Fin B_k, W_c (xs l)) ^ 2) =
          (B_k : ℝ) * probExpect pShot (fun ω => (W_c ω) ^ 2) := by
        have hexp : (fun xs : Fin B_k → Ω_Y × Ω_D => (∑ l : Fin B_k, W_c (xs l)) ^ 2) =
            fun xs => ∑ l₁ : Fin B_k, ∑ l₂ : Fin B_k, W_c (xs l₁) * W_c (xs l₂) := by
          funext xs; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        rw [hexp, probExpect_finset_sum]
        have hinner : ∀ l₁ : Fin B_k,
            probExpect pBatch (fun xs => ∑ l₂ : Fin B_k, W_c (xs l₁) * W_c (xs l₂)) =
              probExpect pShot (fun ω => (W_c ω) ^ 2) := by
          intro l₁
          rw [probExpect_finset_sum, Finset.sum_eq_single l₁]
          · simp_rw [← sq]; exact hprod_coord l₁ (fun ω => (W_c ω) ^ 2)
          · intro l₂ _ hne
            rw [hprod_pair l₁ l₂ (Ne.symm hne) W_c, hW_mean, zero_pow (by norm_num)]
          · simp
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hz_var : (B_k : ℝ) * probExpect pBatch (fun xs => (z_k xs i) ^ 2) =
          (d i) ^ 2 / (4 * u_k ^ 2) * probExpect pShot (fun ω => (W_c ω) ^ 2) := by
        simp_rw [hz_eq, mul_pow]
        rw [probExpect_smul, hsum_sq]
        field_simp [hu.ne', hBpos.ne']; ring
      -- Shift W_raw by constant c_fix = (1/√N_i) ∑_t d_fixed i t (minimizing variance!)
      let c_fix : ℝ := (1 / Real.sqrt (N i : ℝ)) * ∑ t : Fin (N i), d_fixed i t
      have hvar_le : probExpect pShot (fun ω => (W_c ω) ^ 2) ≤
          probExpect pShot (fun ω => (W_raw ω - c_fix) ^ 2) := by
        have hbv : probExpect pShot (fun ω => (W_raw ω - c_fix) ^ 2) =
            probExpect pShot (fun ω => (W_c ω) ^ 2) + (μ_W - c_fix) ^ 2 := by
          have hpt : ∀ ω, (W_raw ω - c_fix) ^ 2 =
              (W_c ω) ^ 2 + 2 * (μ_W - c_fix) * W_c ω + (μ_W - c_fix) ^ 2 := by
            intro ω; dsimp [W_c]; ring
          simp_rw [hpt]
          rw [probExpect_add, probExpect_add, probExpect_smul, hW_mean, mul_zero, add_zero,
            probExpect_const]
        nlinarith [sq_nonneg (μ_W - c_fix)]
      -- Decompose W_raw - c_fix = A + B + C using coupling_discrepancy_identity
      let A : Ω_Y × Ω_D → ℝ := fun ω =>
        (1 / Real.sqrt (N i : ℝ)) * ∑ t : Fin (N i), (μ_pre ω.1 i t - d_fixed i t)
      let B : Ω_Y × Ω_D → ℝ := fun ω =>
        -(1 / Real.sqrt (N i : ℝ)) * ∑ t : Fin (N i), μ_pre ω.1 i t * Y ω.1 i t * D' ω.2 i t
      let C : Ω_Y × Ω_D → ℝ := fun ω =>
        (1 / Real.sqrt (N i : ℝ)) * ∑ t : Fin (N i), (roundToCell (M_cell i) (D' ω.2 i t) - D' ω.2 i t)
      have hdecomp : ∀ ω, W_raw ω - c_fix = A ω + B ω + C ω := by
        intro ω
        dsimp [W_raw, shotRead, shotZ, c_fix, A, B, C]
        have h1 : ∀ t : Fin (N i),
            (Y ω.1 i t + roundToCell (M_cell i) (D' ω.2 i t)) -
              couplingZ (μ_pre ω.1 i t) (Y ω.1 i t) (D' ω.2 i t) - d_fixed i t =
            (μ_pre ω.1 i t - d_fixed i t) + (-(μ_pre ω.1 i t * Y ω.1 i t * D' ω.2 i t)) +
              (roundToCell (M_cell i) (D' ω.2 i t) - D' ω.2 i t) := by
          intro t; have := coupling_discrepancy_identity (μ_pre ω.1 i t) (Y ω.1 i t) (D' ω.2 i t)
            (roundToCell (M_cell i) (D' ω.2 i t)); linarith
        rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        ring
      have h3sq : probExpect pShot (fun ω => (W_raw ω - c_fix) ^ 2) ≤
          3 * probExpect pShot (fun ω => (A ω) ^ 2) +
          3 * probExpect pShot (fun ω => (B ω) ^ 2) +
          3 * probExpect pShot (fun ω => (C ω) ^ 2) := by
        have hpt : ∀ ω, (W_raw ω - c_fix) ^ 2 ≤ 3 * (A ω) ^ 2 + 3 * (B ω) ^ 2 + 3 * (C ω) ^ 2 := by
          intro ω; rw [hdecomp ω]
          nlinarith [sq_nonneg (A ω - B ω), sq_nonneg (B ω - C ω), sq_nonneg (C ω - A ω)]
        calc probExpect pShot (fun ω => (W_raw ω - c_fix) ^ 2)
            ≤ probExpect pShot (fun ω => 3 * (A ω) ^ 2 + 3 * (B ω) ^ 2 + 3 * (C ω) ^ 2) :=
              probExpect_mono pShot hpt
          _ = _ := by rw [probExpect_add, probExpect_add, probExpect_smul, probExpect_smul, probExpect_smul]
      have hNpos : (0 : ℝ) < (N i : ℝ) := Nat.cast_pos.mpr (hN i)
      have hsqrtN_sq : (Real.sqrt (N i : ℝ)) ^ 2 = (N i : ℝ) := Real.sq_sqrt hNpos.le
      -- Bound Term A by Cauchy-Schwarz: ((1/√N_i) ∑_t a_t)^2 ≤ ∑_t a_t^2
      have hA_le : probExpect pShot (fun ω => (A ω) ^ 2) ≤
          ∑ t : Fin (N i), probExpect pY (fun ω => (μ_pre ω i t - d_fixed i t) ^ 2) := by
        dsimp [pShot]
        rw [probExpect_bind]
        have hpt : ∀ ωY : Ω_Y,
            probExpect pD (fun ωD => (A (ωY, ωD)) ^ 2) ≤
              ∑ t : Fin (N i), (μ_pre ωY i t - d_fixed i t) ^ 2 := by
          intro ωY
          have hconst : probExpect pD (fun ωD => (A (ωY, ωD)) ^ 2) =
              ((1 / Real.sqrt (N i : ℝ)) * ∑ t : Fin (N i), (μ_pre ωY i t - d_fixed i t)) ^ 2 := by
            change probExpect pD (fun _ =>
              ((1 / Real.sqrt (N i : ℝ)) * ∑ t : Fin (N i), (μ_pre ωY i t - d_fixed i t)) ^ 2) = _
            exact probExpect_const pD _
          rw [hconst, mul_pow, one_div, inv_pow, hsqrtN_sq]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun _ : Fin (N i) => (1 : ℝ)) (fun t => μ_pre ωY i t - d_fixed i t)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at hcs
          calc (N i : ℝ)⁻¹ * (∑ t : Fin (N i), (μ_pre ωY i t - d_fixed i t)) ^ 2
              ≤ (N i : ℝ)⁻¹ * ((N i : ℝ) * ∑ t : Fin (N i), (μ_pre ωY i t - d_fixed i t) ^ 2) := by
                gcongr
            _ = ∑ t : Fin (N i), (μ_pre ωY i t - d_fixed i t) ^ 2 := by field_simp [hNpos.ne']
        exact (probExpect_mono pY hpt).trans (le_of_eq (probExpect_finset_sum pY Finset.univ _))
      -- Bound Term B using offset orthogonality and |Y|=1, |D'|≤1
      have hB_le : probExpect pShot (fun ω => (B ω) ^ 2) ≤
          ∑ t : Fin (N i), probExpect pY (fun ω => (μ_pre ω i t) ^ 2 / (N i : ℝ)) := by
        dsimp [pShot]
        rw [probExpect_bind]
        have hpt : ∀ ωY : Ω_Y,
            probExpect pD (fun ωD => (B (ωY, ωD)) ^ 2) ≤
              ∑ t : Fin (N i), (μ_pre ωY i t) ^ 2 / (N i : ℝ) := by
          intro ωY
          have hexp : ∀ ωD : Ω_D, (B (ωY, ωD)) ^ 2 =
              (N i : ℝ)⁻¹ * ∑ t₁ : Fin (N i), ∑ t₂ : Fin (N i),
                (μ_pre ωY i t₁ * Y ωY i t₁) * (μ_pre ωY i t₂ * Y ωY i t₂) *
                  (D' ωD i t₁ * D' ωD i t₂) := by
            intro ωD
            dsimp [B]
            rw [mul_pow, neg_sq, one_div, inv_pow, hsqrtN_sq, sq, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun t₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t₂ _ => by ring
          simp_rw [hexp]
          rw [probExpect_smul, probExpect_finset_sum]
          have hdiag : ∀ t₁ : Fin (N i),
              probExpect pD (fun ωD => ∑ t₂ : Fin (N i),
                (μ_pre ωY i t₁ * Y ωY i t₁) * (μ_pre ωY i t₂ * Y ωY i t₂) *
                  (D' ωD i t₁ * D' ωD i t₂)) ≤ (μ_pre ωY i t₁) ^ 2 := by
            intro t₁
            rw [probExpect_finset_sum, Finset.sum_eq_single t₁]
            · rw [probExpect_smul]
              have hY2 : (Y ωY i t₁) ^ 2 = 1 := by rcases hY_sign ωY i t₁ with h | h <;> simp [h]
              have hcoef : (μ_pre ωY i t₁ * Y ωY i t₁) * (μ_pre ωY i t₁ * Y ωY i t₁) =
                  (μ_pre ωY i t₁) ^ 2 := by
                calc (μ_pre ωY i t₁ * Y ωY i t₁) * (μ_pre ωY i t₁ * Y ωY i t₁)
                    = (μ_pre ωY i t₁) ^ 2 * (Y ωY i t₁) ^ 2 := by ring
                  _ = (μ_pre ωY i t₁) ^ 2 := by rw [hY2, mul_one]
              rw [hcoef]
              have hD2 : probExpect pD (fun ωD => D' ωD i t₁ * D' ωD i t₁) ≤ 1 := by
                calc probExpect pD (fun ωD => D' ωD i t₁ * D' ωD i t₁)
                    ≤ probExpect pD (fun _ => (1 : ℝ)) := by
                      refine probExpect_mono pD fun ωD => ?_
                      have hb := hD'_bound ωD i t₁
                      nlinarith
                  _ = 1 := probExpect_const pD 1
              nlinarith [sq_nonneg (μ_pre ωY i t₁)]
            · intro t₂ _ hne
              rw [probExpect_smul, hD'_orth i t₁ t₂ (Ne.symm hne), mul_zero]
            · simp
          calc (N i : ℝ)⁻¹ * ∑ t₁ : Fin (N i),
                  probExpect pD (fun ωD => ∑ t₂ : Fin (N i),
                    (μ_pre ωY i t₁ * Y ωY i t₁) * (μ_pre ωY i t₂ * Y ωY i t₂) *
                      (D' ωD i t₁ * D' ωD i t₂))
              ≤ (N i : ℝ)⁻¹ * ∑ t₁ : Fin (N i), (μ_pre ωY i t₁) ^ 2 := by
                gcongr with t₁ _
                exact hdiag t₁
            _ = ∑ t₁ : Fin (N i), (μ_pre ωY i t₁) ^ 2 / (N i : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t₁ _ => by ring
        exact (probExpect_mono pY hpt).trans (le_of_eq (probExpect_finset_sum pY Finset.univ _))
      -- Bound Term C using roundToCell_normalized_sum_error
      have hC_le : probExpect pShot (fun ω => (C ω) ^ 2) ≤ τ_k ^ 2 := by
        calc probExpect pShot (fun ω => (C ω) ^ 2)
            ≤ probExpect pShot (fun _ => τ_k ^ 2) := by
              refine probExpect_mono pShot fun ω => ?_
              have hrad := roundToCell_normalized_sum_error (hN i) (hM i) hτ (hcell i)
                (fun t => D' ω.2 i t) (fun t => hD'_bound ω.2 i t)
              have habs : |C ω| ≤ τ_k := hrad
              have hsq : (C ω) ^ 2 = |C ω| ^ 2 := (sq_abs (C ω)).symm
              rw [hsq]
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = τ_k ^ 2 := probExpect_const pShot _
      -- Combine with d_i^2 / (4 u_k^2) ≤ 1 / u_k^2
      have hd2 : (d i) ^ 2 / (4 * u_k ^ 2) ≤ 1 / u_k ^ 2 := by
        have hdi : (d i) ^ 2 ≤ 4 := by
          have := hd i; rw [abs_le] at this; nlinarith only [this.1, this.2]
        have h4u : 0 < 4 * u_k ^ 2 := by positivity
        rw [div_le_div_iff₀ h4u (by positivity)]
        nlinarith only [hdi, hu]
      have hW_nn : 0 ≤ probExpect pShot (fun ω => (W_c ω) ^ 2) :=
        probExpect_nonneg pShot fun ω => sq_nonneg _
      rw [hz_var]
      calc (d i) ^ 2 / (4 * u_k ^ 2) * probExpect pShot (fun ω => (W_c ω) ^ 2)
          ≤ (1 / u_k ^ 2) * probExpect pShot (fun ω => (W_c ω) ^ 2) :=
            mul_le_mul_of_nonneg_right hd2 hW_nn
        _ ≤ (1 / u_k ^ 2) * (3 * (∑ t : Fin (N i), probExpect pY (fun ω => (μ_pre ω i t - d_fixed i t) ^ 2)) +
              3 * (∑ t : Fin (N i), probExpect pY (fun ω => (μ_pre ω i t) ^ 2 / (N i : ℝ))) +
              3 * τ_k ^ 2) := by
            gcongr
            linarith [hvar_le, h3sq, hA_le, hB_le, hC_le]
        _ = 3 / u_k ^ 2 *
              ((∑ t : Fin (N i), probExpect pY (fun ω => (μ_pre ω i t - d_fixed i t) ^ 2)) +
                (∑ t : Fin (N i), probExpect pY (fun ω => (μ_pre ω i t) ^ 2 / (N i : ℝ))) +
                τ_k ^ 2) := by ring
    rw [Finset.mul_sum]
    calc ∑ i : Fin m, (B_k : ℝ) * probExpect pBatch (fun xs => (z_k xs i) ^ 2)
        ≤ ∑ i : Fin m, 3 / u_k ^ 2 *
            ((∑ t : Fin (N i), probExpect pY (fun ω => (μ_pre ω i t - d_fixed i t) ^ 2)) +
              (∑ t : Fin (N i), probExpect pY (fun ω => (μ_pre ω i t) ^ 2 / (N i : ℝ))) +
              τ_k ^ 2) := Finset.sum_le_sum fun i _ => hper_i i
      _ = 3 / u_k ^ 2 *
            ((∑ i : Fin m, ∑ t : Fin (N i),
                probExpect pY (fun ω => (μ_pre ω i t - d_fixed i t) ^ 2 + (μ_pre ω i t) ^ 2 / (N i : ℝ))) +
              (m : ℝ) * τ_k ^ 2) := by
            rw [← Finset.mul_sum]
            congr 1
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => (probExpect_add pY _ _).symm
      _ ≤ 3 / u_k ^ 2 * (C_noise * u_k ^ 2 * E_k + u_k ^ 2 * W) := by
            gcongr
      _ ≤ 3 / u_k ^ 2 * (C_noise * u_k ^ 2 * E_k + u_k ^ 2 * E_k) := by
            gcongr
      _ = 3 * (C_noise + 1) * E_k := by
            field_simp [hu.ne']
  refine ⟨fun xs i => by dsimp [z_k]; ring, hn_mean, hz_mean, hz_sq_bound, ?_⟩
  have hE0 : 0 ≤ E_k := hW0.trans hWE
  have hsum_nn : 0 ≤ ∑ i : Fin m, probExpect pBatch (fun xs => (z_k xs i) ^ 2) :=
    Finset.sum_nonneg fun i _ => probExpect_nonneg pBatch fun _ => sq_nonneg _
  rw [← Real.sqrt_mul hBpos.le, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hz_sq_bound

end UniformIntervalCoupling

/-! ## Section 4: `N`-Spin Sub-Gaussian MGF ODE (`n_spin_subgaussian_mgf`, `sec_estimator.tex:279–285`) -/

section NSpinSubgaussian

private lemma hasDerivAt_cosh_real (t : ℝ) : HasDerivAt Real.cosh (Real.sinh t) t := by
  have heq : Real.cosh = fun x : ℝ => (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
  rw [heq]
  have h1 := Real.hasDerivAt_exp t
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  refine ((h1.add h2).div_const 2).congr_deriv ?_
  rw [Real.sinh_eq]; ring

private lemma hasDerivAt_sinh_real (t : ℝ) : HasDerivAt Real.sinh (Real.cosh t) t := by
  have heq : Real.sinh = fun x : ℝ => (Real.exp x - Real.exp (-x)) / 2 := funext Real.sinh_eq
  rw [heq]
  have h1 := Real.hasDerivAt_exp t
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  refine ((h1.sub h2).div_const 2).congr_deriv ?_
  rw [Real.cosh_eq]; ring

/-- Elementary hyperbolic bound: `cosh z ≤ exp(z^2 / 2)` for all `z : ℝ`. -/
lemma cosh_le_exp_half_sq (z : ℝ) : Real.cosh z ≤ Real.exp (z ^ 2 / 2) := by
  have hpos : ∀ t : ℝ, 0 < Real.cosh t := Real.cosh_pos
  rw [← Real.exp_log (hpos z)]
  apply Real.exp_le_exp.mpr
  let g : ℝ → ℝ := fun t => t ^ 2 / 2 - Real.log (Real.cosh t)
  let g' : ℝ → ℝ := fun t => t - Real.sinh t / Real.cosh t
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      have hval : (2 : ℕ) * t ^ (2 - 1) / 2 = t := by norm_num
      rwa [hval] at this
    have h2 : HasDerivAt (fun x : ℝ => Real.log (Real.cosh x)) (Real.sinh t / Real.cosh t) t :=
      (hasDerivAt_cosh_real t).log (hpos t).ne'
    exact h1.fun_sub h2
  have hg'_deriv : ∀ t, HasDerivAt g' ((Real.sinh t / Real.cosh t) ^ 2) t := by
    intro t
    have hq := (hasDerivAt_sinh_real t).fun_div (hasDerivAt_cosh_real t) (hpos t).ne'
    have hsub := (hasDerivAt_id t).fun_sub hq
    refine hsub.congr_deriv ?_
    have hc2 : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    field_simp [(hpos t).ne']
    linarith
  have hg'_mono : Monotone g' := monotone_of_deriv_nonneg
    (fun t => (hg'_deriv t).differentiableAt)
    (fun t => by rw [(hg'_deriv t).deriv]; positivity)
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg0 : g 0 = 0 := by simp [g]
  have hgnn : 0 ≤ g z := by
    rcases le_total 0 z with hz | hz
    · have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hg_deriv t).deriv, ← hg'0]
          exact hg'_mono (le_of_lt (by simpa [interior_Ici] using ht))
      simpa [hg0] using hmono (Set.mem_Ici.mpr le_rfl) hz hz
    · have hanti : AntitoneOn g (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hg_deriv t).deriv, ← hg'0]
          exact hg'_mono (le_of_lt (by simpa [interior_Iic] using ht))
      simpa [hg0] using hanti hz (Set.mem_Iic.mpr le_rfl) hz
  dsimp [g] at hgnn
  linarith

/-- Elementary hyperbolic bound: `sinh z ≤ 2 * z` for `0 ≤ z ≤ 1/2`. -/
lemma sinh_le_two_mul {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) : Real.sinh z ≤ 2 * z := by
  let f : ℝ → ℝ := fun t => 2 * t - Real.sinh t
  have hf_deriv : ∀ t, HasDerivAt f (2 - Real.cosh t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact h1.fun_sub (hasDerivAt_sinh_real t)
  have hcosh_le : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), Real.cosh t ≤ 2 := by
    intro t ht
    have h1 := cosh_le_exp_half_sq t
    have h2 : t ^ 2 / 2 ≤ 1 / 2 := by nlinarith only [ht.1, ht.2]
    have h3 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hle := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at hle
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
        calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
            ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) := by gcongr; linarith
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      linarith
    exact h1.trans ((Real.exp_le_exp.mpr h2).trans h3)
  have hf_mono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf_deriv t).deriv]
      have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
      linarith [hcosh_le t ht_mem]
  have hf0 : f 0 = 0 := by simp [f]
  have hge := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hz0, hz1⟩ hz0
  dsimp [f] at hge; linarith

open scoped Matrix.Norms.L2Operator in
/-- Trace bound `|Re Tr(σ B)| ≤ ‖B‖ * Re Tr(σ)` for PSD `σ` and any `B` in L2 operator norm. -/
theorem abs_re_trace_psd_mul_le {d : Type} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (B : Matrix d d ℂ) :
    |(σ * B).trace.re| ≤ ‖B‖ * σ.trace.re := by
  have hspec := hσ.isHermitian.spectral_theorem
  set U := (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  set lam := hσ.isHermitian.eigenvalues
  have hσ_eq : σ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hspec
  have htr_σ : σ.trace.re = ∑ i : d, lam i := by
    have h1 : σ.trace = ∑ i : d, (lam i : ℂ) := by
      rw [hσ_eq, Matrix.trace_mul_cycle,
        show Uᴴ * U = 1 from (Matrix.mem_unitaryGroup_iff').mp hσ.isHermitian.eigenvectorUnitary.2,
        Matrix.one_mul, Matrix.trace_diagonal]
    rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  have htr_mul : (σ * B).trace = ∑ i : d, (lam i : ℂ) * (Uᴴ * B * U) i i := by
    rw [hσ_eq]
    calc (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ * B).trace
        = (Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * B * U)).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
          simp only [Matrix.mul_assoc]
      _ = ∑ i : d, (lam i : ℂ) * (Uᴴ * B * U) i i := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  have hdiag_le : ∀ i : d, ‖(Uᴴ * B * U) i i‖ ≤ ‖B‖ := by
    intro i
    let v : EuclideanSpace ℂ d := hσ.isHermitian.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hσ.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hval : (Uᴴ * B * U) i i = inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, PiLp.inner_apply, RCLike.inner_apply,
        Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.sum_mul,
        v, U, Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hval]
    calc ‖inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) B v)‖
        ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ * ‖v‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ v
      _ = ‖B‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hv_norm]; ring
  calc |(σ * B).trace.re|
      ≤ ‖(σ * B).trace‖ := Complex.abs_re_le_norm _
    _ = ‖∑ i : d, (lam i : ℂ) * (Uᴴ * B * U) i i‖ := by rw [htr_mul]
    _ ≤ ∑ i : d, ‖(lam i : ℂ) * (Uᴴ * B * U) i i‖ := norm_sum_le _ _
    _ = ∑ i : d, lam i * ‖(Uᴴ * B * U) i i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hσ.eigenvalues_nonneg i)]
    _ ≤ ∑ i : d, lam i * ‖B‖ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdiag_le i) (hσ.eigenvalues_nonneg i)
    _ = ‖B‖ * σ.trace.re := by rw [← Finset.sum_mul, htr_σ, mul_comm]

private lemma trace_re_nonneg_of_posSemidef {d : Type} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) : 0 ≤ σ.trace.re := by
  have hspec := hσ.isHermitian.spectral_theorem
  set U := (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  set lam := hσ.isHermitian.eigenvalues
  have hσ_eq : σ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hspec
  have h1 : σ.trace = ∑ i : d, (lam i : ℂ) := by
    rw [hσ_eq, Matrix.trace_mul_cycle,
      show Uᴴ * U = 1 from (Matrix.mem_unitaryGroup_iff').mp hσ.isHermitian.eigenvectorUnitary.2,
      Matrix.one_mul, Matrix.trace_diagonal]
  rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => hσ.eigenvalues_nonneg i

open scoped Matrix.Norms.L2Operator in
/-- L2 operator norm of `A ⊗ₖ B` when `A` is unitary (`Aᴴ * A = 1`): `‖A ⊗ₖ B‖ ≤ ‖B‖`. -/
lemma l2_opNorm_kronecker_of_unitary {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {A : Matrix d₁ d₁ ℂ} (hA : Aᴴ * A = 1) (B : Matrix d₂ d₂ ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖B‖ := by
  have h1 : ∀ C : Matrix d₂ d₂ ℂ, ‖(1 : Matrix d₁ d₁ ℂ) ⊗ₖ C‖ ≤ ‖C‖ := by
    intro C
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun x => ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix d₁ d₁ ℂ) ⊗ₖ C) x‖ ^ 2 ≤
        (‖C‖ * ‖x‖) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type,
        mul_pow, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      let xa : EuclideanSpace ℂ d₂ := WithLp.toLp 2 (fun b => x.ofLp (a, b))
      have hvec : ∀ b : d₂, (((1 : Matrix d₁ d₁ ℂ) ⊗ₖ C) *ᵥ x.ofLp) (a, b) =
          (C *ᵥ xa.ofLp) b := by
        intro b
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
          Matrix.one_apply, xa]
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'; simp [Ne.symm ha']
        · simp
      have hstep : ∑ b : d₂, ‖(((1 : Matrix d₁ d₁ ℂ) ⊗ₖ C) *ᵥ x.ofLp) (a, b)‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) C xa‖ ^ 2 := by
        simp_rw [hvec, EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
      rw [hstep, ← Finset.mul_sum]
      have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) C) xa
      rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
      have hsq2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) C xa‖ ^ 2 ≤ (‖C‖ * ‖xa‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      simpa only [mul_pow, EuclideanSpace.norm_sq_eq, xa] using hsq2
    change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix d₁ d₁ ℂ) ⊗ₖ C) x‖ ≤ ‖C‖ * ‖x‖
    nlinarith only [hsq, norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix d₁ d₁ ℂ) ⊗ₖ C) x),
      mul_nonneg (norm_nonneg C) (norm_nonneg x)]
  have hsq : ‖A ⊗ₖ B‖ ^ 2 ≤ ‖B‖ ^ 2 := by
    calc ‖A ⊗ₖ B‖ ^ 2
        = ‖(A ⊗ₖ B)ᴴ * (A ⊗ₖ B)‖ := by rw [sq, Matrix.l2_opNorm_conjTranspose_mul_self]
      _ = ‖(Aᴴ * A) ⊗ₖ (Bᴴ * B)‖ := by
          rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      _ = ‖(1 : Matrix d₁ d₁ ℂ) ⊗ₖ (Bᴴ * B)‖ := by rw [hA]
      _ ≤ ‖Bᴴ * B‖ := h1 (Bᴴ * B)
      _ = ‖B‖ ^ 2 := by rw [sq, Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith only [hsq, norm_nonneg (A ⊗ₖ B), norm_nonneg B]

/-- Single-qubit Pauli string supported at site `r : Fin N`. -/
def singleSpinPauli (N : ℕ) (r : Fin N) (p : Pauli1) : PauliString N :=
  Function.update (fun _ => .I) r p

/-- Single-qubit `Y` eigenvector ket `|±_Y⟩ = (|0⟩ ± i |1⟩) / √2` (`0 ↦ +1`, `1 ↦ -1`). -/
def yEigenKet (b : Qubit) : Ket Qubit where
  vec := fun q =>
    if q = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else (if b = 0 then Complex.I else -Complex.I) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
  normalized' := by
    have h1 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
        Real.sq_sqrt (by norm_num), one_div]
    have hI : ‖Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_mul, Complex.norm_I, one_mul, h1]
    have hnI : ‖(-Complex.I) * ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, h1]
    fin_cases b <;>
      simp only [Fin.sum_univ_two, ↓reduceIte, show (1 : Qubit) ≠ 0 by decide, h1] <;>
      norm_num

/-- Sign eigenvalue `±1` associated with `Qubit` outcome `0 ↦ +1, 1 ↦ -1`. -/
def qubitSign (b : Qubit) : ℝ :=
  if b = 0 then 1 else -1

private lemma complex_norm_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ = ∏ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, norm_mul, ih]

/-- `N`-qubit product `Y`-eigenbasis ket `⨂_r |s_r⟩_Y`. -/
def yEigenKetN (N : ℕ) (s : QubitVec N) : Ket (QubitVec N) where
  vec := fun x => ∏ r : Fin N, yEigenKet (s r) (x r)
  normalized' := by
    have hpow : ∀ x : QubitVec N,
        ‖∏ r : Fin N, yEigenKet (s r) (x r)‖ ^ 2 = ∏ r : Fin N, ‖yEigenKet (s r) (x r)‖ ^ 2 := by
      intro x; rw [complex_norm_prod, ← Finset.prod_pow]
    rw [Finset.sum_congr rfl fun x _ => hpow x]
    have h := (Fintype.prod_sum (fun (r : Fin N) (q : Qubit) =>
      ‖yEigenKet (s r) q‖ ^ 2)).symm
    have h1 : ∀ r : Fin N, ∑ q : Qubit, ‖yEigenKet (s r) q‖ ^ 2 = 1 :=
      fun r => (yEigenKet (s r)).normalized'
    simpa [Fintype.piFinset_univ, h1] using h

/-- `N`-qubit `|+⟩^{⊗ N}` probe input ket. -/
def ketPlusN (N : ℕ) : Ket (QubitVec N) where
  vec := fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N
  normalized' := by
    have h1 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N‖ ^ 2 = (1 / 2 : ℝ) ^ N := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm,
        pow_mul, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    rw [Finset.sum_congr rfl fun _ _ => h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      show Fintype.card Qubit = 2 from rfl, nsmul_eq_mul, one_div, inv_pow, Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)

/-- Single-qubit exponential `exp(α Y) = cosh α • 1 + sinh α • Y`. -/
def expAlphaY1 (α : ℝ) : Matrix Qubit Qubit ℂ :=
  (Real.cosh α : ℂ) • (1 : Matrix Qubit Qubit ℂ) +
    (Real.sinh α : ℂ) • (Qubit.Y : Matrix Qubit Qubit ℂ)

lemma expAlphaY1_spectral (α : ℝ) :
    expAlphaY1 α =
      ∑ b : Qubit, (Real.exp (α * qubitSign b) : ℂ) • (MState.pure (yEigenKet b)).m := by
  ext i j
  have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have h2c : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, h2]; push_cast; rfl
  have hcosh : (Real.cosh α : ℂ) = ((Real.exp α : ℂ) + (Real.exp (-α) : ℂ)) / 2 := by
    rw [Real.cosh_eq]; push_cast; ring
  have hsinh : (Real.sinh α : ℂ) = ((Real.exp α : ℂ) - (Real.exp (-α) : ℂ)) / 2 := by
    rw [Real.sinh_eq]; push_cast; ring
  have hket0 : ∀ b, yEigenKet b 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := fun _ => rfl
  have hket10 : yEigenKet 0 1 = Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
  have hket11 : yEigenKet 1 1 = (-Complex.I) * ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hY00 : (Qubit.Y : Matrix Qubit Qubit ℂ) 0 0 = 0 := rfl
  have hY01 : (Qubit.Y : Matrix Qubit Qubit ℂ) 0 1 = -Complex.I := rfl
  have hY10 : (Qubit.Y : Matrix Qubit Qubit ℂ) 1 0 = Complex.I := rfl
  have hY11 : (Qubit.Y : Matrix Qubit Qubit ℂ) 1 1 = 0 := rfl
  fin_cases i <;> fin_cases j
  · change (expAlphaY1 α) 0 0 =
        (∑ b : Qubit, (Real.exp (α * qubitSign b) : ℂ) • (MState.pure (yEigenKet b)).m) 0 0
    simp only [expAlphaY1, Fin.sum_univ_two, qubitSign, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.one_apply, MState.pure_apply, smul_eq_mul, ↓reduceIte,
      show (1 : Qubit) ≠ 0 by decide, mul_one, mul_neg_one, hket0, hY00, hcosh, hsinh,
      Complex.conj_ofReal]
    linear_combination -((Real.exp α : ℂ) + (Real.exp (-α) : ℂ)) * h2c
  · change (expAlphaY1 α) 0 1 =
        (∑ b : Qubit, (Real.exp (α * qubitSign b) : ℂ) • (MState.pure (yEigenKet b)).m) 0 1
    simp only [expAlphaY1, Fin.sum_univ_two, qubitSign, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.one_apply, MState.pure_apply, smul_eq_mul, ↓reduceIte,
      show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, mul_one, mul_neg_one,
      hket0, hket10, hket11, hY01, hcosh, hsinh, map_mul, map_neg,
      Complex.conj_ofReal, Complex.conj_I]
    linear_combination Complex.I * ((Real.exp α : ℂ) - (Real.exp (-α) : ℂ)) * h2c
  · change (expAlphaY1 α) 1 0 =
        (∑ b : Qubit, (Real.exp (α * qubitSign b) : ℂ) • (MState.pure (yEigenKet b)).m) 1 0
    simp only [expAlphaY1, Fin.sum_univ_two, qubitSign, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.one_apply, MState.pure_apply, smul_eq_mul, ↓reduceIte,
      show (1 : Qubit) ≠ 0 by decide, mul_one, mul_neg_one, hket0, hket10, hket11, hY10,
      hcosh, hsinh, Complex.conj_ofReal]
    linear_combination -Complex.I * ((Real.exp α : ℂ) - (Real.exp (-α) : ℂ)) * h2c
  · change (expAlphaY1 α) 1 1 =
        (∑ b : Qubit, (Real.exp (α * qubitSign b) : ℂ) • (MState.pure (yEigenKet b)).m) 1 1
    simp only [expAlphaY1, Fin.sum_univ_two, qubitSign, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.one_apply, MState.pure_apply, smul_eq_mul, ↓reduceIte,
      show (1 : Qubit) ≠ 0 by decide, mul_one, mul_neg_one, hket10, hket11, hY11, hcosh, hsinh,
      map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    have hprod : Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
        (1 / 2 : ℂ) := by
      calc Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))
          = -(Complex.I * Complex.I) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
        _ = (1 / 2 : ℂ) := by rw [hI2, h2c]; ring
    have hprod2 : -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
        (1 / 2 : ℂ) := by
      calc -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))
          = -(Complex.I * Complex.I) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
        _ = (1 / 2 : ℂ) := by rw [hI2, h2c]; ring
    linear_combination -((Real.exp α : ℂ) * hprod + (Real.exp (-α) : ℂ) * hprod2)

/-- Multi-qubit product exponential `E_spin(N, a) = ⨂_{r=1}^N exp((a / √N) Y_r)`. -/
def expYCircSpin (N : ℕ) (a : ℝ) : Matrix (QubitVec N) (QubitVec N) ℂ :=
  Matrix.of fun x y => ∏ r : Fin N, expAlphaY1 (a / Real.sqrt (N : ℝ)) (x r) (y r)

lemma expYCircSpin_herm (N : ℕ) (a : ℝ) : (expYCircSpin N a).IsHermitian := by
  have hY_herm : (Qubit.Y : Matrix Qubit Qubit ℂ)ᴴ = Qubit.Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qubit.Y]
  have h1 : (expAlphaY1 (a / Real.sqrt (N : ℝ))).IsHermitian := by
    unfold Matrix.IsHermitian expAlphaY1
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      hY_herm]
  ext x y
  rw [Matrix.conjTranspose_apply, expYCircSpin, Matrix.of_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  simpa [Matrix.conjTranspose_apply] using congrFun₂ h1 (x r) (y r)

lemma expYCircSpin_mul (N : ℕ) (a b : ℝ) :
    expYCircSpin N a * expYCircSpin N b = expYCircSpin N (a + b) := by
  have h1 : ∀ α β : ℝ, expAlphaY1 α * expAlphaY1 β = expAlphaY1 (α + β) := by
    intro α β
    have hY2 : (Qubit.Y : Matrix Qubit Qubit ℂ) * Qubit.Y = 1 := congrArg Subtype.val Qubit.Y_sq
    unfold expAlphaY1
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, hY2, Real.cosh_add, Real.sinh_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  ext x z
  simp only [Matrix.mul_apply, expYCircSpin, Matrix.of_apply]
  have hprod := (Fintype.prod_sum (fun (r : Fin N) (y : Qubit) =>
    expAlphaY1 (a / Real.sqrt (N : ℝ)) (x r) y *
      expAlphaY1 (b / Real.sqrt (N : ℝ)) y (z r))).symm
  have hrew : ∑ y : QubitVec N,
      (∏ r : Fin N, expAlphaY1 (a / Real.sqrt (N : ℝ)) (x r) (y r)) *
      (∏ r : Fin N, expAlphaY1 (b / Real.sqrt (N : ℝ)) (y r) (z r)) =
      ∏ r : Fin N, (expAlphaY1 (a / Real.sqrt (N : ℝ)) * expAlphaY1 (b / Real.sqrt (N : ℝ))) (x r) (z r) := by
    simp_rw [Matrix.mul_apply]
    rw [← hprod]
    refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
  rw [hrew]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [h1, ← add_div]

lemma expYCircSpin_zero (N : ℕ) : expYCircSpin N 0 = 1 := by
  ext x y
  simp only [expYCircSpin, Matrix.of_apply, zero_div, expAlphaY1, Real.cosh_zero, Real.sinh_zero,
    Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun hc => (h hc).elim)]
    have hex : ∃ r : Fin N, x r ≠ y r := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨r, hr⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right_iff.mpr (fun hc => (hr hc).elim))

lemma expYCircSpin_spectral (N : ℕ) (a : ℝ) :
    expYCircSpin N a =
      ∑ s : QubitVec N,
        (Real.exp (a * (∑ r : Fin N, qubitSign (s r)) / Real.sqrt (N : ℝ)) : ℂ) •
          (MState.pure (yEigenKetN N s)).m := by
  ext x y
  simp only [expYCircSpin, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    MState.pure_apply, yEigenKetN, smul_eq_mul]
  have h1 : ∀ r : Fin N,
      expAlphaY1 (a / Real.sqrt (N : ℝ)) (x r) (y r) =
        ∑ b : Qubit,
          (Real.exp ((a / Real.sqrt (N : ℝ)) * qubitSign b) : ℂ) *
            ((yEigenKet b (x r)) * star (yEigenKet b (y r))) := by
    intro r
    have hs := congrFun₂ (expAlphaY1_spectral (a / Real.sqrt (N : ℝ))) (x r) (y r)
    simpa [Matrix.sum_apply, Matrix.smul_apply, MState.pure_apply, smul_eq_mul] using hs
  simp_rw [h1]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  change (∏ r : Fin N, (Real.exp ((a / Real.sqrt (N : ℝ)) * qubitSign (s r)) : ℂ)) *
      ((∏ r : Fin N, yEigenKet (s r) (x r)) * ∏ r : Fin N, star (yEigenKet (s r) (y r))) =
    (Real.exp (a * (∑ r : Fin N, qubitSign (s r)) / Real.sqrt (N : ℝ)) : ℂ) *
      ((∏ r : Fin N, yEigenKet (s r) (x r)) * star (∏ r : Fin N, yEigenKet (s r) (y r)))
  rw [star_prod]
  congr 1
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  rw [← Finset.mul_sum, div_mul_eq_mul_div]

/-- `Y`-basis projective `POVM` on `N` spins (`spinYPOVM N`). -/
def spinYPOVM (N : ℕ) : POVM (QubitVec N) (QubitVec N) where
  mats := fun s => (MState.pure (yEigenKetN N s)).M
  nonneg := fun s => (MState.pure (yEigenKetN N s)).nonneg
  normalized := by
    ext x y
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    have h := congrFun₂ (expYCircSpin_spectral N 0) x y
    rw [expYCircSpin_zero] at h
    simp only [zero_mul, zero_div, Real.exp_zero, Complex.ofReal_one, one_smul] at h
    exact h.symm

/-- Conjugation identity on one spin:
    `exp(-α Y) Z exp(α Y) - exp(α Y) Z exp(-α Y) = -2 i sinh(2 α) X`. -/
lemma expAlphaY1_conj_Z_sub (α : ℝ) :
    expAlphaY1 (-α) * (Qubit.Z : Matrix Qubit Qubit ℂ) * expAlphaY1 α -
      expAlphaY1 α * (Qubit.Z : Matrix Qubit Qubit ℂ) * expAlphaY1 (-α) =
    (-2 * Complex.I * (Real.sinh (2 * α) : ℂ)) • (Qubit.X : Matrix Qubit Qubit ℂ) := by
  have hsinh2 : (Real.sinh (2 * α) : ℂ) = 2 * (Real.sinh α : ℂ) * (Real.cosh α : ℂ) := by
    rw [Real.sinh_two_mul]; push_cast; ring
  have hYZ : (Qubit.Y : Matrix Qubit Qubit ℂ) * Qubit.Z = Complex.I • (Qubit.X : Matrix Qubit Qubit ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hZY : (Qubit.Z : Matrix Qubit Qubit ℂ) * Qubit.Y = (-Complex.I) • (Qubit.X : Matrix Qubit Qubit ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
  unfold expAlphaY1
  simp only [Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    hYZ, hZY, hsinh2]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Multi-spin conjugation of `Z_r` by `exp(±(a/2) Y^∘)`. -/
lemma expYCircSpin_conj_Z_sub (N : ℕ) (a : ℝ) (r : Fin N) :
    expYCircSpin N (-a / 2) * pauliMat (singleSpinPauli N r .Z) * expYCircSpin N (a / 2) -
      expYCircSpin N (a / 2) * pauliMat (singleSpinPauli N r .Z) * expYCircSpin N (-a / 2) =
    (-2 * Complex.I * (Real.sinh (a / Real.sqrt (N : ℝ)) : ℂ)) •
      pauliMat (singleSpinPauli N r .X) := by
  have hmul2 : ∀ (A B : Fin N → Matrix Qubit Qubit ℂ),
      (Matrix.of fun (x y : QubitVec N) => ∏ k : Fin N, A k (x k) (y k)) *
      (Matrix.of fun (x y : QubitVec N) => ∏ k : Fin N, B k (x k) (y k)) =
      Matrix.of fun (x y : QubitVec N) => ∏ k : Fin N, (A k * B k) (x k) (y k) := by
    intro A B
    ext x z
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hp := (Fintype.prod_sum (fun (k : Fin N) (y : Qubit) =>
      A k (x k) y * B k y (z k))).symm
    rw [← hp]
    exact Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
  have hmul3 : ∀ (f g h : Fin N → Matrix Qubit Qubit ℂ),
      (Matrix.of fun (x y : QubitVec N) => ∏ k : Fin N, f k (x k) (y k)) *
      (Matrix.of fun (x y : QubitVec N) => ∏ k : Fin N, g k (x k) (y k)) *
      (Matrix.of fun (x y : QubitVec N) => ∏ k : Fin N, h k (x k) (y k)) =
      Matrix.of fun (x y : QubitVec N) => ∏ k : Fin N, (f k * g k * h k) (x k) (y k) := by
    intro f g h
    rw [hmul2 f g, hmul2 (fun k => f k * g k) h]
  have hE1 : ∀ α : ℝ, expAlphaY1 (-α) * expAlphaY1 α = 1 := by
    intro α
    have hY2 : (Qubit.Y : Matrix Qubit Qubit ℂ) * Qubit.Y = 1 := congrArg Subtype.val Qubit.Y_sq
    unfold expAlphaY1
    simp only [Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, add_mul, mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, hY2]
    have hc2 : (Real.cosh α : ℂ) ^ 2 - (Real.sinh α : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq α
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 : Matrix Qubit Qubit ℂ) i j * hc2
  have hE2 : ∀ α : ℝ, expAlphaY1 α * expAlphaY1 (-α) = 1 := by
    intro α; simpa [neg_neg] using hE1 (-α)
  set α := a / (2 * Real.sqrt (N : ℝ))
  have hα_neg : (-a / 2) / Real.sqrt (N : ℝ) = -α := by dsimp [α]; ring
  have hα_pos : (a / 2) / Real.sqrt (N : ℝ) = α := by dsimp [α]; ring
  have h2α : 2 * α = a / Real.sqrt (N : ℝ) := by dsimp [α]; ring
  have hpauli_of : ∀ P : PauliString N,
      pauliMat P = Matrix.of fun (x y : QubitVec N) => ∏ k : Fin N, pauli1Mat (P k) (x k) (y k) := by
    intro P; ext x y; exact pauliMat_apply P x y
  have hterm1 :
      expYCircSpin N (-a / 2) * pauliMat (singleSpinPauli N r .Z) * expYCircSpin N (a / 2) =
      Matrix.of fun x y =>
        ∏ k : Fin N,
          (if k = r then expAlphaY1 (-α) * (Qubit.Z : Matrix Qubit Qubit ℂ) * expAlphaY1 α
            else 1) (x k) (y k) := by
    rw [hpauli_of, expYCircSpin, expYCircSpin, hmul3]
    ext x y
    simp only [Matrix.of_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hα_neg, hα_pos]
    by_cases hkr : k = r
    · subst hkr; simp [singleSpinPauli, pauli1Mat]
    · simp [singleSpinPauli, hkr, pauli1Mat, hE1]
  have hterm2 :
      expYCircSpin N (a / 2) * pauliMat (singleSpinPauli N r .Z) * expYCircSpin N (-a / 2) =
      Matrix.of fun x y =>
        ∏ k : Fin N,
          (if k = r then expAlphaY1 α * (Qubit.Z : Matrix Qubit Qubit ℂ) * expAlphaY1 (-α)
            else 1) (x k) (y k) := by
    rw [hpauli_of, expYCircSpin, expYCircSpin, hmul3]
    ext x y
    simp only [Matrix.of_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hα_neg, hα_pos]
    by_cases hkr : k = r
    · subst hkr; simp [singleSpinPauli, pauli1Mat]
    · simp [singleSpinPauli, hkr, pauli1Mat, hE2]
  rw [hterm1, hterm2]
  ext x y
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, pauliMat_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
  have hrest1 : ∏ k ∈ Finset.univ.erase r,
      (if k = r then expAlphaY1 (-α) * (Qubit.Z : Matrix Qubit Qubit ℂ) * expAlphaY1 α else 1) (x k) (y k) =
      ∏ k ∈ Finset.univ.erase r, (1 : Matrix Qubit Qubit ℂ) (x k) (y k) :=
    Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
  have hrest2 : ∏ k ∈ Finset.univ.erase r,
      (if k = r then expAlphaY1 α * (Qubit.Z : Matrix Qubit Qubit ℂ) * expAlphaY1 (-α) else 1) (x k) (y k) =
      ∏ k ∈ Finset.univ.erase r, (1 : Matrix Qubit Qubit ℂ) (x k) (y k) :=
    Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
  have hrest3 : ∏ k ∈ Finset.univ.erase r, pauli1Mat (singleSpinPauli N r .X k) (x k) (y k) =
      ∏ k ∈ Finset.univ.erase r, (1 : Matrix Qubit Qubit ℂ) (x k) (y k) :=
    Finset.prod_congr rfl fun k hk => by simp [singleSpinPauli, (Finset.mem_erase.mp hk).1, pauli1Mat]
  rw [hrest1, hrest2, hrest3, ← sub_mul, ← mul_assoc]
  simp only [↓reduceIte, singleSpinPauli, Function.update_self, pauli1Mat]
  congr 1
  have hsub := congrFun₂ (expAlphaY1_conj_Z_sub α) (x r) (y r)
  rw [h2α] at hsub
  simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hsub

open scoped Matrix.Norms.L2Operator in
/-- **`N`-Spin Sub-Gaussian MGF ODE & Tail Bound (`sec_estimator.tex:279–285`)**:
    On `QubitVec N × d_rest` starting from `ρ₀ = |+⟩⟨+|^{⊗ N} ⊗ ρ_rest`, evolve to time `1`
    under `H = H_comm + (u / √N) ∑_{r=1}^N Z_r ⊗ R_r` where `H_comm` commutes with `exp((a/2) Y^∘) ⊗ I`,
    `u ≥ 0`, and `‖R_r‖ ≤ 1 / 2`. Let `M(t) = Re Tr(ρ_t (exp(a Y^∘) ⊗ I))`. Then:
    1. `M(0) = (cosh(a / √N))^N ≤ exp(a^2 / 2)`;
    2. `|M'(t)| ≤ u √N |sinh(a / √N)| M(t)` for all `t ∈ ℝ`;
    3. `M(1) ≤ exp(a^2 / 2 + u √N |sinh(a / √N)|)`;
    4. Measuring `Y` on all `N` spins of `ρ₁` gives `Y_i = (1 / √N) ∑_r s_r` obeying
       `Pr[|Y_i| ≥ x] ≤ 2 exp(-3 x^2 / 8 + u x)` for all `x ≥ 0`. -/
theorem n_spin_subgaussian_mgf {N : ℕ} (hN : 0 < N)
    {d_rest : Type} [Fintype d_rest] [DecidableEq d_rest]
    (ρ_rest : MState d_rest) (u : ℝ) (hu : 0 ≤ u)
    (H_comm : HermitianMat (QubitVec N × d_rest) ℂ)
    (R : Fin N → HermitianMat d_rest ℂ) (hR : ∀ r : Fin N, ‖(R r).mat‖ ≤ 1 / 2)
    (hcomm : ∀ a : ℝ,
      (expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ)) * H_comm.mat =
        H_comm.mat * (expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ))) :
    let H : HermitianMat (QubitVec N × d_rest) ℂ :=
      H_comm + (u / Real.sqrt (N : ℝ)) •
        ∑ r : Fin N, (pauliHerm (singleSpinPauli N r .Z)).kronecker (R r)
    let ρ₀ : MState (QubitVec N × d_rest) := (MState.pure (ketPlusN N)) ⊗ᴹ ρ_rest
    let M : ℝ → ℝ → ℝ := fun a t =>
      ((heis H t (expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ))) * ρ₀.m).trace.re
    -- (1) Initial MGF bound M(a, 0) ≤ exp(a^2 / 2)
    (∀ a : ℝ, M a 0 ≤ Real.exp (a ^ 2 / 2)) ∧
    -- (2) MGF ODE bound |d/dt M(a, t)| ≤ u √N |sinh(a / √N)| M(a, t)
    (∀ a t : ℝ, ∃ dM : ℝ, HasDerivAt (M a) dM t ∧
      |dM| ≤ u * Real.sqrt (N : ℝ) * |Real.sinh (a / Real.sqrt (N : ℝ))| * M a t) ∧
    -- (3) Time-1 MGF bound
    (∀ a : ℝ, M a 1 ≤ Real.exp (a ^ 2 / 2 + u * Real.sqrt (N : ℝ) * |Real.sinh (a / Real.sqrt (N : ℝ))|)) ∧
    -- (4) Sub-Gaussian tail bound for Y-basis measurement outcome Y_i = (∑_r s_r) / √N
    (let U₁ : Matrix.unitaryGroup (QubitVec N × d_rest) ℂ :=
        ⟨unitaryEvol H 1, unitaryEvol_unitary H 1⟩
      let ρ₁_spins : MState (QubitVec N) := (ρ₀.uConj U₁).traceRight
      let ySum : QubitVec N → ℝ := fun s => (∑ r : Fin N, qubitSign (s r)) / Real.sqrt (N : ℝ)
      ∀ x : ℝ, 0 ≤ x →
        probEvent ((spinYPOVM N).measure ρ₁_spins) (fun s => x ≤ |ySum s|) ≤
          2 * Real.exp (-3 * x ^ 2 / 8 + u * x)) := by
  intro H ρ₀ M
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hE_full_mul : ∀ a b : ℝ,
      (expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ)) *
        (expYCircSpin N b ⊗ₖ (1 : Matrix d_rest d_rest ℂ)) =
      expYCircSpin N (a + b) ⊗ₖ (1 : Matrix d_rest d_rest ℂ) := by
    intro a b
    rw [← Matrix.mul_kronecker_mul, expYCircSpin_mul, Matrix.mul_one]
  have hE_full_herm : ∀ a : ℝ,
      (expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ))ᴴ =
        expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ) := by
    intro a
    rw [Matrix.conjTranspose_kronecker, expYCircSpin_herm N a, Matrix.conjTranspose_one]
  -- Positivity of σ_t = E(a/2) U(t) ρ₀ U(t)ᴴ E(a/2) and trace identity Tr(σ_t) = M(a, t)
  have hσ_psd : ∀ a t : ℝ,
      let Ehalf := expYCircSpin N (a / 2) ⊗ₖ (1 : Matrix d_rest d_rest ℂ)
      let ρt := unitaryEvol H t * ρ₀.m * (unitaryEvol H t)ᴴ
      (Ehalf * ρt * Ehalf).PosSemidef ∧ (Ehalf * ρt * Ehalf).trace.re = M a t := by
    intro a t Ehalf ρt
    have hρt_psd : ρt.PosSemidef := by
      simpa [ρt] using ρ₀.psd.mul_mul_conjTranspose_same (unitaryEvol H t)
    have hpsd : (Ehalf * ρt * Ehalf).PosSemidef := by
      have hEq : Ehalf * ρt * Ehalf = Ehalf * ρt * Ehalfᴴ := by rw [hE_full_herm (a / 2)]
      rw [hEq]
      exact hρt_psd.mul_mul_conjTranspose_same Ehalf
    have htr : (Ehalf * ρt * Ehalf).trace.re = M a t := by
      dsimp only [M]
      apply congrArg Complex.re
      have hEa : Ehalf * Ehalf = expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ) := by
        dsimp [Ehalf]; rw [hE_full_mul]; ring_nf
      calc (Ehalf * ρt * Ehalf).trace
          = (Ehalf * (Ehalf * ρt)).trace := Matrix.trace_mul_comm _ _
        _ = ((Ehalf * Ehalf) * ρt).trace := by rw [← Matrix.mul_assoc]
        _ = ((expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ)) *
              (unitaryEvol H t * ρ₀.m * (unitaryEvol H t)ᴴ)).trace := by rw [hEa]
        _ = ((unitaryEvol H t)ᴴ *
              ((expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ)) *
                (unitaryEvol H t * ρ₀.m))).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((heis H t (expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ))) * ρ₀.m).trace := by
            unfold heis; simp only [Matrix.mul_assoc]
    exact ⟨hpsd, htr⟩
  -- (1) Initial MGF M(a, 0) ≤ exp(a^2 / 2)
  have hM0 : ∀ a : ℝ, M a 0 ≤ Real.exp (a ^ 2 / 2) := by
    intro a
    have hM0_eq : M a 0 = (Real.cosh (a / Real.sqrt (N : ℝ))) ^ N := by
      have htr : ((heis H 0 (expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ))) * ρ₀.m).trace =
          ((expYCircSpin N a * (MState.pure (ketPlusN N)).m).trace) * ρ_rest.m.trace := by
        rw [heis_zero]
        change ((expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ)) *
          ((MState.pure (ketPlusN N)).m ⊗ₖ ρ_rest.m)).trace = _
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker]
      have hspin : (expYCircSpin N a * (MState.pure (ketPlusN N)).m).trace =
          ((Real.cosh (a / Real.sqrt (N : ℝ)) : ℂ) ^ N) := by
        have h1 : ∀ α : ℝ,
            ∑ x : Qubit, ∑ y : Qubit, expAlphaY1 α x y * ((1 / 2 : ℂ)) = (Real.cosh α : ℂ) := by
          intro α
          simp [Fin.sum_univ_two, expAlphaY1, Qubit.Y]; ring
        have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
          have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
            rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
          rw [← Complex.ofReal_mul, hr]; push_cast; rfl
        have hpure : ∀ y x : QubitVec N,
            (MState.pure (ketPlusN N)).m y x =
              ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N := by
          intro y x
          change ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N * star (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ N) = _
          rw [Complex.star_def, map_pow, Complex.conj_ofReal]
        have hpow : ∀ x y : QubitVec N,
            expYCircSpin N a x y * (MState.pure (ketPlusN N)).m y x =
            ∏ r : Fin N, expAlphaY1 (a / Real.sqrt (N : ℝ)) (x r) (y r) * (1 / 2 : ℂ) := by
          intro x y
          rw [hpure, expYCircSpin, Matrix.of_apply, ← mul_pow, h2, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc (expYCircSpin N a * (MState.pure (ketPlusN N)).m).trace
            = ∑ x : QubitVec N, ∑ y : QubitVec N,
                expYCircSpin N a x y * (MState.pure (ketPlusN N)).m y x := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          _ = ∑ x : QubitVec N, ∑ y : QubitVec N,
                ∏ r : Fin N, expAlphaY1 (a / Real.sqrt (N : ℝ)) (x r) (y r) * (1 / 2 : ℂ) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hpow x y
          _ = ∏ r : Fin N, ∑ q : Qubit × Qubit,
                expAlphaY1 (a / Real.sqrt (N : ℝ)) q.1 q.2 * (1 / 2 : ℂ) := by
              rw [Fintype.prod_sum]
              have hpair : ∑ x : QubitVec N, ∑ y : QubitVec N,
                  ∏ r : Fin N, expAlphaY1 (a / Real.sqrt (N : ℝ)) (x r) (y r) * (1 / 2 : ℂ) =
                  ∑ p : QubitVec N × QubitVec N,
                    ∏ r : Fin N, expAlphaY1 (a / Real.sqrt (N : ℝ)) (p.1 r) (p.2 r) * (1 / 2 : ℂ) :=
                (Fintype.sum_prod_type (fun p : QubitVec N × QubitVec N =>
                  ∏ r : Fin N, expAlphaY1 (a / Real.sqrt (N : ℝ)) (p.1 r) (p.2 r) * (1 / 2 : ℂ))).symm
              rw [hpair]
              let e : (QubitVec N × QubitVec N) ≃ (Fin N → Qubit × Qubit) :=
                { toFun := fun p r => (p.1 r, p.2 r)
                  invFun := fun f => (fun r => (f r).1, fun r => (f r).2)
                  left_inv := fun ⟨_, _⟩ => rfl
                  right_inv := fun _ => rfl }
              exact Fintype.sum_equiv e _ _ (fun _ => rfl)
          _ = (Real.cosh (a / Real.sqrt (N : ℝ)) : ℂ) ^ N := by
              have heach : ∀ r : Fin N, ∑ q : Qubit × Qubit,
                  expAlphaY1 (a / Real.sqrt (N : ℝ)) q.1 q.2 * (1 / 2 : ℂ) =
                  (Real.cosh (a / Real.sqrt (N : ℝ)) : ℂ) := by
                intro r; rw [Fintype.sum_prod_type]; exact h1 _
              rw [Finset.prod_congr rfl fun r _ => heach r, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin]
      dsimp [M]
      rw [htr, hspin, ρ_rest.tr', mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hM0_eq]
    calc (Real.cosh (a / Real.sqrt (N : ℝ))) ^ N
        ≤ (Real.exp ((a / Real.sqrt (N : ℝ)) ^ 2 / 2)) ^ N :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_half_sq _) N
      _ = Real.exp ((N : ℝ) * ((a / Real.sqrt (N : ℝ)) ^ 2 / 2)) := (Real.exp_nat_mul _ N).symm
      _ = Real.exp (a ^ 2 / 2) := by
          congr 1
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          field_simp [(Nat.cast_pos.mpr hN).ne']
  -- (2) MGF ODE bound
  have hODE : ∀ a t : ℝ, ∃ dM : ℝ, HasDerivAt (M a) dM t ∧
      |dM| ≤ u * Real.sqrt (N : ℝ) * |Real.sinh (a / Real.sqrt (N : ℝ))| * M a t := by
    intro a t
    set Ea := expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ)
    set Ehalf := expYCircSpin N (a / 2) ⊗ₖ (1 : Matrix d_rest d_rest ℂ)
    set Eneg := expYCircSpin N (-a / 2) ⊗ₖ (1 : Matrix d_rest d_rest ℂ)
    -- Differentiate M a s = Re Tr(heis H s Ea * ρ₀.m) via heis_deriv
    let Llin : Matrix (QubitVec N × d_rest) (QubitVec N × d_rest) ℂ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A => (A * ρ₀.m).trace.re
          map_add' := fun A B => by simp [add_mul, Matrix.trace_add]
          map_smul' := fun r A => by
            simp only [RingHom.id_apply, smul_eq_mul, Complex.real_smul, Matrix.smul_mul,
              Matrix.trace_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero] }
    have hderiv : HasDerivAt (M a)
        (Llin (Complex.I • (H.mat * heis H t Ea - heis H t Ea * H.mat))) t := by
      exact Llin.hasFDerivAt.comp_hasDerivAt t (heis_deriv H t Ea)
    refine ⟨Llin (Complex.I • (H.mat * heis H t Ea - heis H t Ea * H.mat)), hderiv, ?_⟩
    -- Rewrite dM = Re Tr(σ_t * B_conj) where B_conj = i (Eneg H Ehalf - Ehalf H Eneg)
    set ρt := unitaryEvol H t * ρ₀.m * (unitaryEvol H t)ᴴ
    set Bconj : Matrix (QubitVec N × d_rest) (QubitVec N × d_rest) ℂ :=
      Complex.I • (Eneg * H.mat * Ehalf - Ehalf * H.mat * Eneg)
    have hE_inv1 : Ehalf * Eneg = 1 := by
      dsimp [Ehalf, Eneg]; rw [hE_full_mul]
      have : a / 2 + -a / 2 = 0 := by ring
      rw [this, expYCircSpin_zero, Matrix.one_kronecker_one]
    have hE_inv2 : Eneg * Ehalf = 1 := by
      dsimp [Ehalf, Eneg]; rw [hE_full_mul]
      have : -a / 2 + a / 2 = 0 := by ring
      rw [this, expYCircSpin_zero, Matrix.one_kronecker_one]
    have hE_sq : Ehalf * Ehalf = Ea := by
      dsimp [Ehalf, Ea]; rw [hE_full_mul]; ring_nf
    have hdM_eq : Llin (Complex.I • (H.mat * heis H t Ea - heis H t Ea * H.mat)) =
        ((Ehalf * ρt * Ehalf) * Bconj).trace.re := by
      change ((Complex.I • (H.mat * heis H t Ea - heis H t Ea * H.mat)) * ρ₀.m).trace.re = _
      apply congrArg Complex.re
      have hcommU : unitaryEvol H t * H.mat = H.mat * unitaryEvol H t := unitaryEvol_comm_H H t
      have hcommUH : (unitaryEvol H t)ᴴ * H.mat = H.mat * (unitaryEvol H t)ᴴ := by
        rw [unitaryEvol_conjTranspose]; exact unitaryEvol_comm_H H (-t)
      have h1 : (H.mat * heis H t Ea * ρ₀.m).trace = (ρt * (H.mat * Ea)).trace := by
        unfold heis ρt
        calc (H.mat * ((unitaryEvol H t)ᴴ * Ea * unitaryEvol H t) * ρ₀.m).trace
            = (((unitaryEvol H t)ᴴ * H.mat) * (Ea * (unitaryEvol H t * ρ₀.m))).trace := by
              rw [hcommUH]; simp only [Matrix.mul_assoc]
          _ = ((unitaryEvol H t)ᴴ * ((H.mat * Ea) * (unitaryEvol H t * ρ₀.m))).trace := by
              simp only [Matrix.mul_assoc]
          _ = (((H.mat * Ea) * (unitaryEvol H t * ρ₀.m)) * (unitaryEvol H t)ᴴ).trace :=
              Matrix.trace_mul_comm _ _
          _ = ((H.mat * Ea) * (unitaryEvol H t * ρ₀.m * (unitaryEvol H t)ᴴ)).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((unitaryEvol H t * ρ₀.m * (unitaryEvol H t)ᴴ) * (H.mat * Ea)).trace :=
              Matrix.trace_mul_comm _ _
      have h2 : (heis H t Ea * H.mat * ρ₀.m).trace = (ρt * (Ea * H.mat)).trace := by
        unfold heis ρt
        calc ((unitaryEvol H t)ᴴ * Ea * unitaryEvol H t * H.mat * ρ₀.m).trace
            = ((unitaryEvol H t)ᴴ * (Ea * ((unitaryEvol H t * H.mat) * ρ₀.m))).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((unitaryEvol H t)ᴴ * ((Ea * H.mat) * (unitaryEvol H t * ρ₀.m))).trace := by
              rw [hcommU]; simp only [Matrix.mul_assoc]
          _ = (((Ea * H.mat) * (unitaryEvol H t * ρ₀.m)) * (unitaryEvol H t)ᴴ).trace :=
              Matrix.trace_mul_comm _ _
          _ = ((Ea * H.mat) * (unitaryEvol H t * ρ₀.m * (unitaryEvol H t)ᴴ)).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((unitaryEvol H t * ρ₀.m * (unitaryEvol H t)ᴴ) * (Ea * H.mat)).trace :=
              Matrix.trace_mul_comm _ _
      have h3 : (ρt * (H.mat * Ea - Ea * H.mat)).trace =
          ((Ehalf * ρt * Ehalf) * (Eneg * H.mat * Ehalf - Ehalf * H.mat * Eneg)).trace := by
        have hA : (Ehalf * ρt * Ehalf * (Eneg * H.mat * Ehalf)).trace = (ρt * (H.mat * Ea)).trace := by
          calc (Ehalf * ρt * Ehalf * (Eneg * H.mat * Ehalf)).trace
              = (Ehalf * (ρt * ((Ehalf * Eneg) * H.mat) * Ehalf)).trace := by
                simp only [Matrix.mul_assoc]
            _ = (Ehalf * (ρt * H.mat * Ehalf)).trace := by rw [hE_inv1, Matrix.one_mul]
            _ = (ρt * H.mat * Ehalf * Ehalf).trace := Matrix.trace_mul_comm _ _
            _ = (ρt * (H.mat * (Ehalf * Ehalf))).trace := by simp only [Matrix.mul_assoc]
            _ = (ρt * (H.mat * Ea)).trace := by rw [hE_sq]
        have hB : (Ehalf * ρt * Ehalf * (Ehalf * H.mat * Eneg)).trace = (ρt * (Ea * H.mat)).trace := by
          calc (Ehalf * ρt * Ehalf * (Ehalf * H.mat * Eneg)).trace
              = (Ehalf * ρt * (Ehalf * Ehalf) * H.mat * Eneg).trace := by
                simp only [Matrix.mul_assoc]
            _ = (Eneg * (Ehalf * ρt * Ea * H.mat)).trace := by
                rw [hE_sq]; exact Matrix.trace_mul_comm _ _
            _ = ((Eneg * Ehalf) * ρt * Ea * H.mat).trace := by simp only [Matrix.mul_assoc]
            _ = (ρt * (Ea * H.mat)).trace := by
                rw [hE_inv2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub, hA, hB]
      calc ((Complex.I • (H.mat * heis H t Ea - heis H t Ea * H.mat)) * ρ₀.m).trace
          = Complex.I * ((H.mat * heis H t Ea * ρ₀.m).trace - (heis H t Ea * H.mat * ρ₀.m).trace) := by
            rw [Matrix.smul_mul, Matrix.trace_smul, sub_mul, Matrix.trace_sub, smul_eq_mul]
        _ = Complex.I * (ρt * (H.mat * Ea - Ea * H.mat)).trace := by
            rw [h1, h2, Matrix.mul_sub, Matrix.trace_sub]
        _ = ((Ehalf * ρt * Ehalf) * Bconj).trace := by
            rw [h3]; simp [Bconj, Matrix.trace_smul]
    -- Compute Bconj explicitly: Bconj = (2 u / √N) sinh(a / √N) ∑_r (X_r ⊗ R_r)
    have hBconj_eq : Bconj =
        ((2 * u / Real.sqrt (N : ℝ) * Real.sinh (a / Real.sqrt (N : ℝ)) : ℝ) : ℂ) •
          ∑ r : Fin N, pauliMat (singleSpinPauli N r .X) ⊗ₖ (R r).mat := by
      have hHmat : H.mat = H_comm.mat +
          ((u / Real.sqrt (N : ℝ) : ℝ) : ℂ) •
            ∑ r : Fin N, pauliMat (singleSpinPauli N r .Z) ⊗ₖ (R r).mat := by
        dsimp only [H]
        rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
        ext i j
        simp only [HermitianMat.kronecker, HermitianMat.mat_mk, pauliHerm_mat, Matrix.add_apply,
          Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      have hcomm_cancel : Eneg * H_comm.mat * Ehalf - Ehalf * H_comm.mat * Eneg = 0 := by
        have h1 : Eneg * H_comm.mat * Ehalf = H_comm.mat := by
          rw [hcomm (-a / 2), Matrix.mul_assoc, hE_inv2, Matrix.mul_one]
        have h2 : Ehalf * H_comm.mat * Eneg = H_comm.mat := by
          rw [hcomm (a / 2), Matrix.mul_assoc, hE_inv1, Matrix.mul_one]
        rw [h1, h2, sub_self]
      have hsub_kron : ∀ (A B : Matrix (QubitVec N) (QubitVec N) ℂ) (C : Matrix d_rest d_rest ℂ),
          A ⊗ₖ C - B ⊗ₖ C = (A - B) ⊗ₖ C := by
        intro A B C; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]; ring
      have hsum_conj :
          Eneg * (∑ r : Fin N, pauliMat (singleSpinPauli N r .Z) ⊗ₖ (R r).mat) * Ehalf -
          Ehalf * (∑ r : Fin N, pauliMat (singleSpinPauli N r .Z) ⊗ₖ (R r).mat) * Eneg =
          (-2 * Complex.I * (Real.sinh (a / Real.sqrt (N : ℝ)) : ℂ)) •
            ∑ r : Fin N, pauliMat (singleSpinPauli N r .X) ⊗ₖ (R r).mat := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [Eneg, Ehalf]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, hsub_kron,
          expYCircSpin_conj_Z_sub N a r, Matrix.smul_kronecker]
      dsimp [Bconj]
      rw [hHmat]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hsplit : (Eneg * H_comm.mat * Ehalf +
          ((u / Real.sqrt (N : ℝ) : ℝ) : ℂ) •
            (Eneg * (∑ r : Fin N, pauliMat (singleSpinPauli N r .Z) ⊗ₖ (R r).mat) * Ehalf)) -
          (Ehalf * H_comm.mat * Eneg +
          ((u / Real.sqrt (N : ℝ) : ℝ) : ℂ) •
            (Ehalf * (∑ r : Fin N, pauliMat (singleSpinPauli N r .Z) ⊗ₖ (R r).mat) * Eneg)) =
          (Eneg * H_comm.mat * Ehalf - Ehalf * H_comm.mat * Eneg) +
          ((u / Real.sqrt (N : ℝ) : ℝ) : ℂ) •
            (Eneg * (∑ r : Fin N, pauliMat (singleSpinPauli N r .Z) ⊗ₖ (R r).mat) * Ehalf -
             Ehalf * (∑ r : Fin N, pauliMat (singleSpinPauli N r .Z) ⊗ₖ (R r).mat) * Eneg) := by
        rw [smul_sub]; abel
      rw [hsplit, hcomm_cancel, zero_add, hsum_conj, smul_smul, smul_smul]
      congr 1
      change Complex.I * ((u / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
          (-2 * Complex.I * (Real.sinh (a / Real.sqrt (N : ℝ)) : ℂ)) =
        ((2 * u / Real.sqrt (N : ℝ) * Real.sinh (a / Real.sqrt (N : ℝ)) : ℝ) : ℂ)
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hcast : ((2 * u / Real.sqrt (N : ℝ) * Real.sinh (a / Real.sqrt (N : ℝ)) : ℝ) : ℂ) =
          2 * ((u / Real.sqrt (N : ℝ) : ℝ) : ℂ) * (Real.sinh (a / Real.sqrt (N : ℝ)) : ℂ) := by
        rw [Complex.ofReal_mul, show 2 * u / Real.sqrt (N : ℝ) = 2 * (u / Real.sqrt (N : ℝ)) by ring,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [hcast]
      linear_combination -2 * ((u / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        (Real.sinh (a / Real.sqrt (N : ℝ)) : ℂ) * hI2
    -- Operator norm bound on Bconj
    have hBconj_norm : ‖Bconj‖ ≤ u * Real.sqrt (N : ℝ) * |Real.sinh (a / Real.sqrt (N : ℝ))| := by
      rw [hBconj_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hsum_norm : ‖∑ r : Fin N, pauliMat (singleSpinPauli N r .X) ⊗ₖ (R r).mat‖ ≤ (N : ℝ) / 2 := by
        calc ‖∑ r : Fin N, pauliMat (singleSpinPauli N r .X) ⊗ₖ (R r).mat‖
            ≤ ∑ r : Fin N, ‖pauliMat (singleSpinPauli N r .X) ⊗ₖ (R r).mat‖ := norm_sum_le _ _
          _ ≤ ∑ r : Fin N, ‖(R r).mat‖ := by
              refine Finset.sum_le_sum fun r _ => l2_opNorm_kronecker_of_unitary ?_ (R r).mat
              rw [show (pauliMat (singleSpinPauli N r .X))ᴴ = pauliMat (singleSpinPauli N r .X) from
                pauliMat_hermitian _, pauliMat_sq_one]
          _ ≤ ∑ _r : Fin N, (1 / 2 : ℝ) := Finset.sum_le_sum fun r _ => hR r
          _ = (N : ℝ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have habs : |2 * u / Real.sqrt (N : ℝ) * Real.sinh (a / Real.sqrt (N : ℝ))| =
          (2 * u / Real.sqrt (N : ℝ)) * |Real.sinh (a / Real.sqrt (N : ℝ))| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      rw [habs]
      calc (2 * u / Real.sqrt (N : ℝ)) * |Real.sinh (a / Real.sqrt (N : ℝ))| *
              ‖∑ r : Fin N, pauliMat (singleSpinPauli N r .X) ⊗ₖ (R r).mat‖
          ≤ (2 * u / Real.sqrt (N : ℝ)) * |Real.sinh (a / Real.sqrt (N : ℝ))| * ((N : ℝ) / 2) := by
            gcongr
        _ = u * Real.sqrt (N : ℝ) * |Real.sinh (a / Real.sqrt (N : ℝ))| := by
            have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
            field_simp [hsqrtN_pos.ne']
            rw [hsq]; ring
    obtain ⟨hpsd, htr⟩ := hσ_psd a t
    rw [hdM_eq]
    have htr_nn : 0 ≤ (Ehalf * ρt * Ehalf).trace.re := trace_re_nonneg_of_posSemidef hpsd
    have hM_nn : 0 ≤ M a t := htr ▸ htr_nn
    calc |(Ehalf * ρt * Ehalf * Bconj).trace.re|
        ≤ ‖Bconj‖ * (Ehalf * ρt * Ehalf).trace.re := abs_re_trace_psd_mul_le hpsd Bconj
      _ = ‖Bconj‖ * M a t := by rw [htr]
      _ ≤ u * Real.sqrt (N : ℝ) * |Real.sinh (a / Real.sqrt (N : ℝ))| * M a t :=
          mul_le_mul_of_nonneg_right hBconj_norm hM_nn
  -- (3) Time-1 MGF bound by Grönwall
  have hM1 : ∀ a : ℝ,
      M a 1 ≤ Real.exp (a ^ 2 / 2 + u * Real.sqrt (N : ℝ) * |Real.sinh (a / Real.sqrt (N : ℝ))|) := by
    intro a
    set L := u * Real.sqrt (N : ℝ) * |Real.sinh (a / Real.sqrt (N : ℝ))|
    let g : ℝ → ℝ := fun t => Real.exp (-L * t) * M a t
    have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
      have hg_deriv : ∀ t : ℝ, ∃ dM, HasDerivAt (M a) dM t ∧ |dM| ≤ L * M a t := hODE a
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      · intro t _
        obtain ⟨_, hd, _⟩ := hg_deriv t
        exact (((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (-L))).continuousAt.continuousWithinAt.mul
          hd.continuousAt.continuousWithinAt)
      · intro t _
        obtain ⟨_, hd, _⟩ := hg_deriv t
        exact (((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (-L))).mul
          hd).differentiableAt.differentiableWithinAt
      · intro t _
        obtain ⟨dM, hdM, hbd⟩ := hg_deriv t
        have he : HasDerivAt (fun s => Real.exp (-L * s)) ((-L) * Real.exp (-L * t)) t := by
          have := ((hasDerivAt_id t).const_mul (-L)).exp
          simpa [mul_comm] using this
        have hg_d : HasDerivAt g (((-L) * Real.exp (-L * t)) * M a t + Real.exp (-L * t) * dM) t :=
          he.mul hdM
        rw [hg_d.deriv]
        have hdM_le : dM ≤ L * M a t := (abs_le.mp hbd).2
        have hexp_pos : 0 < Real.exp (-L * t) := Real.exp_pos _
        nlinarith
    have hle := hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp [g] at hle
    simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at hle
    have hM1_le : M a 1 ≤ Real.exp L * M a 0 := by
      have := mul_le_mul_of_nonneg_left hle (Real.exp_pos L).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    calc M a 1
        ≤ Real.exp L * M a 0 := hM1_le
      _ ≤ Real.exp L * Real.exp (a ^ 2 / 2) := mul_le_mul_of_nonneg_left (hM0 a) (Real.exp_pos L).le
      _ = Real.exp (a ^ 2 / 2 + L) := by rw [← Real.exp_add, add_comm]
  refine ⟨hM0, hODE, hM1, ?_⟩
  -- (4) Tail bound via Chernoff on the Y-basis POVM measurement of ρ₁_spins
  intro U₁ ρ₁_spins ySum x hx
  have hM1_eq_expect : ∀ a : ℝ,
      probExpect ((spinYPOVM N).measure ρ₁_spins) (fun s => Real.exp (a * ySum s)) = M a 1 := by
    intro a
    unfold probExpect
    have hmeas : ∀ s : QubitVec N,
        (((spinYPOVM N).measure ρ₁_spins) s : ℝ) =
          ((MState.pure (yEigenKetN N s)).m * ρ₁_spins.m).trace.re := by
      intro s
      change ⟪(spinYPOVM N).mats s, ρ₁_spins.M⟫ = _
      rw [HermitianMat.inner_eq_re_trace]
      rfl
    simp_rw [hmeas]
    have htrace_eq : ∀ s : QubitVec N,
        ((MState.pure (yEigenKetN N s)).m * ρ₁_spins.m).trace.re * Real.exp (a * ySum s) =
        (((Real.exp (a * ySum s) : ℂ) • (MState.pure (yEigenKetN N s)).m) * ρ₁_spins.m).trace.re := by
      intro s
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
    simp_rw [htrace_eq]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
    have hspec : ∑ s : QubitVec N, (Real.exp (a * ySum s) : ℂ) • (MState.pure (yEigenKetN N s)).m =
        expYCircSpin N a := by
      rw [expYCircSpin_spectral N a]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp [ySum]; rw [mul_div_assoc]
    rw [hspec]
    -- Re Tr(expYCircSpin N a * (ρ₀.uConj U₁).traceRight.m) = M a 1
    dsimp only [M, ρ₁_spins, U₁, heis]
    apply congrArg Complex.re
    have hptr : (expYCircSpin N a * (ρ₀.uConj ⟨unitaryEvol H 1, unitaryEvol_unitary H 1⟩).traceRight.m).trace =
        ((expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ)) *
          (ρ₀.uConj ⟨unitaryEvol H 1, unitaryEvol_unitary H 1⟩).m).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      change ∑ i : QubitVec N, ∑ j : QubitVec N,
          expYCircSpin N a i j *
            ∑ k : d_rest, (ρ₀.uConj ⟨unitaryEvol H 1, unitaryEvol_unitary H 1⟩).m (j, k) (i, k) = _
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · simp
    rw [hptr]
    change ((expYCircSpin N a ⊗ₖ (1 : Matrix d_rest d_rest ℂ)) *
        (unitaryEvol H 1 * ρ₀.m * (unitaryEvol H 1)ᴴ)).trace = _
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  -- Case split on x ≤ √N vs x > √N
  by_cases hx_gt : Real.sqrt (N : ℝ) < x
  · -- Deterministically |ySum s| ≤ √N < x, so event probability is 0
    have hzero : probEvent ((spinYPOVM N).measure ρ₁_spins) (fun s => x ≤ |ySum s|) = 0 := by
      unfold probEvent
      refine Finset.sum_eq_zero fun s hs => ?_
      exfalso
      have hge : x ≤ |ySum s| := (Finset.mem_filter.mp hs).2
      have hle : |ySum s| ≤ Real.sqrt (N : ℝ) := by
        dsimp [ySum]
        rw [abs_div, abs_of_pos hsqrtN_pos]
        calc |∑ r : Fin N, qubitSign (s r)| / Real.sqrt (N : ℝ)
            ≤ (∑ r : Fin N, |qubitSign (s r)|) / Real.sqrt (N : ℝ) :=
              div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hsqrtN_pos.le
          _ = (N : ℝ) / Real.sqrt (N : ℝ) := by
              have h1 : ∀ r : Fin N, |qubitSign (s r)| = 1 := fun r => by
                dsimp [qubitSign]; split_ifs <;> norm_num
              simp [h1, Finset.sum_const, nsmul_eq_mul]
          _ = Real.sqrt (N : ℝ) := by
              have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
                Real.mul_self_sqrt (Nat.cast_nonneg N)
              field_simp [hsqrtN_pos.ne']
              linarith
      linarith
    rw [hzero]
    positivity
  · push Not at hx_gt
    by_cases hx0 : x = 0
    · subst hx0
      calc probEvent ((spinYPOVM N).measure ρ₁_spins) (fun s => (0 : ℝ) ≤ |ySum s|)
          ≤ 1 := probEvent_le_one _ _
        _ ≤ 2 * Real.exp (-3 * (0 : ℝ) ^ 2 / 8 + u * 0) := by norm_num
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hhalf_pos : 0 < x / 2 := by linarith
      have hsinh_bd : Real.sinh ((x / 2) / Real.sqrt (N : ℝ)) ≤ x / Real.sqrt (N : ℝ) := by
        have h1 : (x / 2) / Real.sqrt (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hsqrtN_pos]; linarith
        have h2 := sinh_le_two_mul (by positivity) h1
        exact h2.trans_eq (by ring)
      have hsinh_nn : 0 ≤ Real.sinh ((x / 2) / Real.sqrt (N : ℝ)) := by
        rw [Real.sinh_eq]
        have hpos : 0 ≤ (x / 2) / Real.sqrt (N : ℝ) := by positivity
        have hle : Real.exp (-((x / 2) / Real.sqrt (N : ℝ))) ≤ Real.exp ((x / 2) / Real.sqrt (N : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have htail_pos :
          probEvent ((spinYPOVM N).measure ρ₁_spins) (fun s => x ≤ ySum s) ≤
            Real.exp (-3 * x ^ 2 / 8 + u * x) := by
        have hch := chernoff_exp_upper ((spinYPOVM N).measure ρ₁_spins) ySum x hhalf_pos
        rw [hM1_eq_expect (x / 2)] at hch
        calc probEvent ((spinYPOVM N).measure ρ₁_spins) (fun s => x ≤ ySum s)
            ≤ Real.exp (-(x / 2) * x) * M (x / 2) 1 := hch
          _ ≤ Real.exp (-(x / 2) * x) *
                Real.exp ((x / 2) ^ 2 / 2 + u * Real.sqrt (N : ℝ) * |Real.sinh ((x / 2) / Real.sqrt (N : ℝ))|) :=
              mul_le_mul_of_nonneg_left (hM1 (x / 2)) (Real.exp_pos _).le
          _ = Real.exp (-(x / 2) * x + (x / 2) ^ 2 / 2 +
                u * Real.sqrt (N : ℝ) * |Real.sinh ((x / 2) / Real.sqrt (N : ℝ))|) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-3 * x ^ 2 / 8 + u * x) := by
              apply Real.exp_le_exp.mpr
              rw [abs_of_nonneg hsinh_nn]
              have hu_term : u * Real.sqrt (N : ℝ) * Real.sinh ((x / 2) / Real.sqrt (N : ℝ)) ≤ u * x := by
                calc u * Real.sqrt (N : ℝ) * Real.sinh ((x / 2) / Real.sqrt (N : ℝ))
                    ≤ u * Real.sqrt (N : ℝ) * (x / Real.sqrt (N : ℝ)) := by gcongr
                  _ = u * x := by field_simp [hsqrtN_pos.ne']
              linarith
      have htail_neg :
          probEvent ((spinYPOVM N).measure ρ₁_spins) (fun s => x ≤ -ySum s) ≤
            Real.exp (-3 * x ^ 2 / 8 + u * x) := by
        have hch := chernoff_exp_upper ((spinYPOVM N).measure ρ₁_spins) (fun s => -ySum s) x hhalf_pos
        have hrew : (fun s => Real.exp ((x / 2) * -ySum s)) = fun s => Real.exp ((-(x / 2)) * ySum s) := by
          funext s; congr 1; ring
        rw [hrew, hM1_eq_expect (-(x / 2))] at hch
        calc probEvent ((spinYPOVM N).measure ρ₁_spins) (fun s => x ≤ -ySum s)
            ≤ Real.exp (-(x / 2) * x) * M (-(x / 2)) 1 := hch
          _ ≤ Real.exp (-(x / 2) * x) *
                Real.exp ((-(x / 2)) ^ 2 / 2 + u * Real.sqrt (N : ℝ) * |Real.sinh ((-(x / 2)) / Real.sqrt (N : ℝ))|) :=
              mul_le_mul_of_nonneg_left (hM1 (-(x / 2))) (Real.exp_pos _).le
          _ = Real.exp (-(x / 2) * x + (x / 2) ^ 2 / 2 +
                u * Real.sqrt (N : ℝ) * |Real.sinh ((x / 2) / Real.sqrt (N : ℝ))|) := by
              rw [← Real.exp_add, neg_div, Real.sinh_neg, abs_neg]; congr 1; ring
          _ ≤ Real.exp (-3 * x ^ 2 / 8 + u * x) := by
              apply Real.exp_le_exp.mpr
              rw [abs_of_nonneg hsinh_nn]
              have hu_term : u * Real.sqrt (N : ℝ) * Real.sinh ((x / 2) / Real.sqrt (N : ℝ)) ≤ u * x := by
                calc u * Real.sqrt (N : ℝ) * Real.sinh ((x / 2) / Real.sqrt (N : ℝ))
                    ≤ u * Real.sqrt (N : ℝ) * (x / Real.sqrt (N : ℝ)) := by gcongr
                  _ = u * x := by field_simp [hsqrtN_pos.ne']
              linarith
      have hunion :
          probEvent ((spinYPOVM N).measure ρ₁_spins) (fun s => x ≤ |ySum s|) ≤
            probEvent ((spinYPOVM N).measure ρ₁_spins) (fun s => x ≤ ySum s) +
            probEvent ((spinYPOVM N).measure ρ₁_spins) (fun s => x ≤ -ySum s) := by
        calc probEvent ((spinYPOVM N).measure ρ₁_spins) (fun s => x ≤ |ySum s|)
            ≤ probEvent ((spinYPOVM N).measure ρ₁_spins) (fun s => x ≤ ySum s ∨ x ≤ -ySum s) :=
              probEvent_mono _ fun s hs => le_abs.mp hs
          _ ≤ _ := probEvent_union_le _ _ _
      linarith

end NSpinSubgaussian

/-! ## Section 5: Lemma D.2 (`lem_gain`, `sec_information.tex:133–184, 275–463`) -/

section LemGainCore

/-! ### Subsection 5.1: Weighted Adjoint-Pair Hilbert Space & Normal Equation (`eq:prediction-normal`) -/

/-- Mixture `ρ = ∑_s p_s ρ_s` of a finite ensemble of mixed states. -/
def mixState {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) : MState d where
  M := ∑ s : S, (p s : ℝ) • (ρ_s s).M
  nonneg := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_finset_sum]
    refine Finset.sum_induction _ (fun A : Matrix d d ℂ => A.PosSemidef) (fun _ _ h1 h2 => h1.add h2)
      Matrix.PosSemidef.zero fun s _ => ?_
    have hsmul : ((p s : ℝ) • (ρ_s s).M).mat =
        ((Real.sqrt (p s : ℝ) : ℂ) • (ρ_s s).M.sqrt.mat)ᴴ *
          ((Real.sqrt (p s : ℝ) : ℂ) • (ρ_s s).M.sqrt.mat) := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (prob_nonneg p s)]
      have hH : (ρ_s s).M.sqrt.matᴴ = (ρ_s s).M.sqrt.mat := (ρ_s s).M.sqrt.H
      rw [hH, HermitianMat.sqrt_sq (ρ_s s).nonneg]
      ext i j; simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]; rfl
    rw [hsmul]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  tr := by
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.mat_finset_sum, Matrix.trace_sum,
      RCLike.re_to_complex, Complex.re_sum]
    have hterm : ∀ s : S, (((p s : ℝ) • (ρ_s s).M).mat.trace).re = (p s : ℝ) := by
      intro s
      rw [HermitianMat.mat_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change (p s : ℝ) * (ρ_s s).m.trace.re = (p s : ℝ)
      rw [(ρ_s s).tr', Complex.one_re, mul_one]
    simp_rw [hterm]
    exact p.normalized

lemma mixState_mat {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) :
    (mixState p ρ_s).m = ∑ s : S, ((p s : ℝ) : ℂ) • (ρ_s s).m := by
  change (∑ s : S, (p s : ℝ) • (ρ_s s).M).mat = _
  rw [HermitianMat.mat_finset_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ext i j; simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]; rfl

lemma mixState_traceRight {S dA dB : Type} [Fintype S] [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (ρ_s : S → MState (dA × dB)) :
    (mixState p ρ_s).traceRight = mixState p (fun s => (ρ_s s).traceRight) := by
  ext i j
  change (∑ b : dB, (mixState p ρ_s).m (i, b) (j, b)) =
      (mixState p (fun s => (ρ_s s).traceRight)).m i j
  rw [mixState_mat, mixState_mat]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  rfl

lemma mixState_traceLeft {S dA dB : Type} [Fintype S] [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (ρ_s : S → MState (dA × dB)) :
    (mixState p ρ_s).traceLeft = mixState p (fun s => (ρ_s s).traceLeft) := by
  ext i j
  change (∑ a : dA, (mixState p ρ_s).m (a, i) (a, j)) =
      (mixState p (fun s => (ρ_s s).traceLeft)).m i j
  rw [mixState_mat, mixState_mat]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  rfl

/-- Weighted moment operator `M_x = ∑_s p_s x(s) ρ_s` (`sec_information.tex:311`). -/
def weightedMoment {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (x : S → ℝ) : HermitianMat d ℂ :=
  ∑ s : S, ((p s : ℝ) * x s) • (ρ_s s).M

lemma weightedMoment_mat {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (x : S → ℝ) :
    (weightedMoment p ρ_s x).mat = ∑ s : S, (((p s : ℝ) * x s : ℝ) : ℂ) • (ρ_s s).m := by
  unfold weightedMoment
  rw [HermitianMat.mat_finset_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ext i j; simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]; rfl

lemma weightedMoment_one {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) :
    (weightedMoment p ρ_s (fun _ => 1)).mat = (mixState p ρ_s).m := by
  rw [weightedMoment_mat, mixState_mat]
  refine Finset.sum_congr rfl fun s _ => by simp

lemma weightedMoment_linear {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (c : ℝ) (x y : S → ℝ) :
    (weightedMoment p ρ_s (fun s => c * x s + y s)).mat =
      (c : ℂ) • (weightedMoment p ρ_s x).mat + (weightedMoment p ρ_s y).mat := by
  rw [weightedMoment_mat, weightedMoment_mat, weightedMoment_mat, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, ← add_smul]
  congr 1
  push_cast; ring

private lemma trace_conjTranspose_re {d : Type} [Fintype d] (A : Matrix d d ℂ) :
    (Aᴴ).trace.re = A.trace.re := by
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- Weighted adjoint-pair real inner product
    `⟨U, V⟩ = Re E_χ [Tr(ρ_χ U₁† V₁) + Tr(ρ_χ U₂† V₂)]` (`sec_information.tex:313–315`). -/
def pairInner {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d)
    (U V : S → Matrix d d ℂ × Matrix d d ℂ) : ℝ :=
  ∑ s : S, (p s : ℝ) *
    (((ρ_s s).m * (U s).1ᴴ * (V s).1).trace.re + ((ρ_s s).m * (U s).2ᴴ * (V s).2).trace.re)

/-- Squared seminorm `‖U‖^2 = ⟨U, U⟩` on adjoint pairs. -/
def pairNormSq {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d)
    (U : S → Matrix d d ℂ × Matrix d d ℂ) : ℝ :=
  pairInner p ρ_s U U

lemma pairInner_symm {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d)
    (U V : S → Matrix d d ℂ × Matrix d d ℂ) :
    pairInner p ρ_s U V = pairInner p ρ_s V U := by
  unfold pairInner
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have h1 : ∀ A B : Matrix d d ℂ, ((ρ_s s).m * Aᴴ * B).trace.re = ((ρ_s s).m * Bᴴ * A).trace.re := by
    intro A B
    have hH : ((ρ_s s).m)ᴴ = (ρ_s s).m := (ρ_s s).M.H
    have heq : ((ρ_s s).m * Aᴴ * B)ᴴ = Bᴴ * A * (ρ_s s).m := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
    rw [← trace_conjTranspose_re ((ρ_s s).m * Aᴴ * B), heq, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1 (U s).1 (V s).1, h1 (U s).2 (V s).2]

lemma pairInner_add_left {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d)
    (U₁ U₂ V : S → Matrix d d ℂ × Matrix d d ℂ) :
    pairInner p ρ_s (fun s => ((U₁ s).1 + (U₂ s).1, (U₁ s).2 + (U₂ s).2)) V =
      pairInner p ρ_s U₁ V + pairInner p ρ_s U₂ V := by
  unfold pairInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
    Complex.add_re]
  ring

lemma pairInner_add_right {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d)
    (U V₁ V₂ : S → Matrix d d ℂ × Matrix d d ℂ) :
    pairInner p ρ_s U (fun s => ((V₁ s).1 + (V₂ s).1, (V₁ s).2 + (V₂ s).2)) =
      pairInner p ρ_s U V₁ + pairInner p ρ_s U V₂ := by
  rw [pairInner_symm, pairInner_add_left, pairInner_symm p ρ_s V₁ U, pairInner_symm p ρ_s V₂ U]

lemma pairInner_smul_left {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (c : ℝ)
    (U V : S → Matrix d d ℂ × Matrix d d ℂ) :
    pairInner p ρ_s (fun s => ((c : ℂ) • (U s).1, (c : ℂ) • (U s).2)) V =
      c * pairInner p ρ_s U V := by
  unfold pairInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

lemma pairInner_smul_right {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (c : ℝ)
    (U V : S → Matrix d d ℂ × Matrix d d ℂ) :
    pairInner p ρ_s U (fun s => ((c : ℂ) • (V s).1, (c : ℂ) • (V s).2)) =
      c * pairInner p ρ_s U V := by
  rw [pairInner_symm, pairInner_smul_left, pairInner_symm]

lemma pairInner_sub_left {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d)
    (U₁ U₂ V : S → Matrix d d ℂ × Matrix d d ℂ) :
    pairInner p ρ_s (fun s => ((U₁ s).1 - (U₂ s).1, (U₁ s).2 - (U₂ s).2)) V =
      pairInner p ρ_s U₁ V - pairInner p ρ_s U₂ V := by
  let U₂' : S → Matrix d d ℂ × Matrix d d ℂ :=
    fun s => (((-1 : ℝ) : ℂ) • (U₂ s).1, ((-1 : ℝ) : ℂ) • (U₂ s).2)
  have hrew : (fun s => ((U₁ s).1 - (U₂ s).1, (U₁ s).2 - (U₂ s).2)) =
      (fun s => ((U₁ s).1 + (U₂' s).1, (U₁ s).2 + (U₂' s).2)) := by
    funext s; simp [U₂', sub_eq_add_neg]
  rw [hrew, pairInner_add_left, show pairInner p ρ_s U₂' V = (-1 : ℝ) * pairInner p ρ_s U₂ V from
    pairInner_smul_left p ρ_s (-1) U₂ V]
  ring

lemma pairInner_sub_right {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d)
    (U V₁ V₂ : S → Matrix d d ℂ × Matrix d d ℂ) :
    pairInner p ρ_s U (fun s => ((V₁ s).1 - (V₂ s).1, (V₁ s).2 - (V₂ s).2)) =
      pairInner p ρ_s U V₁ - pairInner p ρ_s U V₂ := by
  rw [pairInner_symm, pairInner_sub_left, pairInner_symm p ρ_s V₁ U, pairInner_symm p ρ_s V₂ U]

lemma pairNormSq_nonneg {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d)
    (U : S → Matrix d d ℂ × Matrix d d ℂ) :
    0 ≤ pairNormSq p ρ_s U := by
  unfold pairNormSq pairInner
  refine Finset.sum_nonneg fun s _ => mul_nonneg (prob_nonneg p s) ?_
  have h1 : ∀ A : Matrix d d ℂ, 0 ≤ ((ρ_s s).m * Aᴴ * A).trace.re := by
    intro A
    have hsq : (ρ_s s).m = (ρ_s s).M.sqrt.mat * (ρ_s s).M.sqrt.mat :=
      (HermitianMat.sqrt_sq (ρ_s s).nonneg).symm
    have hH : (ρ_s s).M.sqrt.matᴴ = (ρ_s s).M.sqrt.mat := (ρ_s s).M.sqrt.H
    have heq : ((ρ_s s).m * Aᴴ * A).trace =
        ((A * (ρ_s s).M.sqrt.mat)ᴴ * (A * (ρ_s s).M.sqrt.mat)).trace := by
      rw [hsq, Matrix.conjTranspose_mul, hH]
      calc ((ρ_s s).M.sqrt.mat * (ρ_s s).M.sqrt.mat * Aᴴ * A).trace
          = ((ρ_s s).M.sqrt.mat * ((ρ_s s).M.sqrt.mat * Aᴴ * A)).trace := by simp only [Matrix.mul_assoc]
        _ = (((ρ_s s).M.sqrt.mat * Aᴴ * A) * (ρ_s s).M.sqrt.mat).trace := Matrix.trace_mul_comm _ _
        _ = ((ρ_s s).M.sqrt.mat * Aᴴ * (A * (ρ_s s).M.sqrt.mat)).trace := by simp only [Matrix.mul_assoc]
    rw [heq]
    exact trace_re_nonneg_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)
  exact add_nonneg (h1 (U s).1) (h1 (U s).2)

lemma pairInner_sq_le {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d)
    (U V : S → Matrix d d ℂ × Matrix d d ℂ) :
    (pairInner p ρ_s U V) ^ 2 ≤ pairNormSq p ρ_s U * pairNormSq p ρ_s V := by
  have hquad : ∀ t : ℝ, 0 ≤ pairNormSq p ρ_s U + 2 * t * pairInner p ρ_s U V + t ^ 2 * pairNormSq p ρ_s V := by
    intro t
    let V' : S → Matrix d d ℂ × Matrix d d ℂ :=
      fun s => ((t : ℂ) • (V s).1, (t : ℂ) • (V s).2)
    have hnn := pairNormSq_nonneg p ρ_s (fun s => ((U s).1 + (V' s).1, (U s).2 + (V' s).2))
    unfold pairNormSq at hnn
    rw [pairInner_add_left, pairInner_add_right, pairInner_add_right] at hnn
    have h1 : pairInner p ρ_s U V' = t * pairInner p ρ_s U V := pairInner_smul_right p ρ_s t U V
    have h2 : pairInner p ρ_s V' U = t * pairInner p ρ_s U V := by
      rw [pairInner_smul_left, pairInner_symm]
    have h3 : pairInner p ρ_s V' V' = t ^ 2 * pairInner p ρ_s V V := by
      rw [pairInner_smul_left, pairInner_smul_right]; ring
    rw [h1, h2, h3] at hnn
    unfold pairNormSq; linarith
  have hV_nn := pairNormSq_nonneg p ρ_s V
  by_cases hV0 : pairNormSq p ρ_s V = 0
  · have hb : pairInner p ρ_s U V = 0 := by
      by_contra hne
      have h1 := hquad (-(pairNormSq p ρ_s U + 1) / (2 * pairInner p ρ_s U V))
      rw [hV0, mul_zero, add_zero] at h1
      have hmul : 2 * (-(pairNormSq p ρ_s U + 1) / (2 * pairInner p ρ_s U V)) * pairInner p ρ_s U V =
          -(pairNormSq p ρ_s U + 1) := by field_simp [hne]
      linarith
    rw [hb, hV0]; norm_num
  · have hV_pos : 0 < pairNormSq p ρ_s V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    have h1 := hquad (-pairInner p ρ_s U V / pairNormSq p ρ_s V)
    have h2 : pairNormSq p ρ_s V * (pairNormSq p ρ_s U +
        2 * (-pairInner p ρ_s U V / pairNormSq p ρ_s V) * pairInner p ρ_s U V +
        (-pairInner p ρ_s U V / pairNormSq p ρ_s V) ^ 2 * pairNormSq p ρ_s V) =
        pairNormSq p ρ_s U * pairNormSq p ρ_s V - (pairInner p ρ_s U V) ^ 2 := by
      field_simp [hV_pos.ne']; ring
    have h3 : 0 ≤ pairNormSq p ρ_s V * (pairNormSq p ρ_s U +
        2 * (-pairInner p ρ_s U V / pairNormSq p ρ_s V) * pairInner p ρ_s U V +
        (-pairInner p ρ_s U V / pairNormSq p ρ_s V) ^ 2 * pairNormSq p ρ_s V) :=
      mul_nonneg hV_pos.le h1
    linarith

lemma pairInner_eq_zero_of_normSq_zero {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d)
    {U : S → Matrix d d ℂ × Matrix d d ℂ} (hU : pairNormSq p ρ_s U = 0)
    (V : S → Matrix d d ℂ × Matrix d d ℂ) :
    pairInner p ρ_s U V = 0 := by
  have h := pairInner_sq_le p ρ_s U V
  rw [hU, zero_mul] at h
  nlinarith [sq_nonneg (pairInner p ρ_s U V)]

/-- Predictor embedding `J_θ(P) = (sin θ · P, cos θ · P†)` (`sec_information.tex:315`). -/
def J_theta {S d : Type} (θ : ℝ) (P : Matrix d d ℂ) : S → Matrix d d ℂ × Matrix d d ℂ :=
  fun _ => ((Real.sin θ : ℂ) • P, (Real.cos θ : ℂ) • Pᴴ)

/-- Dual generator embedding `J'_θ(K) = (cos θ · K, sin θ · K)` (`sec_information.tex:352`). -/
def J_theta_prime {S d : Type} (θ : ℝ) (K : Matrix d d ℂ) : S → Matrix d d ℂ × Matrix d d ℂ :=
  fun _ => ((Real.cos θ : ℂ) • K, (Real.sin θ : ℂ) • K)

/-- Target pair `J_θ(x I) = (sin θ · x(s) I, cos θ · x(s) I)` (`sec_information.tex:316`). -/
def J_theta_target {S d : Type} [DecidableEq d] (θ : ℝ) (x : S → ℝ) : S → Matrix d d ℂ × Matrix d d ℂ :=
  fun s => (((Real.sin θ * x s : ℝ) : ℂ) • (1 : Matrix d d ℂ),
            ((Real.cos θ * x s : ℝ) : ℂ) • (1 : Matrix d d ℂ))

lemma pairInner_J_theta_J_theta {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ : ℝ) (P Q : Matrix d d ℂ) :
    pairInner p ρ_s (J_theta θ P) (J_theta θ Q) =
      (((((Real.sin θ : ℝ) ^ 2 : ℝ) : ℂ) • (P * (mixState p ρ_s).m) +
        (((Real.cos θ : ℝ) ^ 2 : ℝ) : ℂ) • ((mixState p ρ_s).m * P))ᴴ * Q).trace.re := by
  have hρ_H : ((mixState p ρ_s).m)ᴴ = (mixState p ρ_s).m := (mixState p ρ_s).M.H
  have hsum : pairInner p ρ_s (J_theta θ P) (J_theta θ Q) =
      (Real.sin θ) ^ 2 * ((mixState p ρ_s).m * Pᴴ * Q).trace.re +
      (Real.cos θ) ^ 2 * ((mixState p ρ_s).m * P * Qᴴ).trace.re := by
    unfold pairInner J_theta
    have h1 : ∀ s : S, (p s : ℝ) * (((ρ_s s).m * ((Real.sin θ : ℂ) • P)ᴴ * ((Real.sin θ : ℂ) • Q)).trace.re +
        ((ρ_s s).m * ((Real.cos θ : ℂ) • Pᴴ)ᴴ * ((Real.cos θ : ℂ) • Qᴴ)).trace.re) =
        (Real.sin θ) ^ 2 * ((((p s : ℝ) : ℂ) • (ρ_s s).m) * Pᴴ * Q).trace.re +
        (Real.cos θ) ^ 2 * ((((p s : ℝ) : ℂ) • (ρ_s s).m) * P * Qᴴ).trace.re := by
      intro s
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
        Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1 <;> congr 1
    · rw [mixState_mat, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    · rw [mixState_mat, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [hsum]
  have hterm2 : ((mixState p ρ_s).m * P * Qᴴ).trace.re = (Pᴴ * (mixState p ρ_s).m * Q).trace.re := by
    rw [← trace_conjTranspose_re ((mixState p ρ_s).m * P * Qᴴ)]
    have heq : ((mixState p ρ_s).m * P * Qᴴ)ᴴ = Q * (Pᴴ * (mixState p ρ_s).m) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ_H, Matrix.mul_assoc]
    rw [heq, Matrix.trace_mul_comm]
  rw [hterm2]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    hρ_H, Complex.star_def, Complex.conj_ofReal, add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_assoc]

lemma pairInner_J_theta_target_J_theta {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ : ℝ) (x : S → ℝ) (Q : Matrix d d ℂ) :
    pairInner p ρ_s (J_theta_target θ x) (J_theta θ Q) =
      ((weightedMoment p ρ_s x).mat * Q).trace.re := by
  have hM_H : (weightedMoment p ρ_s x).matᴴ = (weightedMoment p ρ_s x).mat := (weightedMoment p ρ_s x).H
  unfold pairInner J_theta_target J_theta
  have h1 : ∀ s : S, (p s : ℝ) *
      (((ρ_s s).m * (((Real.sin θ * x s : ℝ) : ℂ) • (1 : Matrix d d ℂ))ᴴ * ((Real.sin θ : ℂ) • Q)).trace.re +
       ((ρ_s s).m * (((Real.cos θ * x s : ℝ) : ℂ) • (1 : Matrix d d ℂ))ᴴ * ((Real.cos θ : ℂ) • Qᴴ)).trace.re) =
      (Real.sin θ) ^ 2 * ((((p s : ℝ) * x s : ℝ) : ℂ) • (ρ_s s).m * Q).trace.re +
      (Real.cos θ) ^ 2 * ((((p s : ℝ) * x s : ℝ) : ℂ) • (ρ_s s).m * Qᴴ).trace.re := by
    intro s
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS1 : ∑ s : S, ((((p s : ℝ) * x s : ℝ) : ℂ) • (ρ_s s).m * Q).trace.re =
      ((weightedMoment p ρ_s x).mat * Q).trace.re := by
    rw [weightedMoment_mat, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hS2 : ∑ s : S, ((((p s : ℝ) * x s : ℝ) : ℂ) • (ρ_s s).m * Qᴴ).trace.re =
      ((weightedMoment p ρ_s x).mat * Q).trace.re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← weightedMoment_mat]
    rw [← trace_conjTranspose_re ((weightedMoment p ρ_s x).mat * Qᴴ), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hM_H, Matrix.trace_mul_comm]
  rw [hS1, hS2, ← add_mul, Real.sin_sq_add_cos_sq, one_mul]

lemma pairNormSq_J_theta_target {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ : ℝ) (x : S → ℝ) :
    pairNormSq p ρ_s (J_theta_target θ x) = probExpect p (fun s => (x s) ^ 2) := by
  unfold pairNormSq pairInner J_theta_target probExpect
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    (ρ_s s).tr', mul_one]
  have hsc := Real.sin_sq_add_cos_sq θ
  linear_combination (x s) ^ 2 * hsc

lemma pairInner_J_theta_J_theta_prime {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ : ℝ)
    (P K : Matrix d d ℂ) (hK : Kᴴ = -K) :
    pairInner p ρ_s (J_theta θ P) (J_theta_prime θ K) =
      Real.sin θ * Real.cos θ * (K * ((mixState p ρ_s).m * P - P * (mixState p ρ_s).m)).trace.re := by
  have hρ_H : ((mixState p ρ_s).m)ᴴ = (mixState p ρ_s).m := (mixState p ρ_s).M.H
  have hsum : pairInner p ρ_s (J_theta θ P) (J_theta_prime θ K) =
      Real.sin θ * Real.cos θ * (((mixState p ρ_s).m * Pᴴ * K).trace.re +
        ((mixState p ρ_s).m * P * K).trace.re) := by
    unfold pairInner J_theta J_theta_prime
    have h1 : ∀ s : S, (p s : ℝ) * (((ρ_s s).m * ((Real.sin θ : ℂ) • P)ᴴ * ((Real.cos θ : ℂ) • K)).trace.re +
        ((ρ_s s).m * ((Real.cos θ : ℂ) • Pᴴ)ᴴ * ((Real.sin θ : ℂ) • K)).trace.re) =
        Real.sin θ * Real.cos θ * ((((p s : ℝ) : ℂ) • (ρ_s s).m * Pᴴ * K).trace.re +
          (((p s : ℝ) : ℂ) • (ρ_s s).m * P * K).trace.re) := by
      intro s
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
        Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1; congr 1
    · rw [mixState_mat, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    · rw [mixState_mat, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [hsum]
  congr 1
  have h1 : ((mixState p ρ_s).m * Pᴴ * K).trace.re = -((K * (P * (mixState p ρ_s).m)).trace.re) := by
    rw [← trace_conjTranspose_re ((mixState p ρ_s).m * Pᴴ * K)]
    have heq : ((mixState p ρ_s).m * Pᴴ * K)ᴴ = -(K * (P * (mixState p ρ_s).m)) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ_H, hK,
        Matrix.neg_mul, Matrix.mul_assoc]
    rw [heq, Matrix.trace_neg, Complex.neg_re]
  have h2 : ((mixState p ρ_s).m * P * K).trace.re = (K * ((mixState p ρ_s).m * P)).trace.re := by
    rw [Matrix.trace_mul_comm]
  rw [h1, h2, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  ring

lemma pairNormSq_J_theta_prime {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ : ℝ) (K : Matrix d d ℂ) :
    pairNormSq p ρ_s (J_theta_prime θ K) = ((mixState p ρ_s).m * Kᴴ * K).trace.re := by
  unfold pairNormSq pairInner J_theta_prime
  have h1 : ∀ s : S, (p s : ℝ) * (((ρ_s s).m * ((Real.cos θ : ℂ) • K)ᴴ * ((Real.cos θ : ℂ) • K)).trace.re +
      ((ρ_s s).m * ((Real.sin θ : ℂ) • K)ᴴ * ((Real.sin θ : ℂ) • K)).trace.re) =
      (((p s : ℝ) : ℂ) • (ρ_s s).m * Kᴴ * K).trace.re := by
    intro s
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination (p s : ℝ) * ((ρ_s s).m * Kᴴ * K).trace.re * hsc
  simp_rw [h1]
  rw [mixState_mat, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

lemma pairNormSq_J_theta_herm {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ : ℝ) {Q : Matrix d d ℂ} (hQ : Qᴴ = Q) :
    pairNormSq p ρ_s (J_theta θ Q) = ((mixState p ρ_s).m * Q * Q).trace.re := by
  unfold pairNormSq pairInner J_theta
  have h1 : ∀ s : S, (p s : ℝ) * (((ρ_s s).m * ((Real.sin θ : ℂ) • Q)ᴴ * ((Real.sin θ : ℂ) • Q)).trace.re +
      ((ρ_s s).m * ((Real.cos θ : ℂ) • Qᴴ)ᴴ * ((Real.cos θ : ℂ) • Qᴴ)).trace.re) =
      (((p s : ℝ) : ℂ) • (ρ_s s).m * Q * Q).trace.re := by
    intro s
    simp only [Matrix.conjTranspose_smul, hQ, Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination (p s : ℝ) * ((ρ_s s).m * Q * Q).trace.re * hsc
  simp_rw [h1]
  rw [mixState_mat, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

/-- Tensoring predictors with identity on a new register `dB` preserves `pairInner` exactly. -/
lemma pairInner_tensor_right {S dA dB : Type} [Fintype S]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (ρ_AB : S → MState (dA × dB))
    (U V : S → Matrix dA dA ℂ × Matrix dA dA ℂ) :
    pairInner p ρ_AB
      (fun s => ((U s).1 ⊗ₖ (1 : Matrix dB dB ℂ), (U s).2 ⊗ₖ (1 : Matrix dB dB ℂ)))
      (fun s => ((V s).1 ⊗ₖ (1 : Matrix dB dB ℂ), (V s).2 ⊗ₖ (1 : Matrix dB dB ℂ))) =
    pairInner p (fun s => (ρ_AB s).traceRight) U V := by
  have htr : ∀ (σ : MState (dA × dB)) (A : Matrix dA dA ℂ),
      (σ.m * (A ⊗ₖ (1 : Matrix dB dB ℂ))).trace = (σ.traceRight.m * A).trace := by
    intro σ A
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    change ∑ i : dA, ∑ b : dB, ∑ j : dA, ∑ b' : dB, σ.m (i, b) (j, b') * (A j i * (if b' = b then 1 else 0)) =
      ∑ i : dA, ∑ j : dA, (∑ b : dB, σ.m (i, b) (j, b)) * A j i
    have hinner : ∀ i j : dA, ∀ b : dB,
        ∑ b' : dB, σ.m (i, b) (j, b') * (A j i * (if b' = b then 1 else 0)) = σ.m (i, b) (j, b) * A j i := by
      intro i j b
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · simp
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  unfold pairInner
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [htr (ρ_AB s) ((U s).1ᴴ * (V s).1), htr (ρ_AB s) ((U s).2ᴴ * (V s).2)]

/-- Key support lemma: in `ρ = mixState p ρ_s`'s eigenbasis, every component `ρ_s s` (with `p s > 0`)
    and hence `M_x` vanishes on all rows and columns corresponding to zero eigenvalues of `ρ`. -/
lemma ensemble_eigenvector_vanish {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) :
    let ρ := mixState p ρ_s
    let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
    let q : d → ℝ := ρ.M.H.eigenvalues
    ∀ (s : S), (p s : ℝ) ≠ 0 → ∀ m l : d, q m = 0 ∨ q l = 0 →
      (Uᴴ * (ρ_s s).m * U) m l = 0 := by
  intro ρ U q s hps m l hzero
  have hU_mul : Uᴴ * U = 1 :=
    (Matrix.mem_unitaryGroup_iff' (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  have hspec : ρ.m = U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ := by
    simpa [U, q, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      ρ.M.H.spectral_theorem
  have hdiag_ρ : ∀ k : d, (Uᴴ * ρ.m * U) k k = (q k : ℂ) := by
    intro k
    have h1 : Uᴴ * ρ.m * U = Matrix.diagonal (fun i => (q i : ℂ)) := by
      rw [hspec]
      calc Uᴴ * (U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun i => (q i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (q i : ℂ)) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    rw [h1, Matrix.diagonal_apply_eq]
  have hcol_zero : ∀ k : d, q k = 0 → ∀ i : d, ((ρ_s s).M.sqrt.mat * U) i k = 0 := by
    intro k hqk
    have hsum_re : ∑ t : S, (p t : ℝ) * ((Uᴴ * (ρ_s t).m * U) k k).re = 0 := by
      have h1 : (Uᴴ * ρ.m * U) k k = ∑ t : S, ((p t : ℝ) : ℂ) * (Uᴴ * (ρ_s t).m * U) k k := by
        rw [show ρ.m = ∑ t : S, ((p t : ℝ) : ℂ) • (ρ_s t).m from mixState_mat p ρ_s]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have h2 := congrArg Complex.re h1
      rw [hdiag_ρ k, hqk, Complex.ofReal_zero, Complex.zero_re, Complex.re_sum] at h2
      simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h2.symm
    have hterm_nn : ∀ t : S, 0 ≤ ((Uᴴ * (ρ_s t).m * U) k k).re := by
      intro t
      have hsq : (ρ_s t).m = (ρ_s t).M.sqrt.matᴴ * (ρ_s t).M.sqrt.mat := by
        rw [(ρ_s t).M.sqrt.H, HermitianMat.sqrt_sq (ρ_s t).nonneg]; rfl
      have heq : (Uᴴ * (ρ_s t).m * U) k k =
          ∑ i : d, star (((ρ_s t).M.sqrt.mat * U) i k) * ((ρ_s t).M.sqrt.mat * U) i k := by
        rw [hsq]
        have h2 : Uᴴ * ((ρ_s t).M.sqrt.matᴴ * (ρ_s t).M.sqrt.mat) * U =
            ((ρ_s t).M.sqrt.mat * U)ᴴ * ((ρ_s t).M.sqrt.mat * U) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [h2, Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply]
      rw [heq, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      have hz : (star (((ρ_s t).M.sqrt.mat * U) i k) * ((ρ_s t).M.sqrt.mat * U) i k).re =
          ‖((ρ_s t).M.sqrt.mat * U) i k‖ ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hz]; exact sq_nonneg _
    have hs_zero : (p s : ℝ) * ((Uᴴ * (ρ_s s).m * U) k k).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (prob_nonneg p t) (hterm_nn t)).mp
        hsum_re s (Finset.mem_univ s)
    have hdiag_zero : ((Uᴴ * (ρ_s s).m * U) k k).re = 0 :=
      (mul_eq_zero.mp hs_zero).resolve_left hps
    have hsq : (ρ_s s).m = (ρ_s s).M.sqrt.matᴴ * (ρ_s s).M.sqrt.mat := by
      rw [(ρ_s s).M.sqrt.H, HermitianMat.sqrt_sq (ρ_s s).nonneg]; rfl
    have hsum_sq : ∑ i : d, ‖((ρ_s s).M.sqrt.mat * U) i k‖ ^ 2 = 0 := by
      have heq : (Uᴴ * (ρ_s s).m * U) k k =
          ∑ i : d, star (((ρ_s s).M.sqrt.mat * U) i k) * ((ρ_s s).M.sqrt.mat * U) i k := by
        rw [hsq]
        have h2 : Uᴴ * ((ρ_s s).M.sqrt.matᴴ * (ρ_s s).M.sqrt.mat) * U =
            ((ρ_s s).M.sqrt.mat * U)ᴴ * ((ρ_s s).M.sqrt.mat * U) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [h2, Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply]
      rw [heq, Complex.re_sum] at hdiag_zero
      refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans hdiag_zero
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    intro i
    have hni : ‖((ρ_s s).M.sqrt.mat * U) i k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum_sq i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hni)
  have hsq : (ρ_s s).m = (ρ_s s).M.sqrt.matᴴ * (ρ_s s).M.sqrt.mat := by
    rw [(ρ_s s).M.sqrt.H, HermitianMat.sqrt_sq (ρ_s s).nonneg]; rfl
  have hfact : Uᴴ * (ρ_s s).m * U = ((ρ_s s).M.sqrt.mat * U)ᴴ * ((ρ_s s).M.sqrt.mat * U) := by
    rw [hsq]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hfact, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Matrix.conjTranspose_apply]
  rcases hzero with hm | hl
  · rw [hcol_zero m hm i, star_zero, zero_mul]
  · rw [hcol_zero l hl i, mul_zero]

lemma weightedMoment_eigenvector_vanish {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (x : S → ℝ) :
    let ρ := mixState p ρ_s
    let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
    let q : d → ℝ := ρ.M.H.eigenvalues
    ∀ m l : d, q m = 0 ∨ q l = 0 →
      (Uᴴ * (weightedMoment p ρ_s x).mat * U) m l = 0 := by
  intro ρ U q m l hzero
  rw [weightedMoment_mat]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hps : (p s : ℝ) = 0
  · simp [hps]
  · rw [ensemble_eigenvector_vanish p ρ_s s hps m l hzero, mul_zero]

/-- Explicit weighted adjoint-pair optimizer `P_θ(x)` (`sec_information.tex:339`):
    in `ρ`'s eigenbasis `U`, `(Uᴴ P U)_{ml} = (Uᴴ M_x U)_{ml} / (sin² θ q_l + cos² θ q_m)`
    on `supp(ρ)` and `0` outside. -/
def optPred {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ : ℝ) (x : S → ℝ) : Matrix d d ℂ :=
  let ρ := mixState p ρ_s
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  let q : d → ℝ := ρ.M.H.eigenvalues
  let Mtilde : Matrix d d ℂ := Uᴴ * (weightedMoment p ρ_s x).mat * U
  let Ptilde : Matrix d d ℂ := Matrix.of fun m l =>
    if q m = 0 ∨ q l = 0 then 0
    else Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))
  U * Ptilde * Uᴴ

lemma optPred_denom_pos {q_m q_l : ℝ} (hm : 0 < q_m) (hl : 0 < q_l) (θ : ℝ) :
    0 < (Real.sin θ) ^ 2 * q_l + (Real.cos θ) ^ 2 * q_m := by
  have hmin : 0 < min q_l q_m := lt_min hl hm
  have h1 : min q_l q_m ≤ q_l := min_le_left _ _
  have h2 : min q_l q_m ≤ q_m := min_le_right _ _
  have h3 : min q_l q_m * ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) ≤
      (Real.sin θ) ^ 2 * q_l + (Real.cos θ) ^ 2 * q_m := by
    nlinarith only [h1, h2, sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
  rw [Real.sin_sq_add_cos_sq, mul_one] at h3
  exact lt_of_lt_of_le hmin h3

lemma optPred_linear {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ c : ℝ) (x y : S → ℝ) :
    optPred p ρ_s θ (fun s => c * x s + y s) =
      (c : ℂ) • optPred p ρ_s θ x + optPred p ρ_s θ y := by
  unfold optPred
  dsimp only
  let ρ := mixState p ρ_s
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  let q : d → ℝ := ρ.M.H.eigenvalues
  let P_x : Matrix d d ℂ := Matrix.of fun m l =>
    if q m = 0 ∨ q l = 0 then 0
    else (Uᴴ * (weightedMoment p ρ_s x).mat * U) m l /
      ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))
  let P_y : Matrix d d ℂ := Matrix.of fun m l =>
    if q m = 0 ∨ q l = 0 then 0
    else (Uᴴ * (weightedMoment p ρ_s y).mat * U) m l /
      ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))
  let P_xy : Matrix d d ℂ := Matrix.of fun m l =>
    if q m = 0 ∨ q l = 0 then 0
    else (Uᴴ * (weightedMoment p ρ_s (fun s => c * x s + y s)).mat * U) m l /
      ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))
  have hP : P_xy = (c : ℂ) • P_x + P_y := by
    ext m l
    simp only [P_xy, P_x, P_y, weightedMoment_linear, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    split_ifs with h
    · simp
    · rw [add_div, mul_div_assoc]
  change U * P_xy * Uᴴ = (c : ℂ) • (U * P_x * Uᴴ) + U * P_y * Uᴴ
  rw [hP, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma optPred_continuous {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (x : S → ℝ) :
    Continuous (fun θ : ℝ => optPred p ρ_s θ x) := by
  unfold optPred
  dsimp only
  let q : d → ℝ := (mixState p ρ_s).M.H.eigenvalues
  refine (continuous_const.mul ?_).mul continuous_const
  refine continuous_pi fun m => continuous_pi fun l => ?_
  by_cases h : q m = 0 ∨ q l = 0
  · have hfn : (fun θ : ℝ => if q m = 0 ∨ q l = 0 then (0 : ℂ)
        else ((mixState p ρ_s).M.H.eigenvectorUnitary.valᴴ * (weightedMoment p ρ_s x).mat *
          (mixState p ρ_s).M.H.eigenvectorUnitary.val) m l /
          ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))) = fun _ => 0 := by
      funext θ; exact ite_eq_left_iff.mpr fun hc => (hc h).elim
    change Continuous (fun θ : ℝ => if q m = 0 ∨ q l = 0 then (0 : ℂ)
        else ((mixState p ρ_s).M.H.eigenvectorUnitary.valᴴ * (weightedMoment p ρ_s x).mat *
          (mixState p ρ_s).M.H.eigenvectorUnitary.val) m l /
          ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ)))
    rw [hfn]; exact continuous_const
  · have hfn : (fun θ : ℝ => if q m = 0 ∨ q l = 0 then (0 : ℂ)
        else ((mixState p ρ_s).M.H.eigenvectorUnitary.valᴴ * (weightedMoment p ρ_s x).mat *
          (mixState p ρ_s).M.H.eigenvectorUnitary.val) m l /
          ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))) =
        fun θ : ℝ => ((mixState p ρ_s).M.H.eigenvectorUnitary.valᴴ * (weightedMoment p ρ_s x).mat *
          (mixState p ρ_s).M.H.eigenvectorUnitary.val) m l /
          ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ)) := by
      funext θ; exact ite_eq_right_iff.mpr fun hc => (h hc).elim
    change Continuous (fun θ : ℝ => if q m = 0 ∨ q l = 0 then (0 : ℂ)
        else ((mixState p ρ_s).M.H.eigenvectorUnitary.valᴴ * (weightedMoment p ρ_s x).mat *
          (mixState p ρ_s).M.H.eigenvectorUnitary.val) m l /
          ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ)))
    rw [hfn]
    push Not at h
    have hm : 0 < q m := lt_of_le_of_ne ((mixState p ρ_s).psd.eigenvalues_nonneg m) (Ne.symm h.1)
    have hl : 0 < q l := lt_of_le_of_ne ((mixState p ρ_s).psd.eigenvalues_nonneg l) (Ne.symm h.2)
    refine continuous_const.div ?_ fun θ => ?_
    · exact Complex.continuous_ofReal.comp
        (((Real.continuous_sin.pow 2).mul continuous_const).add
          ((Real.continuous_cos.pow 2).mul continuous_const))
    · exact Complex.ofReal_ne_zero.mpr (optPred_denom_pos hm hl θ).ne'

/-- **Adjoint-Pair Normal Equation (`eq:prediction-normal`, `sec_information.tex:323–326`)**:
    For any finite ensemble `(p, ρ_s)`, real target `x : S → ℝ`, and angle `θ : ℝ`,
    `P = optPred p ρ_s θ x` satisfies:
    1. Exact matrix normal equation `sin² θ · P ρ + cos² θ · ρ P = M_x`;
    2. Orthogonality `⟨J_θ(x I) - J_θ(P), J_θ(Q)⟩ = 0` for all `Q`;
    3. Exact minimum squared error `‖J_θ(x I) - J_θ(P)‖² = E_χ[x²] - Re Tr(M_x P)`;
    4. Pythagoras/minimality `‖J_θ(x I) - J_θ(Q)‖² = ‖J_θ(x I) - J_θ(P)‖² + ‖J_θ(P - Q)‖²`. -/
theorem adjoint_pair_normal_eq {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (θ : ℝ) (x : S → ℝ) :
    let ρ := mixState p ρ_s
    let P := optPred p ρ_s θ x
    ((((Real.sin θ) ^ 2 : ℝ) : ℂ) • (P * ρ.m) +
      (((Real.cos θ) ^ 2 : ℝ) : ℂ) • (ρ.m * P) = (weightedMoment p ρ_s x).mat) ∧
    (∀ Q : Matrix d d ℂ,
      pairInner p ρ_s
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ P s).1,
                   (J_theta_target θ x s).2 - (J_theta θ P s).2))
        (J_theta θ Q) = 0) ∧
    (pairNormSq p ρ_s
      (fun s => ((J_theta_target θ x s).1 - (J_theta θ P s).1,
                 (J_theta_target θ x s).2 - (J_theta θ P s).2)) =
      probExpect p (fun s => (x s) ^ 2) - ((weightedMoment p ρ_s x).mat * P).trace.re) ∧
    (∀ Q : Matrix d d ℂ,
      pairNormSq p ρ_s
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ Q s).1,
                   (J_theta_target θ x s).2 - (J_theta θ Q s).2)) =
      pairNormSq p ρ_s
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ P s).1,
                   (J_theta_target θ x s).2 - (J_theta θ P s).2)) +
      pairNormSq p ρ_s (J_theta θ (P - Q))) := by
  intro ρ P
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  let q : d → ℝ := ρ.M.H.eigenvalues
  have hU_mul : Uᴴ * U = 1 :=
    (Matrix.mem_unitaryGroup_iff' (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  have hU_mul' : U * Uᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  have hspec : ρ.m = U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ := by
    simpa [U, q, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      ρ.M.H.spectral_theorem
  have hnorm_eq :
      ((((Real.sin θ) ^ 2 : ℝ) : ℂ) • (P * ρ.m) +
        (((Real.cos θ) ^ 2 : ℝ) : ℂ) • (ρ.m * P)) = (weightedMoment p ρ_s x).mat := by
    let Mtilde : Matrix d d ℂ := Uᴴ * (weightedMoment p ρ_s x).mat * U
    let Ptilde : Matrix d d ℂ := Matrix.of fun m l =>
      if q m = 0 ∨ q l = 0 then 0
      else Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))
    have hP_eq : P = U * Ptilde * Uᴴ := rfl
    have hdiag_eq :
        (((Real.sin θ) ^ 2 : ℝ) : ℂ) • (Ptilde * Matrix.diagonal (fun i => (q i : ℂ))) +
        (((Real.cos θ) ^ 2 : ℝ) : ℂ) • (Matrix.diagonal (fun i => (q i : ℂ)) * Ptilde) = Mtilde := by
      ext m l
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        smul_eq_mul, Ptilde, Matrix.of_apply]
      by_cases h : q m = 0 ∨ q l = 0
      · simp only [h, ↓reduceIte, mul_zero, zero_mul, add_zero]
        exact (weightedMoment_eigenvector_vanish p ρ_s x m l h).symm
      · simp only [h, ↓reduceIte]
        push Not at h
        have hm : 0 < q m := lt_of_le_of_ne (ρ.psd.eigenvalues_nonneg m) (Ne.symm h.1)
        have hl : 0 < q l := lt_of_le_of_ne (ρ.psd.eigenvalues_nonneg l) (Ne.symm h.2)
        have hden : ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ)) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (optPred_denom_pos hm hl θ).ne'
        have hcomb :
            (((Real.sin θ) ^ 2 : ℝ) : ℂ) *
                (Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ)) * (q l : ℂ)) +
              (((Real.cos θ) ^ 2 : ℝ) : ℂ) *
                ((q m : ℂ) * (Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ)))) =
            Mtilde m l * ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ) /
              ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))) := by
          push_cast; ring
        rw [hcomb, div_self hden, mul_one]
    have hPρ : P * ρ.m = U * (Ptilde * Matrix.diagonal (fun i => (q i : ℂ))) * Uᴴ := by
      rw [hP_eq, hspec]
      calc U * Ptilde * Uᴴ * (U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ)
          = U * (Ptilde * (Uᴴ * U) * Matrix.diagonal (fun i => (q i : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Ptilde * Matrix.diagonal (fun i => (q i : ℂ))) * Uᴴ := by
              rw [hU_mul, Matrix.mul_one]
    have hρP : ρ.m * P = U * (Matrix.diagonal (fun i => (q i : ℂ)) * Ptilde) * Uᴴ := by
      rw [hP_eq, hspec]
      calc U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ * (U * Ptilde * Uᴴ)
          = U * (Matrix.diagonal (fun i => (q i : ℂ)) * (Uᴴ * U) * Ptilde) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (q i : ℂ)) * Ptilde) * Uᴴ := by
              rw [hU_mul, Matrix.mul_one]
    calc (((Real.sin θ) ^ 2 : ℝ) : ℂ) • (P * ρ.m) +
          (((Real.cos θ) ^ 2 : ℝ) : ℂ) • (ρ.m * P)
        = U * ((((Real.sin θ) ^ 2 : ℝ) : ℂ) • (Ptilde * Matrix.diagonal (fun i => (q i : ℂ))) +
            (((Real.cos θ) ^ 2 : ℝ) : ℂ) • (Matrix.diagonal (fun i => (q i : ℂ)) * Ptilde)) * Uᴴ := by
          rw [hPρ, hρP, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul]
      _ = U * Mtilde * Uᴴ := by rw [hdiag_eq]
      _ = (U * Uᴴ) * (weightedMoment p ρ_s x).mat * (U * Uᴴ) := by simp only [Mtilde, Matrix.mul_assoc]
      _ = (weightedMoment p ρ_s x).mat := by rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
  have horth : ∀ Q : Matrix d d ℂ,
      pairInner p ρ_s
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ P s).1,
                   (J_theta_target θ x s).2 - (J_theta θ P s).2))
        (J_theta θ Q) = 0 := by
    intro Q
    rw [pairInner_sub_left, pairInner_J_theta_target_J_theta, pairInner_J_theta_J_theta,
      hnorm_eq, (weightedMoment p ρ_s x).H, sub_self]
  have hnormSq : pairNormSq p ρ_s
      (fun s => ((J_theta_target θ x s).1 - (J_theta θ P s).1,
                 (J_theta_target θ x s).2 - (J_theta θ P s).2)) =
      probExpect p (fun s => (x s) ^ 2) - ((weightedMoment p ρ_s x).mat * P).trace.re := by
    have htar := pairNormSq_J_theta_target p ρ_s θ x
    unfold pairNormSq at htar ⊢
    rw [pairInner_sub_right, horth P, sub_zero, pairInner_sub_left,
      htar, pairInner_symm p ρ_s (J_theta θ P) (J_theta_target θ x),
      pairInner_J_theta_target_J_theta]
  have hpyth : ∀ Q : Matrix d d ℂ,
      pairNormSq p ρ_s
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ Q s).1,
                   (J_theta_target θ x s).2 - (J_theta θ Q s).2)) =
      pairNormSq p ρ_s
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ P s).1,
                   (J_theta_target θ x s).2 - (J_theta θ P s).2)) +
      pairNormSq p ρ_s (J_theta θ (P - Q)) := by
    intro Q
    let R : S → Matrix d d ℂ × Matrix d d ℂ :=
      fun s => ((J_theta_target θ x s).1 - (J_theta θ P s).1,
                (J_theta_target θ x s).2 - (J_theta θ P s).2)
    have hrew : (fun s => ((J_theta_target θ x s).1 - (J_theta θ Q s).1,
                           (J_theta_target θ x s).2 - (J_theta θ Q s).2)) =
        (fun s => ((R s).1 + (J_theta θ (P - Q) s).1,
                   (R s).2 + (J_theta θ (P - Q) s).2)) := by
      funext s
      simp only [R, J_theta, Matrix.conjTranspose_sub, smul_sub]
      ext <;> simp
    unfold pairNormSq
    rw [hrew, pairInner_add_left, pairInner_add_right, pairInner_add_right,
      show pairInner p ρ_s R (J_theta θ (P - Q)) = 0 from horth (P - Q),
      pairInner_symm p ρ_s (J_theta θ (P - Q)) R,
      show pairInner p ρ_s R (J_theta θ (P - Q)) = 0 from horth (P - Q)]
    ring
  exact ⟨hnorm_eq, horth, hnormSq, hpyth⟩

/-! ### Subsection 5.2: Pretty Good Measurement & Two-Kernels Identity (`eq:two-kernels`) -/

/-- Pseudoinverse square root `ρ^{-1/2}` (acting as `q_m^{-1/2}` on `supp(ρ)` and `0` on `ker(ρ)`). -/
def invSqrtMat {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) : Matrix d d ℂ :=
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  let q : d → ℝ := ρ.M.H.eigenvalues
  U * Matrix.diagonal (fun m => if q m = 0 then (0 : ℂ) else ((Real.sqrt (q m))⁻¹ : ℂ)) * Uᴴ

/-- Support projector of `ρ` in its eigenbasis. -/
def suppProjMat {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) : Matrix d d ℂ :=
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  let q : d → ℝ := ρ.M.H.eigenvalues
  U * Matrix.diagonal (fun m => if q m = 0 then (0 : ℂ) else 1) * Uᴴ

/-- Kernel projector `1 - suppProjMat ρ` of `ρ`. -/
def kerProjMat {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) : Matrix d d ℂ :=
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  let q : d → ℝ := ρ.M.H.eigenvalues
  U * Matrix.diagonal (fun m => if q m = 0 then (1 : ℂ) else 0) * Uᴴ

lemma invSqrtMat_herm {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) :
    (invSqrtMat ρ)ᴴ = invSqrtMat ρ := by
  unfold invSqrtMat
  dsimp only
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc]
  congr 2
  ext m l
  by_cases h : m = l
  · subst h
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
    split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ h]

lemma suppProjMat_add_kerProjMat {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) :
    suppProjMat ρ + kerProjMat ρ = 1 := by
  unfold suppProjMat kerProjMat
  dsimp only
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  have hU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  have hdiag : Matrix.diagonal (fun m => if ρ.M.H.eigenvalues m = 0 then (0 : ℂ) else 1) +
      Matrix.diagonal (fun m => if ρ.M.H.eigenvalues m = 0 then (1 : ℂ) else 0) = 1 := by
    ext m l
    by_cases h : m = l
    · subst h; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; split_ifs <;> simp
    · simp [Matrix.add_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [hdiag, Matrix.mul_one, hU]

lemma kerProjMat_psd {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) :
    (kerProjMat ρ).PosSemidef := by
  unfold kerProjMat
  dsimp only
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  let D : Matrix d d ℂ := Matrix.diagonal (fun m => if ρ.M.H.eigenvalues m = 0 then (1 : ℂ) else 0)
  have hD : Dᴴ * D = D := by
    ext m l
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    by_cases h : m = l
    · subst h; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]; split_ifs <;> simp
    · simp [Matrix.diagonal_apply_ne _ h]
  have heq : U * D * Uᴴ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dᴴ D, hD]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma invSqrtMat_mul_self_mul_invSqrtMat {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) :
    invSqrtMat ρ * ρ.m * invSqrtMat ρ = suppProjMat ρ := by
  unfold invSqrtMat suppProjMat
  dsimp only
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  let q : d → ℝ := ρ.M.H.eigenvalues
  have hU_mul : Uᴴ * U = 1 :=
    (Matrix.mem_unitaryGroup_iff' (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  have hspec : ρ.m = U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ := by
    simpa [U, q, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      ρ.M.H.spectral_theorem
  rw [hspec]
  have hmid :
      (U * Matrix.diagonal (fun m => if q m = 0 then (0 : ℂ) else ((Real.sqrt (q m))⁻¹ : ℂ)) * Uᴴ) *
      (U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ) *
      (U * Matrix.diagonal (fun m => if q m = 0 then (0 : ℂ) else ((Real.sqrt (q m))⁻¹ : ℂ)) * Uᴴ) =
      U * (Matrix.diagonal (fun m => if q m = 0 then (0 : ℂ) else ((Real.sqrt (q m))⁻¹ : ℂ)) *
        Matrix.diagonal (fun i => (q i : ℂ)) *
        Matrix.diagonal (fun m => if q m = 0 then (0 : ℂ) else ((Real.sqrt (q m))⁻¹ : ℂ))) * Uᴴ := by
    calc _ = U * Matrix.diagonal (fun m => if q m = 0 then (0 : ℂ) else ((Real.sqrt (q m))⁻¹ : ℂ)) *
            (Uᴴ * U) * Matrix.diagonal (fun i => (q i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun m => if q m = 0 then (0 : ℂ) else ((Real.sqrt (q m))⁻¹ : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU_mul]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmid]
  congr 2
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext m
  by_cases hm : q m = 0
  · simp only [hm, ↓reduceIte, mul_zero, zero_mul]
    exact (ite_eq_left_iff.mpr fun hc => (hc hm).elim).symm
  · simp only [hm, ↓reduceIte]
    have hpos : 0 < q m := lt_of_le_of_ne (ρ.psd.eigenvalues_nonneg m) (Ne.symm hm)
    have hsqrt_ne : (Real.sqrt (q m) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hsq : (Real.sqrt (q m) : ℂ) * (Real.sqrt (q m) : ℂ) = (q m : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    have hval : ((Real.sqrt (q m) : ℂ))⁻¹ * (q m : ℂ) * ((Real.sqrt (q m) : ℂ))⁻¹ = 1 := by
      rw [← hsq]; field_simp [hsqrt_ne]
    rw [hval]
    exact (ite_eq_right_iff.mpr fun hc => (hm hc).elim).symm

lemma kerProjMat_mul_component_eq_zero {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) {s : S} (hps : (p s : ℝ) ≠ 0) :
    kerProjMat (mixState p ρ_s) * (ρ_s s).m = 0 := by
  let ρ := mixState p ρ_s
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  let q : d → ℝ := ρ.M.H.eigenvalues
  have hU_mul : Uᴴ * U = 1 :=
    (Matrix.mem_unitaryGroup_iff' (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  have hU_mul' : U * Uᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  have h1 : Matrix.diagonal (fun m => if q m = 0 then (1 : ℂ) else 0) * (Uᴴ * (ρ_s s).m * U) = 0 := by
    ext m l
    simp only [Matrix.diagonal_mul, Matrix.zero_apply]
    by_cases hm : q m = 0
    · simp only [hm, ↓reduceIte, one_mul]
      exact ensemble_eigenvector_vanish p ρ_s s hps m l (Or.inl hm)
    · simp [hm]
  change (U * Matrix.diagonal (fun m => if q m = 0 then (1 : ℂ) else 0) * Uᴴ) * (ρ_s s).m = 0
  calc U * Matrix.diagonal (fun m => if q m = 0 then (1 : ℂ) else 0) * Uᴴ * (ρ_s s).m
      = U * (Matrix.diagonal (fun m => if q m = 0 then (1 : ℂ) else 0) * (Uᴴ * (ρ_s s).m * U)) * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [hU_mul', Matrix.mul_one]
    _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]

lemma suppProjMat_mul_component {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) {s : S} (hps : (p s : ℝ) ≠ 0) :
    suppProjMat (mixState p ρ_s) * (ρ_s s).m = (ρ_s s).m := by
  have hsum := suppProjMat_add_kerProjMat (mixState p ρ_s)
  have hker := kerProjMat_mul_component_eq_zero p ρ_s hps
  calc suppProjMat (mixState p ρ_s) * (ρ_s s).m
      = (suppProjMat (mixState p ρ_s) + kerProjMat (mixState p ρ_s)) * (ρ_s s).m := by
          rw [add_mul, hker, add_zero]
    _ = (ρ_s s).m := by rw [hsum, Matrix.one_mul]

private lemma pgmEffect_psd {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (s : S) :
    (invSqrtMat (mixState p ρ_s) * (ρ_s s).m * invSqrtMat (mixState p ρ_s) +
      kerProjMat (mixState p ρ_s)).PosSemidef := by
  let ρ := mixState p ρ_s
  have hE1 : (invSqrtMat ρ * (ρ_s s).m * invSqrtMat ρ).PosSemidef := by
    have hEq : invSqrtMat ρ * (ρ_s s).m * invSqrtMat ρ =
        invSqrtMat ρ * (ρ_s s).m * (invSqrtMat ρ)ᴴ := by rw [invSqrtMat_herm]
    rw [hEq]
    exact (ρ_s s).psd.mul_mul_conjTranspose_same (invSqrtMat ρ)
  exact hE1.add (kerProjMat_psd ρ)

private def pgmEffectBase {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (s : S) : HermitianMat d ℂ :=
  ⟨invSqrtMat (mixState p ρ_s) * (ρ_s s).m * invSqrtMat (mixState p ρ_s) +
      kerProjMat (mixState p ρ_s),
    by rw [selfAdjoint.mem_iff]; exact (pgmEffect_psd p ρ_s s).isHermitian⟩

/-- The genuine Pretty Good Measurement (square-root measurement) `POVM S d`
    (`sec_information.tex:150–151`), with effects
    `E_s = p_s (ρ^{-1/2} ρ_s ρ^{-1/2} + Π_{ker(ρ)})` summing to `I`. -/
def pgmPOVM {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) : POVM S d where
  mats := fun s => (p s : ℝ) • pgmEffectBase p ρ_s s
  nonneg := fun s => by
    rw [HermitianMat.zero_le_iff]
    let B : HermitianMat d ℂ := pgmEffectBase p ρ_s s
    have hB_nn : 0 ≤ B := HermitianMat.zero_le_iff.mpr (pgmEffect_psd p ρ_s s)
    have hmat : ((p s : ℝ) • B).mat =
        ((Real.sqrt (p s : ℝ) : ℂ) • B.sqrt.mat)ᴴ *
          ((Real.sqrt (p s : ℝ) : ℂ) • B.sqrt.mat) := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (prob_nonneg p s)]
      have hH := B.sqrt.H
      rw [hH, HermitianMat.sqrt_sq hB_nn]
      ext i j; simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]; rfl
    rw [hmat]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  normalized := by
    ext i j
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    let ρ := mixState p ρ_s
    have h1 : (∑ s : S, ((p s : ℝ) • pgmEffectBase p ρ_s s).mat) = 1 := by
      have hterm : ∀ s : S, ((p s : ℝ) • pgmEffectBase p ρ_s s).mat =
          invSqrtMat ρ * (((p s : ℝ) : ℂ) • (ρ_s s).m) * invSqrtMat ρ +
            ((p s : ℝ) : ℂ) • kerProjMat ρ := by
        intro s
        ext a b
        have hbase : (pgmEffectBase p ρ_s s).mat =
            invSqrtMat ρ * (ρ_s s).m * invSqrtMat ρ + kerProjMat ρ := rfl
        rw [HermitianMat.mat_smul, hbase]
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_mul,
          Complex.real_smul, smul_eq_mul]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, ← mixState_mat,
        ← Finset.sum_smul, ← Complex.ofReal_sum, p.normalized, Complex.ofReal_one, one_smul,
        invSqrtMat_mul_self_mul_invSqrtMat, suppProjMat_add_kerProjMat]
    exact congrFun₂ h1 i j

lemma pgmPOVM_prob {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) {t : S} (hpt : (p t : ℝ) ≠ 0) (s : S) :
    ((pgmPOVM p ρ_s).measure (ρ_s t) s : ℝ) =
      (p s : ℝ) * (invSqrtMat (mixState p ρ_s) * (ρ_s s).m * invSqrtMat (mixState p ρ_s) * (ρ_s t).m).trace.re := by
  change ⟪(pgmPOVM p ρ_s).mats s, (ρ_s t).M⟫ = _
  rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
  have hmat : ((pgmPOVM p ρ_s).mats s).mat =
      ((p s : ℝ) : ℂ) • (invSqrtMat (mixState p ρ_s) * (ρ_s s).m * invSqrtMat (mixState p ρ_s) +
        kerProjMat (mixState p ρ_s)) := by
    ext a b
    change ((p s : ℝ) • pgmEffectBase p ρ_s s).mat a b = _
    rw [HermitianMat.mat_smul]
    simp only [Matrix.smul_apply, Complex.real_smul]
    rfl
  rw [hmat, Matrix.smul_mul, add_mul,
    show kerProjMat (mixState p ρ_s) * (ρ_s t).M.mat = 0 from kerProjMat_mul_component_eq_zero p ρ_s hpt,
    add_zero, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- Exact marginal law of the PGM guess `tilde_χ` equals the prior `p` (`sec_information.tex:370`). -/
lemma pgmPOVM_marginal {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (s : S) :
    ∑ t : S, (p t : ℝ) * ((pgmPOVM p ρ_s).measure (ρ_s t) s : ℝ) = (p s : ℝ) := by
  by_cases hps : (p s : ℝ) = 0
  · rw [hps]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hpt : (p t : ℝ) = 0
    · simp [hpt]
    · rw [pgmPOVM_prob p ρ_s hpt s, hps, zero_mul, mul_zero]
  · have hterm : ∀ t : S,
        (p t : ℝ) * ((pgmPOVM p ρ_s).measure (ρ_s t) s : ℝ) =
        (p s : ℝ) * (invSqrtMat (mixState p ρ_s) * (ρ_s s).m * invSqrtMat (mixState p ρ_s) *
          (((p t : ℝ) : ℂ) • (ρ_s t).m)).trace.re := by
      intro t
      by_cases hpt : (p t : ℝ) = 0
      · simp [hpt]
      · rw [pgmPOVM_prob p ρ_s hpt s, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, ← mixState_mat]
    have htr : (invSqrtMat (mixState p ρ_s) * (ρ_s s).m * invSqrtMat (mixState p ρ_s) *
        (mixState p ρ_s).m).trace = 1 := by
      calc (invSqrtMat (mixState p ρ_s) * (ρ_s s).m * invSqrtMat (mixState p ρ_s) *
              (mixState p ρ_s).m).trace
          = (invSqrtMat (mixState p ρ_s) * ((ρ_s s).m * (invSqrtMat (mixState p ρ_s) *
              (mixState p ρ_s).m))).trace := by simp only [Matrix.mul_assoc]
        _ = ((ρ_s s).m * (invSqrtMat (mixState p ρ_s) * (mixState p ρ_s).m) *
              invSqrtMat (mixState p ρ_s)).trace := Matrix.trace_mul_comm _ _
        _ = ((ρ_s s).m * (invSqrtMat (mixState p ρ_s) * (mixState p ρ_s).m *
              invSqrtMat (mixState p ρ_s))).trace := by simp only [Matrix.mul_assoc]
        _ = ((ρ_s s).m * suppProjMat (mixState p ρ_s)).trace := by
              rw [invSqrtMat_mul_self_mul_invSqrtMat]
        _ = (suppProjMat (mixState p ρ_s) * (ρ_s s).m).trace := Matrix.trace_mul_comm _ _
        _ = (ρ_s s).m.trace := by rw [suppProjMat_mul_component p ρ_s hps]
        _ = 1 := (ρ_s s).tr'
    rw [htr, Complex.one_re, mul_one]

/-- PGM quadratic prediction risk `V(x) = (1/2) E[(x(χ) - x(tilde_χ))^2]` (`sec_information.tex:158`). -/
def pgmRisk {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (x : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s : S, (p s : ℝ) * ∑ t : S,
    ((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) * (x s - x t) ^ 2

lemma pgmRisk_eq_sub_trace {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (x : S → ℝ) :
    pgmRisk p ρ_s x =
      probExpect p (fun s => (x s) ^ 2) -
        ((weightedMoment p ρ_s x).mat *
          (invSqrtMat (mixState p ρ_s) * (weightedMoment p ρ_s x).mat *
            invSqrtMat (mixState p ρ_s))).trace.re := by
  unfold pgmRisk
  have h1 : ∀ s : S, ∑ t : S, ((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) * (x s - x t) ^ 2 =
      (x s) ^ 2 - 2 * x s * ∑ t : S, ((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) * x t +
        ∑ t : S, ((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) * (x t) ^ 2 := by
    intro s
    have hsum1 : ∑ t : S, ((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) = 1 :=
      ((pgmPOVM p ρ_s).measure (ρ_s s)).normalized
    have hexp : ∀ t : S, ((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) * (x s - x t) ^ 2 =
        ((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) * (x s) ^ 2 -
        2 * x s * (((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) * x t) +
        ((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) * (x t) ^ 2 := by intro t; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum1, one_mul]
  simp_rw [h1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hmarg : ∑ s : S, (p s : ℝ) * ∑ t : S, ((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) * (x t) ^ 2 =
      ∑ t : S, (p t : ℝ) * (x t) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hrew : ∀ s : S, (p s : ℝ) * (((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) * (x t) ^ 2) =
        ((p s : ℝ) * ((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ)) * (x t) ^ 2 := fun _ => by ring
    simp_rw [hrew, ← Finset.sum_mul, pgmPOVM_marginal]
  have hcross : ∑ s : S, (p s : ℝ) * (2 * x s * ∑ t : S, ((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) * x t) =
      2 * ((weightedMoment p ρ_s x).mat *
        (invSqrtMat (mixState p ρ_s) * (weightedMoment p ρ_s x).mat *
          invSqrtMat (mixState p ρ_s))).trace.re := by
    have hterm : ∀ s : S,
        (p s : ℝ) * (2 * x s * ∑ t : S, ((pgmPOVM p ρ_s).measure (ρ_s s) t : ℝ) * x t) =
        2 * ∑ t : S, ((((p s : ℝ) * x s : ℝ) : ℂ) • (ρ_s s).m *
          (invSqrtMat (mixState p ρ_s) * ((((p t : ℝ) * x t : ℝ) : ℂ) • (ρ_s t).m) *
            invSqrtMat (mixState p ρ_s))).trace.re := by
      intro s
      by_cases hps : (p s : ℝ) = 0
      · simp [hps]
      · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [pgmPOVM_prob p ρ_s hps t]
        have hcyc : ((ρ_s s).m * (invSqrtMat (mixState p ρ_s) * (ρ_s t).m * invSqrtMat (mixState p ρ_s))).trace =
            (invSqrtMat (mixState p ρ_s) * (ρ_s t).m * invSqrtMat (mixState p ρ_s) * (ρ_s s).m).trace :=
          Matrix.trace_mul_comm _ _
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hcyc]
        ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [weightedMoment_mat]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_comm]
  rw [hmarg, hcross]
  unfold probExpect
  ring

/-- Scalar two-kernels integral (`eq:two-kernels`, `sec_information.tex:364–366`):
    `(2 / π) ∫_0^{π/2} (sin² θ q_l + cos² θ q_m)⁻¹ dθ = (√(q_l q_m))⁻¹`. -/
lemma pgm_scalar_integral {ql qm : ℝ} (hql : 0 < ql) (hqm : 0 < qm) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((Real.sin θ) ^ 2 * ql + (Real.cos θ) ^ 2 * qm)⁻¹ =
    (Real.sqrt (ql * qm))⁻¹ := by
  let f : ℝ → ℝ := fun θ => ((Real.sin θ) ^ 2 * ql + (Real.cos θ) ^ 2 * qm)⁻¹
  have hf_cont : Continuous f := by
    refine Continuous.inv₀
      (((Real.continuous_sin.pow 2).mul continuous_const).add
        ((Real.continuous_cos.pow 2).mul continuous_const))
      fun θ => (optPred_denom_pos hqm hql θ).ne'
  let α : ℝ := Real.sqrt (ql / qm)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hql hqm)
  have hα_sq : α ^ 2 = ql / qm := Real.sq_sqrt (div_nonneg hql.le hqm.le)
  let F : ℝ → ℝ := fun θ => (Real.sqrt (ql * qm))⁻¹ * Real.arctan (α * Real.tan θ)
  have hftc : ∀ b ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∫ θ in (0 : ℝ)..b, f θ = F b := by
    intro b hb
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) b, HasDerivAt F (f θ) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le hb.1.le] at hθ
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], lt_of_le_of_lt hθ.2 hb.2⟩
      have htan : HasDerivAt Real.tan ((Real.cos θ) ^ 2)⁻¹ θ := by
        simpa [inv_pow] using Real.hasDerivAt_tan hcos_pos.ne'
      have hu : HasDerivAt (fun x => α * Real.tan x) (α * ((Real.cos θ) ^ 2)⁻¹) θ :=
        htan.const_mul α
      have harctan : HasDerivAt (fun x => Real.arctan (α * Real.tan x))
          ((1 + (α * Real.tan θ) ^ 2)⁻¹ * (α * ((Real.cos θ) ^ 2)⁻¹)) θ := by
        have h := (Real.hasDerivAt_arctan (α * Real.tan θ)).comp θ hu
        exact h.congr_deriv (by rw [one_div])
      have hF : HasDerivAt F
          ((Real.sqrt (ql * qm))⁻¹ * ((1 + (α * Real.tan θ) ^ 2)⁻¹ * (α * ((Real.cos θ) ^ 2)⁻¹))) θ :=
        harctan.const_mul _
      refine hF.congr_deriv ?_
      have hden_eq : (Real.cos θ) ^ 2 * (1 + (α * Real.tan θ) ^ 2) =
          ((Real.sin θ) ^ 2 * ql + (Real.cos θ) ^ 2 * qm) / qm := by
        rw [mul_pow, hα_sq, Real.tan_eq_sin_div_cos, div_pow]
        field_simp [hqm.ne', hcos_pos.ne']
        ring
      have hα_div : α / Real.sqrt (ql * qm) = qm⁻¹ := by
        dsimp [α]
        rw [Real.sqrt_div hql.le, Real.sqrt_mul hql.le]
        have hsq_l : 0 < Real.sqrt ql := Real.sqrt_pos.mpr hql
        have hsq_m : 0 < Real.sqrt qm := Real.sqrt_pos.mpr hqm
        have hsq : Real.sqrt qm * Real.sqrt qm = qm := Real.mul_self_sqrt hqm.le
        field_simp [hsq_l.ne', hsq_m.ne', hqm.ne']
        linarith
      have hden_pos : 0 < (Real.sin θ) ^ 2 * ql + (Real.cos θ) ^ 2 * qm := optPred_denom_pos hqm hql θ
      have hden2 : (1 + (α * Real.tan θ) ^ 2) * (Real.cos θ) ^ 2 =
          ((Real.sin θ) ^ 2 * ql + (Real.cos θ) ^ 2 * qm) / qm := by linarith
      dsimp [f]
      calc (Real.sqrt (ql * qm))⁻¹ * ((1 + (α * Real.tan θ) ^ 2)⁻¹ * (α * ((Real.cos θ) ^ 2)⁻¹))
          = (α / Real.sqrt (ql * qm)) * (((1 + (α * Real.tan θ) ^ 2) * (Real.cos θ) ^ 2)⁻¹) := by
              rw [mul_inv]; ring
        _ = qm⁻¹ * ((((Real.sin θ) ^ 2 * ql + (Real.cos θ) ^ 2 * qm) / qm)⁻¹) := by
              rw [hα_div, hden2]
        _ = ((Real.sin θ) ^ 2 * ql + (Real.cos θ) ^ 2 * qm)⁻¹ := by
              field_simp [hqm.ne', hden_pos.ne']
    have hint : IntervalIntegrable f MeasureTheory.volume 0 b := hf_cont.intervalIntegrable 0 b
    have h0 : F 0 = 0 := by simp [F]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, h0, sub_zero]
  -- Take b → (π/2)⁻
  have hlim_lhs : Filter.Tendsto (fun b => ∫ θ in (0 : ℝ)..b, f θ)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (nhds (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ)) := by
    have hcont_int : Continuous (fun b => ∫ θ in (0 : ℝ)..b, f θ) :=
      intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0
    exact hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Filter.Tendsto F (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (nhds ((Real.sqrt (ql * qm))⁻¹ * (Real.pi / 2))) := by
    have hsin : Filter.Tendsto Real.sin (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 1) := by
      have h1 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
      rw [← h1]
      exact Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hcos : Filter.Tendsto Real.cos (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
        rw [← h0]
        exact Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with θ hθ
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have htan : Filter.Tendsto Real.tan (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      let M' : ℝ := max M 0 + 1
      have hM'_pos : 0 < M' := by dsimp [M']; linarith [le_max_right M 0]
      have hM_le : M ≤ M' := by dsimp [M']; linarith [le_max_left M 0]
      have hsin_ev : ∀ᶠ θ in nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)), (1 / 2 : ℝ) < Real.sin θ :=
        hsin.eventually (lt_mem_nhds (by norm_num))
      have hcos_lt : ∀ᶠ θ in nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)), Real.cos θ < (2 * M')⁻¹ :=
        (hcos.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (inv_pos.mpr (by linarith)))
      have hcos_pos_ev : ∀ᶠ θ in nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)), 0 < Real.cos θ := by
        filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with θ hθ
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      filter_upwards [hsin_ev, hcos_lt, hcos_pos_ev] with θ hs hc hcp
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcp]
      have h1 : M' * Real.cos θ < M' * (2 * M')⁻¹ := mul_lt_mul_of_pos_left hc hM'_pos
      have h2 : M' * (2 * M')⁻¹ = 1 / 2 := by field_simp [hM'_pos.ne']
      have h3 : M * Real.cos θ ≤ M' * Real.cos θ := mul_le_mul_of_nonneg_right hM_le hcp.le
      linarith
    have hmul : Filter.Tendsto (fun θ => α * Real.tan θ)
        (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hα_pos htan
    have harctan : Filter.Tendsto (fun θ => Real.arctan (α * Real.tan θ))
        (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul
    exact harctan.const_mul _
  have heq_ev : (fun b => ∫ θ in (0 : ℝ)..b, f θ) =ᶠ[nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))] F := by
    filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with b hb
    exact hftc b hb
  have hint_eq : ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ = (Real.sqrt (ql * qm))⁻¹ * (Real.pi / 2) :=
    tendsto_nhds_unique (hlim_lhs.congr' heq_ev) hlim_rhs
  rw [hint_eq]
  field_simp [Real.pi_pos.ne']

lemma intervalIntegrable_finsetSum {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun θ => ∑ i ∈ s, f i θ) MeasureTheory.volume a b := by
  have h : (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, f i := by
    funext θ; exact (Finset.sum_apply θ s f).symm
  rw [h]
  exact IntervalIntegrable.sum s hf

/-- **Two-Kernels PGM Identity (`eq:two-kernels`, `sec_information.tex:363–371`)**:
    Averaging the optimal adjoint-pair predictor `P_θ = optPred p ρ_s θ x` uniformly over
    `θ ∈ (0, π / 2)` yields the exact Pretty Good Measurement operator `ρ^{-1/2} M_x ρ^{-1/2}`,
    and averaging the minimum squared error `‖J_θ(x I) - J_θ(P_θ)‖²` equals the exact PGM
    quadratic prediction risk `V(x) = (1/2) E[(x(χ) - x(tilde_χ))²]`. -/
theorem two_kernels_pgm_identity {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (x : S → ℝ) :
    let ρ := mixState p ρ_s
    (∀ i j : d,
      ((2 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), optPred p ρ_s θ x i j =
        (invSqrtMat ρ * (weightedMoment p ρ_s x).mat * invSqrtMat ρ) i j) ∧
    (pgmRisk p ρ_s x =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        pairNormSq p ρ_s
          (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p ρ_s θ x) s).1,
                     (J_theta_target θ x s).2 - (J_theta θ (optPred p ρ_s θ x) s).2))) := by
  intro ρ
  let U : Matrix d d ℂ := ρ.M.H.eigenvectorUnitary.val
  let q : d → ℝ := ρ.M.H.eigenvalues
  let Mtilde : Matrix d d ℂ := Uᴴ * (weightedMoment p ρ_s x).mat * U
  have hU_mul : Uᴴ * U = 1 :=
    (Matrix.mem_unitaryGroup_iff' (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  have hU_mul' : U * Uᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff (A := U)).mp ρ.M.H.eigenvectorUnitary.2
  have hdiag_int : ∀ m l : d,
      ((2 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (if q m = 0 ∨ q l = 0 then (0 : ℂ)
          else Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))) =
      (if q m = 0 ∨ q l = 0 then (0 : ℂ)
        else Mtilde m l * (((Real.sqrt (q m * q l))⁻¹ : ℝ) : ℂ)) := by
    intro m l
    by_cases h : q m = 0 ∨ q l = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      push Not at h
      have hm : 0 < q m := lt_of_le_of_ne (ρ.psd.eigenvalues_nonneg m) (Ne.symm h.1)
      have hl : 0 < q l := lt_of_le_of_ne (ρ.psd.eigenvalues_nonneg l) (Ne.symm h.2)
      have hrew : (fun θ : ℝ => Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))) =
          fun θ => Mtilde m l * (((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m)⁻¹ : ℝ) : ℂ)) := by
        funext θ; rw [div_eq_mul_inv, Complex.ofReal_inv]
      rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      have hsc := pgm_scalar_integral hl hm
      rw [mul_comm (q l) (q m)] at hsc
      calc ((2 / Real.pi : ℝ) : ℂ) * (Mtilde m l * ((∫ θ in (0 : ℝ)..(Real.pi / 2),
              ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m)⁻¹ : ℝ) : ℂ))
          = Mtilde m l * (((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
              ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m)⁻¹ : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul]; ring
        _ = Mtilde m l * (((Real.sqrt (q m * q l))⁻¹ : ℝ) : ℂ) := by rw [hsc]
  have hentry : ∀ i j : d,
      ((2 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), optPred p ρ_s θ x i j =
        (invSqrtMat ρ * (weightedMoment p ρ_s x).mat * invSqrtMat ρ) i j := by
    intro i j
    have hcont_P : ∀ m l : d, IntervalIntegrable
        (fun θ : ℝ => if q m = 0 ∨ q l = 0 then (0 : ℂ)
          else Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ)))
        MeasureTheory.volume 0 (Real.pi / 2) := by
      intro m l
      by_cases h : q m = 0 ∨ q l = 0
      · simp only [h, ↓reduceIte]; exact intervalIntegrable_const
      · simp only [h, ↓reduceIte]
        push Not at h
        have hm : 0 < q m := lt_of_le_of_ne (ρ.psd.eigenvalues_nonneg m) (Ne.symm h.1)
        have hl : 0 < q l := lt_of_le_of_ne (ρ.psd.eigenvalues_nonneg l) (Ne.symm h.2)
        refine (Continuous.div continuous_const
          (Complex.continuous_ofReal.comp (((Real.continuous_sin.pow 2).mul continuous_const).add
            ((Real.continuous_cos.pow 2).mul continuous_const)))
          (fun θ => Complex.ofReal_ne_zero.mpr (optPred_denom_pos hm hl θ).ne')).intervalIntegrable _ _
    have hopt_ij : ∀ θ : ℝ, optPred p ρ_s θ x i j =
        ∑ m : d, ∑ l : d, U i m *
          (if q m = 0 ∨ q l = 0 then (0 : ℂ)
            else Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))) *
          Uᴴ l j := by
      intro θ
      let Ptilde : Matrix d d ℂ := Matrix.of fun m l =>
        if q m = 0 ∨ q l = 0 then (0 : ℂ)
        else Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))
      change (U * Ptilde * Uᴴ) i j = _
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [Ptilde, Matrix.of_apply]
    simp_rw [hopt_ij]
    have hint_m : ∀ m : d, IntervalIntegrable
        (fun θ : ℝ => ∑ l : d, U i m *
          (if q m = 0 ∨ q l = 0 then (0 : ℂ)
            else Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))) *
          Uᴴ l j) MeasureTheory.volume 0 (Real.pi / 2) := fun m =>
      intervalIntegrable_finsetSum Finset.univ _ fun l _ =>
        ((hcont_P m l).const_mul (U i m)).mul_const (Uᴴ l j)
    rw [intervalIntegral.integral_finsetSum fun m _ => hint_m m]
    have hinner_int : ∀ m : d,
        ∫ θ in (0 : ℝ)..(Real.pi / 2), ∑ l : d, U i m *
          (if q m = 0 ∨ q l = 0 then (0 : ℂ)
            else Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))) *
          Uᴴ l j =
        ∑ l : d, U i m * (∫ θ in (0 : ℝ)..(Real.pi / 2),
          (if q m = 0 ∨ q l = 0 then (0 : ℂ)
            else Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ)))) *
          Uᴴ l j := by
      intro m
      rw [intervalIntegral.integral_finsetSum fun l _ => ((hcont_P m l).const_mul (U i m)).mul_const (Uᴴ l j)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    simp_rw [hinner_int, Finset.mul_sum]
    have hmove : ∀ m l : d,
        ((2 / Real.pi : ℝ) : ℂ) * (U i m * (∫ θ in (0 : ℝ)..(Real.pi / 2),
          (if q m = 0 ∨ q l = 0 then (0 : ℂ)
            else Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ)))) * Uᴴ l j) =
        U i m * (((2 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (if q m = 0 ∨ q l = 0 then (0 : ℂ)
            else Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ)))) * Uᴴ l j :=
      fun _ _ => by ring
    simp_rw [hmove, hdiag_int]
    -- Compare with (invSqrtMat ρ * M_x * invSqrtMat ρ) i j
    have hrhs : invSqrtMat ρ * (weightedMoment p ρ_s x).mat * invSqrtMat ρ =
        U * (Matrix.of fun m l => if q m = 0 ∨ q l = 0 then (0 : ℂ)
          else Mtilde m l * (((Real.sqrt (q m * q l))⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      unfold invSqrtMat
      dsimp only
      have h1 : (U * Matrix.diagonal (fun m => if q m = 0 then (0 : ℂ) else ((Real.sqrt (q m))⁻¹ : ℂ)) * Uᴴ) *
          (weightedMoment p ρ_s x).mat *
          (U * Matrix.diagonal (fun m => if q m = 0 then (0 : ℂ) else ((Real.sqrt (q m))⁻¹ : ℂ)) * Uᴴ) =
          U * (Matrix.diagonal (fun m => if q m = 0 then (0 : ℂ) else ((Real.sqrt (q m))⁻¹ : ℂ)) *
            Mtilde *
            Matrix.diagonal (fun m => if q m = 0 then (0 : ℂ) else ((Real.sqrt (q m))⁻¹ : ℂ))) * Uᴴ := by
        simp only [Mtilde, Matrix.mul_assoc]
      rw [h1]
      congr 2
      ext m l
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
      by_cases hm : q m = 0
      · simp [hm]
      · by_cases hl : q l = 0
        · simp [hm, hl]
        · simp only [hm, hl, or_self, ↓reduceIte]
          have hm_nn : 0 ≤ q m := ρ.psd.eigenvalues_nonneg m
          rw [Real.sqrt_mul hm_nn, mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_inv]
          ring
    rw [hrhs]
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  refine ⟨hentry, ?_⟩
  rw [pgmRisk_eq_sub_trace]
  have hnorm_eq : ∀ θ : ℝ,
      pairNormSq p ρ_s
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p ρ_s θ x) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (optPred p ρ_s θ x) s).2)) =
      probExpect p (fun s => (x s) ^ 2) - ((weightedMoment p ρ_s x).mat * optPred p ρ_s θ x).trace.re :=
    fun θ => (adjoint_pair_normal_eq p ρ_s θ x).2.2.1
  simp_rw [hnorm_eq]
  have htr_cont : Continuous (fun θ : ℝ => ((weightedMoment p ρ_s x).mat * optPred p ρ_s θ x).trace.re) :=
    Complex.continuous_re.comp ((continuous_const.mul (optPred_continuous p ρ_s x)).matrix_trace)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (htr_cont.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub]
  have hconst : (2 / Real.pi) * (Real.pi / 2 * probExpect p (fun s => (x s) ^ 2)) =
      probExpect p (fun s => (x s) ^ 2) := by
    field_simp [Real.pi_pos.ne']
  rw [hconst]
  congr 1
  have htr_int : (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((weightedMoment p ρ_s x).mat * optPred p ρ_s θ x).trace.re =
      ((weightedMoment p ρ_s x).mat *
        (invSqrtMat ρ * (weightedMoment p ρ_s x).mat * invSqrtMat ρ)).trace.re := by
    have hcont_entry : ∀ i j : d, IntervalIntegrable (fun θ : ℝ => optPred p ρ_s θ x i j)
        MeasureTheory.volume 0 (Real.pi / 2) := fun i j =>
      ((continuous_apply j).comp ((continuous_apply i).comp (optPred_continuous p ρ_s x))).intervalIntegrable _ _
    have hre : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((weightedMoment p ρ_s x).mat * optPred p ρ_s θ x).trace.re =
        (∫ θ in (0 : ℝ)..(Real.pi / 2), ((weightedMoment p ρ_s x).mat * optPred p ρ_s θ x).trace).re := by
      have hcont_tr : Continuous (fun θ : ℝ => ((weightedMoment p ρ_s x).mat * optPred p ρ_s θ x).trace) :=
        (continuous_const.mul (optPred_continuous p ρ_s x)).matrix_trace
      exact Complex.reCLM.intervalIntegral_comp_comm
        (hcont_tr.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
    rw [hre]
    have htr_c : ((2 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((weightedMoment p ρ_s x).mat * optPred p ρ_s θ x).trace =
        ((weightedMoment p ρ_s x).mat *
          (invSqrtMat ρ * (weightedMoment p ρ_s x).mat * invSqrtMat ρ)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply]
      have hL : ∀ θ : ℝ, ∑ i : d, ((weightedMoment p ρ_s x).mat * optPred p ρ_s θ x) i i =
          ∑ i : d, ∑ j : d, (weightedMoment p ρ_s x).mat i j * optPred p ρ_s θ x j i :=
        fun θ => Finset.sum_congr rfl fun i _ => Matrix.mul_apply
      have hR : ∑ i : d, ((weightedMoment p ρ_s x).mat *
            (invSqrtMat ρ * (weightedMoment p ρ_s x).mat * invSqrtMat ρ)) i i =
          ∑ i : d, ∑ j : d, (weightedMoment p ρ_s x).mat i j *
            (invSqrtMat ρ * (weightedMoment p ρ_s x).mat * invSqrtMat ρ) j i :=
        Finset.sum_congr rfl fun i _ => Matrix.mul_apply
      simp_rw [hL]
      rw [hR]
      have hint_i : ∀ i : d, IntervalIntegrable
          (fun θ : ℝ => ∑ j : d, (weightedMoment p ρ_s x).mat i j * optPred p ρ_s θ x j i)
          MeasureTheory.volume 0 (Real.pi / 2) := fun i =>
        intervalIntegrable_finsetSum Finset.univ _ fun j _ => (hcont_entry j i).const_mul _
      rw [intervalIntegral.integral_finsetSum fun i _ => hint_i i]
      have hinner : ∀ i : d,
          ∫ θ in (0 : ℝ)..(Real.pi / 2), ∑ j : d, (weightedMoment p ρ_s x).mat i j * optPred p ρ_s θ x j i =
          ∑ j : d, (weightedMoment p ρ_s x).mat i j * ∫ θ in (0 : ℝ)..(Real.pi / 2), optPred p ρ_s θ x j i := by
        intro i
        rw [intervalIntegral.integral_finsetSum fun j _ => (hcont_entry j i).const_mul _]
        refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
      simp_rw [hinner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← hentry j i]; ring
    have hre2 := congrArg Complex.re htr_c
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre2
  exact htr_int.symm

/-! ### Subsection 5.3: Constant-Rank Von Neumann Entropy Calculus & `controlled_entropy_deriv` -/

/-- Spectral matrix form of continuous functional calculus:
    `(A.cfc f).mat = U diag(f(λ_i)) Uᴴ`. -/
lemma cfc_toMat_spectral {m : Type} [Fintype m] [DecidableEq m]
    (A : HermitianMat m ℂ) (f : ℝ → ℝ) :
    (A.cfc f).mat =
      A.H.eigenvectorUnitary.val * Matrix.diagonal (fun i => (f (A.H.eigenvalues i) : ℂ)) *
        A.H.eigenvectorUnitary.valᴴ := by
  rw [A.mat_cfc, A.H.cfc_eq, Matrix.IsHermitian.cfc]
  simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal]

/-- Coordinatewise matrix calculus helpers (working under the default `Pi` topology on `Matrix`). -/
lemma matrix_hasDerivAt_entry {m n : Type} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {u₀ : ℝ}
    (h : HasDerivAt A A' u₀) (i : m) (j : n) :
    HasDerivAt (fun u => A u i j) (A' i j) u₀ :=
  (hasDerivAt_pi.mp ((hasDerivAt_pi.mp h) i)) j

lemma matrix_hasDerivAt_continuousAt {m n : Type} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {u₀ : ℝ}
    (h : HasDerivAt A A' u₀) : ContinuousAt A u₀ :=
  continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (matrix_hasDerivAt_entry h i j).continuousAt

private lemma matrix_hasDerivAt_tendsto_slope {m n : Type} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {u₀ : ℝ}
    (h : HasDerivAt A A' u₀) :
    Filter.Tendsto (fun u => (u - u₀)⁻¹ • (A u - A u₀)) (nhdsWithin u₀ {u₀}ᶜ) (nhds A') :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => by
    have h1 := hasDerivAt_iff_tendsto_slope.mp (matrix_hasDerivAt_entry h i j)
    have hrew : (fun u : ℝ => ((u - u₀)⁻¹ • (A u - A u₀)) i j) = slope (fun u => A u i j) u₀ := by
      funext u
      simp only [slope, vsub_eq_sub, Matrix.smul_apply, Matrix.sub_apply]
    simpa only [hrew] using h1

private lemma matrix_hasDerivAt_conjTranspose {m n : Type} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {u₀ : ℝ}
    (h : HasDerivAt A A' u₀) :
    HasDerivAt (fun u => (A u)ᴴ) A'ᴴ u₀ :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt u₀ (matrix_hasDerivAt_entry h j i)

private lemma matrix_hasDerivAt_mul {m k n : Type} [Fintype m] [Fintype k] [Fintype n]
    {A : ℝ → Matrix m k ℂ} {A' : Matrix m k ℂ}
    {B : ℝ → Matrix k n ℂ} {B' : Matrix k n ℂ} {u₀ : ℝ}
    (hA : HasDerivAt A A' u₀) (hB : HasDerivAt B B' u₀) :
    HasDerivAt (fun u => A u * B u) (A' * B u₀ + A u₀ * B') u₀ :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => by
    have hfn : (fun u => (A u * B u) i j) = ∑ l : k, fun u => A u i l * B u l j := by
      funext u; rw [Matrix.mul_apply, Finset.sum_apply]
    have hder : (A' * B u₀ + A u₀ * B') i j = ∑ l : k, (A' i l * B u₀ l j + A u₀ i l * B' l j) := by
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    rw [hfn, hder]
    exact HasDerivAt.sum (u := Finset.univ) fun l _ =>
      (matrix_hasDerivAt_entry hA i l).mul (matrix_hasDerivAt_entry hB l j)

lemma matrix_hasDerivAt_const_mul {m k n : Type} [Fintype m] [Fintype k] [Fintype n]
    (L : Matrix m k ℂ) {A : ℝ → Matrix k n ℂ} {A' : Matrix k n ℂ} {u₀ : ℝ}
    (hA : HasDerivAt A A' u₀) :
    HasDerivAt (fun u => L * A u) (L * A') u₀ :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => by
    have hfn : (fun u => (L * A u) i j) = ∑ l : k, fun u => L i l * A u l j := by
      funext u; rw [Matrix.mul_apply, Finset.sum_apply]
    rw [hfn, Matrix.mul_apply]
    exact HasDerivAt.sum (u := Finset.univ) fun l _ => (matrix_hasDerivAt_entry hA l j).const_mul (L i l)

lemma matrix_hasDerivAt_mul_const {m k n : Type} [Fintype m] [Fintype k] [Fintype n]
    {A : ℝ → Matrix m k ℂ} {A' : Matrix m k ℂ} (R : Matrix k n ℂ) {u₀ : ℝ}
    (hA : HasDerivAt A A' u₀) :
    HasDerivAt (fun u => A u * R) (A' * R) u₀ :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => by
    have hfn : (fun u => (A u * R) i j) = ∑ l : k, fun u => A u i l * R l j := by
      funext u; rw [Matrix.mul_apply, Finset.sum_apply]
    rw [hfn, Matrix.mul_apply]
    exact HasDerivAt.sum (u := Finset.univ) fun l _ => (matrix_hasDerivAt_entry hA i l).mul_const (R l j)

private lemma matrix_hasDerivAt_congr_of_eventuallyEq {m n : Type} [Fintype m] [Fintype n]
    {A B : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {u₀ : ℝ}
    (hA : HasDerivAt A A' u₀) (heq : B =ᶠ[nhds u₀] A) :
    HasDerivAt B A' u₀ :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    (matrix_hasDerivAt_entry hA i j).congr_of_eventuallyEq (heq.mono fun _ hu => congrFun₂ hu i j)

/-- Klein's inequality for positive definite Hermitian matrices of equal trace:
    `⟪A, A.log - B.log⟫ ≥ 0` (`sec_information.tex` support calculus). -/
lemma klein_ineq_posDef {m : Type} [Fintype m] [DecidableEq m]
    {A B : HermitianMat m ℂ} (hA : A.mat.PosDef) (hB : B.mat.PosDef)
    (htr : A.trace = B.trace) :
    0 ≤ ⟪A, A.log - B.log⟫ := by
  let UA : Matrix m m ℂ := A.H.eigenvectorUnitary.val
  let UB : Matrix m m ℂ := B.H.eigenvectorUnitary.val
  let lamA : m → ℝ := A.H.eigenvalues
  let lamB : m → ℝ := B.H.eigenvalues
  let W : Matrix m m ℂ := UAᴴ * UB
  have hUA_mul : UAᴴ * UA = 1 := (Matrix.mem_unitaryGroup_iff' (A := UA)).mp A.H.eigenvectorUnitary.2
  have hUA_mul' : UA * UAᴴ = 1 := (Matrix.mem_unitaryGroup_iff (A := UA)).mp A.H.eigenvectorUnitary.2
  have hUB_mul : UBᴴ * UB = 1 := (Matrix.mem_unitaryGroup_iff' (A := UB)).mp B.H.eigenvectorUnitary.2
  have hUB_mul' : UB * UBᴴ = 1 := (Matrix.mem_unitaryGroup_iff (A := UB)).mp B.H.eigenvectorUnitary.2
  have hW_row : ∀ i : m, ∑ j : m, ‖W i j‖ ^ 2 = 1 := by
    intro i
    have h1 : (W * Wᴴ) i i = 1 := by
      have hWW : W * Wᴴ = 1 := by
        dsimp [W]
        calc UAᴴ * UB * (UAᴴ * UB)ᴴ
            = UAᴴ * (UB * UBᴴ) * UA := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [hUB_mul', Matrix.mul_one, hUA_mul]
      rw [hWW, Matrix.one_apply_eq]
    have h2 : (W * Wᴴ) i i = ∑ j : m, ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    have h3 := congrArg Complex.re (h2.symm.trans h1)
    rw [Complex.re_sum] at h3
    simpa only [Complex.ofReal_re, Complex.one_re] using h3
  have hW_col : ∀ j : m, ∑ i : m, ‖W i j‖ ^ 2 = 1 := by
    intro j
    have h1 : (Wᴴ * W) j j = 1 := by
      have hWW : Wᴴ * W = 1 := by
        dsimp [W]
        calc (UAᴴ * UB)ᴴ * (UAᴴ * UB)
            = UBᴴ * (UA * UAᴴ) * UB := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [hUA_mul', Matrix.mul_one, hUB_mul]
      rw [hWW, Matrix.one_apply_eq]
    have h2 : (Wᴴ * W) j j = ∑ i : m, ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have h3 := congrArg Complex.re (h2.symm.trans h1)
    rw [Complex.re_sum] at h3
    simpa only [Complex.ofReal_re, Complex.one_re] using h3
  have hspecA : A.mat = UA * Matrix.diagonal (fun i => (lamA i : ℂ)) * UAᴴ := by
    simpa [UA, lamA, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      A.H.spectral_theorem
  have hlogA : A.log.mat = UA * Matrix.diagonal (fun i => (Real.log (lamA i) : ℂ)) * UAᴴ :=
    cfc_toMat_spectral A Real.log
  have hlogB : B.log.mat = UB * Matrix.diagonal (fun j => (Real.log (lamB j) : ℂ)) * UBᴴ :=
    cfc_toMat_spectral B Real.log
  have htrAA : (A.mat * A.log.mat).trace.re = ∑ i : m, lamA i * Real.log (lamA i) := by
    have h1 : (A.mat * A.log.mat).trace = ∑ i : m, ((lamA i * Real.log (lamA i) : ℝ) : ℂ) := by
      rw [hspecA, hlogA]
      calc (UA * Matrix.diagonal (fun i => (lamA i : ℂ)) * UAᴴ *
              (UA * Matrix.diagonal (fun i => (Real.log (lamA i) : ℂ)) * UAᴴ)).trace
          = (UA * (Matrix.diagonal (fun i => (lamA i : ℂ)) * (UAᴴ * UA) *
              Matrix.diagonal (fun i => (Real.log (lamA i) : ℂ))) * UAᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (lamA i : ℂ)) *
              Matrix.diagonal (fun i => (Real.log (lamA i) : ℂ))).trace := by
              rw [hUA_mul, Matrix.mul_one, Matrix.trace_mul_cycle, hUA_mul, Matrix.one_mul]
        _ = ∑ i : m, ((lamA i * Real.log (lamA i) : ℝ) : ℂ) := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
              refine Finset.sum_congr rfl fun i _ => (Complex.ofReal_mul _ _).symm
    rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  have htrAB : (A.mat * B.log.mat).trace.re =
      ∑ i : m, ∑ j : m, ‖W i j‖ ^ 2 * (lamA i * Real.log (lamB j)) := by
    have h1 : (A.mat * B.log.mat).trace =
        (Matrix.diagonal (fun i => (lamA i : ℂ)) * W *
          Matrix.diagonal (fun j => (Real.log (lamB j) : ℂ)) * Wᴴ).trace := by
      rw [hspecA, hlogB]
      dsimp [W]
      calc (UA * Matrix.diagonal (fun i => (lamA i : ℂ)) * UAᴴ *
              (UB * Matrix.diagonal (fun j => (Real.log (lamB j) : ℂ)) * UBᴴ)).trace
          = (UA * (Matrix.diagonal (fun i => (lamA i : ℂ)) * (UAᴴ * UB) *
              Matrix.diagonal (fun j => (Real.log (lamB j) : ℂ)) * UBᴴ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (lamA i : ℂ)) * (UAᴴ * UB) *
              Matrix.diagonal (fun j => (Real.log (lamB j) : ℂ)) * (UBᴴ * UA)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h1]
    have h2 : (Matrix.diagonal (fun i => (lamA i : ℂ)) * W *
          Matrix.diagonal (fun j => (Real.log (lamB j) : ℂ)) * Wᴴ).trace =
        ∑ i : m, ∑ j : m, ((‖W i j‖ ^ 2 * (lamA i * Real.log (lamB j)) : ℝ) : ℂ) := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
      have hw : W i j * star (W i j) = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, ← hw]
      ring
    rw [h2, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
  have htrA_sum : ∑ i : m, lamA i = A.trace := HermitianMat.sum_eigenvalues_eq_trace A
  have htrB_sum : ∑ j : m, lamB j = B.trace := HermitianMat.sum_eigenvalues_eq_trace B
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.mat_sub, Matrix.mul_sub, Matrix.trace_sub,
    RCLike.re_to_complex, Complex.sub_re, htrAA, htrAB]
  have hzero : ∑ i : m, ∑ j : m, ‖W i j‖ ^ 2 * (lamA i - lamB j) = 0 := by
    have hsplit : ∀ i : m, ∑ j : m, ‖W i j‖ ^ 2 * (lamA i - lamB j) =
        lamA i - ∑ j : m, ‖W i j‖ ^ 2 * lamB j := by
      intro i
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW_row i, one_mul]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    have hcol : ∀ j : m, ∑ i : m, ‖W i j‖ ^ 2 * lamB j = lamB j := fun j => by
      rw [← Finset.sum_mul, hW_col j, one_mul]
    simp_rw [hcol, htrA_sum, htrB_sum, htr, sub_self]
  have hrew : (∑ i : m, lamA i * Real.log (lamA i)) -
      ∑ i : m, ∑ j : m, ‖W i j‖ ^ 2 * (lamA i * Real.log (lamB j)) =
      ∑ i : m, ∑ j : m, ‖W i j‖ ^ 2 *
        (lamA i * (Real.log (lamA i) - Real.log (lamB j)) - (lamA i - lamB j)) := by
    have h1 : ∀ i : m, lamA i * Real.log (lamA i) =
        ∑ j : m, ‖W i j‖ ^ 2 * (lamA i * Real.log (lamA i)) := fun i => by
      rw [← Finset.sum_mul, hW_row i, one_mul]
    conv_lhs => rw [Finset.sum_congr rfl fun i _ => h1 i]
    rw [← Finset.sum_sub_distrib]
    have hcomb : (∑ i : m, ((∑ j : m, ‖W i j‖ ^ 2 * (lamA i * Real.log (lamA i))) -
          ∑ j : m, ‖W i j‖ ^ 2 * (lamA i * Real.log (lamB j)))) -
        (∑ i : m, ∑ j : m, ‖W i j‖ ^ 2 * (lamA i - lamB j)) =
        ∑ i : m, ∑ j : m, ‖W i j‖ ^ 2 *
          (lamA i * (Real.log (lamA i) - Real.log (lamB j)) - (lamA i - lamB j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith [hzero, hcomb]
  rw [hrew]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) ?_
  have ha : 0 < lamA i := hA.eigenvalues_pos i
  have hb : 0 < lamB j := hB.eigenvalues_pos j
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at hmul
  linarith

/-- Continuity of `X ↦ X.cfc f` at every positive definite `A` whenever `f` is continuous on `(0, ∞)`. -/
lemma continuousAt_cfc_posDef {m : Type} [Fintype m] [DecidableEq m]
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0))
    {A : HermitianMat m ℂ} (hA : A.mat.PosDef) :
    ContinuousAt (fun X : HermitianMat m ℂ => X.cfc f) A := by
  rcases isEmpty_or_nonempty m with _ | hne
  · exact continuous_of_discreteTopology.continuousAt
  · let δ : ℝ := (Finset.univ.inf' Finset.univ_nonempty A.H.eigenvalues) / 2
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty A.H.eigenvalues :=
        (Finset.lt_inf'_iff _).mpr fun i _ => hA.eigenvalues_pos i
      linarith
    let g : ℝ → ℝ := fun t => f (max t δ)
    have hg_cont : Continuous g :=
      hf.comp_continuous (continuous_id.max continuous_const) fun t =>
        lt_of_lt_of_le hδ_pos (le_max_right t δ)
    have hcont : ContinuousAt (fun X : HermitianMat m ℂ => X.cfc g) A :=
      (HermitianMat.cfc_continuous hg_cont).continuousAt
    refine hcont.congr ?_
    filter_upwards [Metric.ball_mem_nhds A hδ_pos] with X hX
    have hmem := HermitianMat.ball_subset_Icc (A := A) (r := δ) hX
    have hge_δ : ∀ i : m, δ ≤ X.H.eigenvalues i := by
      have hA_ge : (2 * δ) • (1 : HermitianMat m ℂ) ≤ A := by
        have hsub : A - (2 * δ) • (1 : HermitianMat m ℂ) = A.cfc (fun t => t - 2 * δ) := by
          ext1
          rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
            show (fun t : ℝ => t - 2 * δ) = id - (fun _ => 2 * δ) from rfl,
            HermitianMat.cfc_sub, HermitianMat.cfc_id, HermitianMat.cfc_const]
          rfl
        rw [← sub_nonneg, hsub, HermitianMat.cfc_nonneg_iff]
        intro i
        have hle : 2 * δ ≤ A.H.eigenvalues i := by
          dsimp [δ]; linarith [Finset.inf'_le A.H.eigenvalues (Finset.mem_univ i)]
        linarith
      have hδX : δ • (1 : HermitianMat m ℂ) ≤ X := by
        have h1 : δ • (1 : HermitianMat m ℂ) ≤ A - δ • (1 : HermitianMat m ℂ) := by
          rw [le_sub_iff_add_le, ← add_smul, show δ + δ = 2 * δ by ring]; exact hA_ge
        exact h1.trans hmem.1
      have hsub : 0 ≤ X - δ • (1 : HermitianMat m ℂ) := sub_nonneg.mpr hδX
      have hsub_eq : X - δ • (1 : HermitianMat m ℂ) = X.cfc (fun t => t - δ) := by
        ext1
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          show (fun t : ℝ => t - δ) = id - (fun _ => δ) from rfl,
          HermitianMat.cfc_sub, HermitianMat.cfc_id, HermitianMat.cfc_const]
        rfl
      rw [hsub_eq, HermitianMat.cfc_nonneg_iff] at hsub
      intro i; linarith [hsub i]
    apply HermitianMat.cfc_congr
    intro t ht
    rw [X.H.spectrum_real_eq_range_eigenvalues] at ht
    rcases ht with ⟨i, rfl⟩
    dsimp [g]
    rw [max_eq_left (hge_δ i)]

lemma continuousAt_log_posDef {m : Type} [Fintype m] [DecidableEq m]
    {A : HermitianMat m ℂ} (hA : A.mat.PosDef) :
    ContinuousAt (HermitianMat.log : HermitianMat m ℂ → HermitianMat m ℂ) A :=
  continuousAt_cfc_posDef (Real.continuousOn_log.mono fun _ hx => ne_of_gt hx) hA

/-- Derivative of von Neumann entropy along a positive-definite curve of mixed states
    (via Klein's inequality and the squeeze theorem). -/
lemma hasDerivAt_Svn_posDef {m : Type} [Fintype m] [DecidableEq m]
    (C : ℝ → MState m) (C' : Matrix m m ℂ) (u₀ : ℝ)
    (hpos : ∀ᶠ u in nhds u₀, (C u).m.PosDef)
    (hderiv : HasDerivAt (fun u => (C u).m) C' u₀) :
    HasDerivAt (fun u => Sᵥₙ (C u)) (-(C' * (C u₀).M.log.mat).trace.re) u₀ := by
  have hC0_pos : (C u₀).m.PosDef := hpos.self_of_nhds
  let f : ℝ → ℝ := fun u => ⟪(C u).M, (C u).M.log⟫
  have hf_eq : (fun u => Sᵥₙ (C u)) = fun u => -f u := by
    funext u; rw [Sᵥₙ_eq_neg_trace_log, real_inner_comm]
  rw [hf_eq]
  apply HasDerivAt.neg
  rw [hasDerivAt_iff_tendsto_slope]
  have hC_mat_cont : ContinuousAt (fun u => (C u).m) u₀ := matrix_hasDerivAt_continuousAt hderiv
  have hC_cont : ContinuousAt (fun u => (C u).M) u₀ := by
    rw [ContinuousAt]
    exact tendsto_subtype_rng.mpr hC_mat_cont.tendsto
  have hlog_lim : Filter.Tendsto (fun u => (C u).M.log.mat) (nhdsWithin u₀ {u₀}ᶜ)
      (nhds (C u₀).M.log.mat) :=
    HermitianMat.continuous_mat.continuousAt.tendsto.comp
      ((continuousAt_log_posDef hC0_pos).tendsto.comp (hC_cont.tendsto.mono_left nhdsWithin_le_nhds))
  have hslope_mat : Filter.Tendsto (fun u => (u - u₀)⁻¹ • ((C u).m - (C u₀).m))
      (nhdsWithin u₀ {u₀}ᶜ) (nhds C') :=
    matrix_hasDerivAt_tendsto_slope hderiv
  have htr_tendsto : ∀ {A B : ℝ → Matrix m m ℂ} {A₀ B₀ : Matrix m m ℂ},
      Filter.Tendsto A (nhdsWithin u₀ {u₀}ᶜ) (nhds A₀) →
      Filter.Tendsto B (nhdsWithin u₀ {u₀}ᶜ) (nhds B₀) →
      Filter.Tendsto (fun u => (A u * B u).trace.re) (nhdsWithin u₀ {u₀}ᶜ) (nhds (A₀ * B₀).trace.re) := by
    intro A B A₀ B₀ hA hB
    have htr_eq : ∀ X Y : Matrix m m ℂ, (X * Y).trace.re = ∑ i : m, ∑ j : m, (X i j * Y j i).re := by
      intro X Y
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    simp_rw [htr_eq]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      Complex.continuous_re.continuousAt.tendsto.comp
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) j).mul
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB j) i))
  have hlow_lim : Filter.Tendsto
      (fun u => (((u - u₀)⁻¹ • ((C u).m - (C u₀).m)) * (C u₀).M.log.mat).trace.re)
      (nhdsWithin u₀ {u₀}ᶜ) (nhds (C' * (C u₀).M.log.mat).trace.re) :=
    htr_tendsto hslope_mat tendsto_const_nhds
  have hhi_lim : Filter.Tendsto
      (fun u => (((u - u₀)⁻¹ • ((C u).m - (C u₀).m)) * (C u).M.log.mat).trace.re)
      (nhdsWithin u₀ {u₀}ᶜ) (nhds (C' * (C u₀).M.log.mat).trace.re) :=
    htr_tendsto hslope_mat hlog_lim
  have hineq : ∀ᶠ u in nhdsWithin u₀ {u₀}ᶜ,
      min ((((u - u₀)⁻¹ • ((C u).m - (C u₀).m)) * (C u₀).M.log.mat).trace.re)
          ((((u - u₀)⁻¹ • ((C u).m - (C u₀).m)) * (C u).M.log.mat).trace.re) ≤
        slope f u₀ u ∧
      slope f u₀ u ≤
      max ((((u - u₀)⁻¹ • ((C u).m - (C u₀).m)) * (C u₀).M.log.mat).trace.re)
          ((((u - u₀)⁻¹ • ((C u).m - (C u₀).m)) * (C u).M.log.mat).trace.re) := by
    filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with u hu hne
    have htr_eq : (C u).M.trace = (C u₀).M.trace := by rw [(C u).tr, (C u₀).tr]
    have hK1 : 0 ≤ ⟪(C u).M, (C u).M.log - (C u₀).M.log⟫ := klein_ineq_posDef hu hC0_pos htr_eq
    have hK2 : 0 ≤ ⟪(C u₀).M, (C u₀).M.log - (C u).M.log⟫ := klein_ineq_posDef hC0_pos hu htr_eq.symm
    have hdiff_ge : (((C u).m - (C u₀).m) * (C u₀).M.log.mat).trace.re ≤ f u - f u₀ := by
      have h1 : f u - f u₀ - (((C u).m - (C u₀).m) * (C u₀).M.log.mat).trace.re =
          ⟪(C u).M, (C u).M.log - (C u₀).M.log⟫ := by
        dsimp [f]
        simp only [MState.m, HermitianMat.inner_eq_re_trace, HermitianMat.mat_sub, Matrix.mul_sub,
          sub_mul, Matrix.trace_sub, RCLike.re_to_complex, Complex.sub_re]
        ring
      linarith
    have hdiff_le : f u - f u₀ ≤ (((C u).m - (C u₀).m) * (C u).M.log.mat).trace.re := by
      have h1 : (((C u).m - (C u₀).m) * (C u).M.log.mat).trace.re - (f u - f u₀) =
          ⟪(C u₀).M, (C u₀).M.log - (C u).M.log⟫ := by
        dsimp [f]
        simp only [MState.m, HermitianMat.inner_eq_re_trace, HermitianMat.mat_sub, Matrix.mul_sub,
          sub_mul, Matrix.trace_sub, RCLike.re_to_complex, Complex.sub_re]
        ring
      linarith
    have hsmul_re : ∀ (X : Matrix m m ℂ),
        (((u - u₀)⁻¹ • ((C u).m - (C u₀).m)) * X).trace.re =
          (u - u₀)⁻¹ * (((C u).m - (C u₀).m) * X).trace.re := by
      intro X
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hslope_eq : slope f u₀ u = (u - u₀)⁻¹ * (f u - f u₀) := by
      rw [slope_def_field, div_eq_inv_mul]
    rw [hslope_eq, hsmul_re, hsmul_re]
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hne) with hlt | hgt
    · have hinv_neg : (u - u₀)⁻¹ < 0 := inv_neg''.mpr (sub_neg.mpr hlt)
      have h1 := mul_le_mul_of_nonpos_left hdiff_le hinv_neg.le
      have h2 := mul_le_mul_of_nonpos_left hdiff_ge hinv_neg.le
      exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
    · have hinv_pos : 0 < (u - u₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hgt)
      have h1 := mul_le_mul_of_nonneg_left hdiff_ge hinv_pos.le
      have h2 := mul_le_mul_of_nonneg_left hdiff_le hinv_pos.le
      exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
  have hmin_lim : Filter.Tendsto
      (fun u => min ((((u - u₀)⁻¹ • ((C u).m - (C u₀).m)) * (C u₀).M.log.mat).trace.re)
                    ((((u - u₀)⁻¹ • ((C u).m - (C u₀).m)) * (C u).M.log.mat).trace.re))
      (nhdsWithin u₀ {u₀}ᶜ) (nhds (C' * (C u₀).M.log.mat).trace.re) := by
    simpa [min_self] using hlow_lim.min hhi_lim
  have hmax_lim : Filter.Tendsto
      (fun u => max ((((u - u₀)⁻¹ • ((C u).m - (C u₀).m)) * (C u₀).M.log.mat).trace.re)
                    ((((u - u₀)⁻¹ • ((C u).m - (C u₀).m)) * (C u).M.log.mat).trace.re))
      (nhdsWithin u₀ {u₀}ᶜ) (nhds (C' * (C u₀).M.log.mat).trace.re) := by
    simpa [max_self] using hlow_lim.max hhi_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin_lim hmax_lim
    (hineq.mono fun _ h => h.1) (hineq.mono fun _ h => h.2)

/-- Von Neumann entropy invariance under Gram factorization `ρ = M Mᴴ`, `C = Mᴴ M`. -/
lemma Sᵥₙ_eq_of_gram_factor {d m : Type} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    (ρ : MState d) (C : MState m) (M : Matrix d m ℂ)
    (hρ : ρ.m = M * Mᴴ) (hC : C.m = Mᴴ * M) :
    Sᵥₙ ρ = Sᵥₙ C := by
  have hroots : (ρ.m.charpoly.roots.filter (· ≠ 0)) = (C.m.charpoly.roots.filter (· ≠ 0)) := by
    rw [hρ, hC]
    have hcp := M.charpoly_mul_comm' Mᴴ
    have h1 : (Polynomial.X ^ Fintype.card m * (M * Mᴴ).charpoly).roots.filter (· ≠ 0) =
        (Polynomial.X ^ Fintype.card d * (Mᴴ * M).charpoly).roots.filter (· ≠ 0) :=
      congrArg (fun p => p.roots.filter (· ≠ 0)) hcp
    have hz : ∀ n : ℕ, Multiset.filter (fun x : ℂ => x ≠ 0) (n • ({0} : Multiset ℂ)) = 0 := by
      intro n
      rw [Multiset.filter_nsmul]
      simp
    simpa [Polynomial.roots_mul, Matrix.charpoly_monic, Polynomial.Monic.ne_zero,
      Polynomial.X_ne_zero, hz] using h1
  have hspec_roots : ∀ {k : Type} [Fintype k] [DecidableEq k] (σ : MState k),
      σ.m.charpoly.roots.filter (· ≠ 0) =
        ((Finset.univ.val.map fun i : k => (σ.spectrum.prob i : ℝ)).filter (· ≠ 0)).map
          (RCLike.ofReal : ℝ → ℂ) := by
    intro k _ _ σ
    have hchar : σ.m.charpoly =
        (Finset.univ.val.map fun i : k =>
          Polynomial.X - Polynomial.C ((σ.M.H.eigenvalues i : ℝ) : ℂ)).prod := by
      simpa [RCLike.ofReal_eq_complex_ofReal] using Matrix.IsHermitian.charpoly_eq σ.M.H
    rw [hchar, Polynomial.roots_multiset_prod]
    · simp only [Multiset.bind_map, Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have hprob : ∀ i : k, (σ.spectrum.prob i : ℝ) = σ.M.H.eigenvalues i := fun _ => rfl
      simp_rw [hprob, RCLike.ofReal_eq_complex_ofReal]
      rw [Multiset.filter_map, Multiset.filter_map, Multiset.map_map]
      congr 1
      exact Multiset.filter_congr fun i _ => by simp [Complex.ofReal_eq_zero]
    · intro hp
      rcases Multiset.mem_map.mp hp with ⟨i, _, hi⟩
      exact Polynomial.X_sub_C_ne_zero _ hi
  rw [hspec_roots ρ, hspec_roots C] at hroots
  have hreal : ((Finset.univ.val.map fun i : d => (ρ.spectrum.prob i : ℝ)).filter (· ≠ 0)) =
      ((Finset.univ.val.map fun i : m => (C.spectrum.prob i : ℝ)).filter (· ≠ 0)) := by
    have hmap := congrArg (Multiset.map Complex.re) hroots
    simpa [Multiset.map_map, Function.comp_def] using hmap
  -- Both entropies equal ∑_{λ ≠ 0} negMulLog λ
  have hS : ∀ {k : Type} [Fintype k] [DecidableEq k] (σ : MState k),
      Sᵥₙ σ = (((Finset.univ.val.map fun i : k => (σ.spectrum.prob i : ℝ)).filter (· ≠ 0)).map
        Real.negMulLog).sum := by
    intro k _ _ σ
    rw [Sᵥₙ, Hₛ]
    have hsum : ∑ i : k, Real.negMulLog (σ.spectrum.prob i : ℝ) =
        ∑ i ∈ Finset.univ.filter (fun i : k => (σ.spectrum.prob i : ℝ) ≠ 0),
          Real.negMulLog (σ.spectrum.prob i : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    rw [show (∑ i : k, H₁ (σ.spectrum.prob i)) = ∑ i : k, Real.negMulLog (σ.spectrum.prob i : ℝ) from rfl,
      hsum, Finset.sum_eq_multiset_sum, Finset.filter_val, Multiset.filter_map, Multiset.map_map]
    rfl
  rw [hS ρ, hS C, hreal]

/-- Unitary invariance of von Neumann entropy `Sᵥₙ (σ.uConj U) = Sᵥₙ σ`. -/
lemma Sᵥₙ_uConj {d : Type} [Fintype d] [DecidableEq d]
    (σ : MState d) (U : Matrix.unitaryGroup d ℂ) :
    Sᵥₙ (σ.uConj U) = Sᵥₙ σ := by
  have hU : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff' (A := U.val)).mp U.2
  refine Sᵥₙ_eq_of_gram_factor (σ.uConj U) σ (U.val * σ.M.sqrt.mat) ?_ ?_
  · change U.val * σ.m * U.valᴴ = (U.val * σ.M.sqrt.mat) * (U.val * σ.M.sqrt.mat)ᴴ
    rw [Matrix.conjTranspose_mul, σ.M.sqrt.H]
    calc U.val * σ.m * U.valᴴ
        = U.val * (σ.M.sqrt.mat * σ.M.sqrt.mat) * U.valᴴ := by
            rw [HermitianMat.sqrt_sq σ.nonneg]; rfl
      _ = U.val * σ.M.sqrt.mat * (σ.M.sqrt.mat * U.valᴴ) := by simp only [Matrix.mul_assoc]
  · rw [Matrix.conjTranspose_mul, σ.M.sqrt.H]
    calc σ.m = σ.M.sqrt.mat * σ.M.sqrt.mat := (HermitianMat.sqrt_sq σ.nonneg).symm
      _ = σ.M.sqrt.mat * (U.valᴴ * U.val) * σ.M.sqrt.mat := by rw [hU, Matrix.mul_one]
      _ = σ.M.sqrt.mat * U.valᴴ * (U.val * σ.M.sqrt.mat) := by simp only [Matrix.mul_assoc]

/-- **Constant-rank von Neumann entropy derivative along any smooth congruence**
    `ρ(u) = G(u) ρ(u₀) G(u)ᴴ` with `G(u₀) = 1` (`Blueprint §4.6`, zero full-rank assumption!). -/
lemma hasDerivAt_Svn_of_congruence {d : Type} [Fintype d] [DecidableEq d]
    (ρ : ℝ → MState d) (G : ℝ → Matrix d d ℂ) (G' : Matrix d d ℂ) (u₀ : ℝ)
    (hG0 : G u₀ = 1) (hG_deriv : HasDerivAt G G' u₀)
    (hρ_cong : ∀ᶠ u in nhds u₀, (ρ u).m = G u * (ρ u₀).m * (G u)ᴴ) :
    HasDerivAt (fun u => Sᵥₙ (ρ u))
      (-((G' * (ρ u₀).m + (ρ u₀).m * G'ᴴ) * (ρ u₀).M.log.mat).trace.re) u₀ := by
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
    rw [hlhs]
    symm
    exact Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  -- Define M(u) = G(u) V₀ S₀ and Gram matrix C_mat(u) = M(u)ᴴ M(u)
  let M : ℝ → Matrix d d_pos ℂ := fun u => G u * (V₀ * S₀)
  let Cmat : ℝ → Matrix d_pos d_pos ℂ := fun u => (M u)ᴴ * M u
  have hdet_ne : ∀ᶠ u in nhds u₀, (G u).det ≠ 0 := by
    have hcont : ContinuousAt (fun u => (G u).det) u₀ :=
      (continuous_id.matrix_det.continuousAt).comp (matrix_hasDerivAt_continuousAt hG_deriv)
    have h1 : (G u₀).det ≠ 0 := by rw [hG0, Matrix.det_one]; exact one_ne_zero
    exact hcont.eventually_ne h1
  have hCmat_posDef : ∀ u : ℝ, (G u).det ≠ 0 → (Cmat u).PosDef := by
    intro u hdet
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.posSemidef_conjTranspose_mul_self (M u)).isHermitian, fun v hv => ?_⟩
    have hMv_ne : (M u).mulVec v ≠ 0 := by
      intro hzero
      have hS0v : S₀.mulVec v ≠ 0 := by
        intro hs0
        apply hv; ext i
        have hi := congrFun hs0 i
        simp only [S₀, Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hi
        exact hi.resolve_left (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr i.2).ne')
      have hV0v : (V₀ * S₀).mulVec v ≠ 0 := by
        intro hv0
        apply hS0v
        have h1 : V₀ᴴ.mulVec ((V₀ * S₀).mulVec v) = 0 := by rw [hv0, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hV0_iso, Matrix.one_mul] at h1
        exact h1
      have hGu_inv : (G u)⁻¹ * G u = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
      have h1 : (G u)⁻¹.mulVec ((M u).mulVec v) = 0 := by rw [hzero, Matrix.mulVec_zero]
      dsimp [M] at h1
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hGu_inv, Matrix.one_mul] at h1
      exact hV0v h1
    have hform : star v ⬝ᵥ (Cmat u).mulVec v = ∑ a : d, ((‖(M u).mulVec v a‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [Cmat]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
      simp only [dotProduct, Pi.star_apply, star_star]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hform]
    have hpos_r : 0 < ∑ a : d, ‖(M u).mulVec v a‖ ^ 2 := by
      obtain ⟨a, ha⟩ : ∃ a : d, (M u).mulVec v a ≠ 0 := Function.ne_iff.mp hMv_ne
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr ha))
        (Finset.single_le_sum (f := fun b : d => ‖(M u).mulVec v b‖ ^ 2)
          (fun b _ => sq_nonneg _) (Finset.mem_univ a))
    rw [← Complex.ofReal_sum]
    exact Complex.zero_lt_real.mpr hpos_r
  have hCmat_tr : ∀ u : ℝ, (ρ u).m = G u * (ρ u₀).m * (G u)ᴴ → (Cmat u).trace = 1 := by
    intro u hcong
    dsimp [Cmat]
    rw [Matrix.trace_mul_comm]
    have hMM : M u * (M u)ᴴ = (ρ u).m := by
      dsimp [M]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V₀ * S₀),
        ← hρ0_fact, ← Matrix.mul_assoc, hcong]
    rw [hMM, (ρ u).tr']
  -- Build a well-typed MState curve C : ℝ → MState d_pos agreeing with Cmat u near u₀
  have hC0_tr : (Cmat u₀).trace = 1 := hCmat_tr u₀ (by rw [hG0, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one])
  have hC0_pos : (Cmat u₀).PosDef := hCmat_posDef u₀ (by rw [hG0, Matrix.det_one]; exact one_ne_zero)
  let C0M : HermitianMat d_pos ℂ :=
    ⟨Cmat u₀, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hC0_pos.isHermitian.eq⟩
  let C0 : MState d_pos :=
    { M := C0M
      nonneg := HermitianMat.zero_le_iff.mpr hC0_pos.posSemidef
      tr := by
        rw [HermitianMat.trace_eq_re_trace]
        change (Cmat u₀).trace.re = 1
        rw [hC0_tr, Complex.one_re] }
  let good : ℝ → Prop := fun u => (ρ u).m = G u * (ρ u₀).m * (G u)ᴴ ∧ (G u).det ≠ 0
  let CM : (u : ℝ) → good u → HermitianMat d_pos ℂ := fun u h =>
    ⟨Cmat u, by rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact (hCmat_posDef u h.2).isHermitian.eq⟩
  let C : ℝ → MState d_pos := fun u =>
    if h : good u then
      { M := CM u h
        nonneg := HermitianMat.zero_le_iff.mpr (hCmat_posDef u h.2).posSemidef
        tr := by
          rw [HermitianMat.trace_eq_re_trace]
          change (Cmat u).trace.re = 1
          rw [hCmat_tr u h.1, Complex.one_re] }
    else C0
  have hgood_ev : ∀ᶠ u in nhds u₀, good u := hρ_cong.and hdet_ne
  have hC_eq_ev : ∀ᶠ u in nhds u₀, (C u).m = Cmat u := by
    filter_upwards [hgood_ev] with u hu
    simp only [C, hu, ↓reduceDIte]; rfl
  have hC_pos_ev : ∀ᶠ u in nhds u₀, (C u).m.PosDef := by
    filter_upwards [hgood_ev] with u hu
    simp only [C, hu, ↓reduceDIte]
    exact hCmat_posDef u hu.2
  have hS_eq_ev : ∀ᶠ u in nhds u₀, Sᵥₙ (ρ u) = Sᵥₙ (C u) := by
    filter_upwards [hgood_ev] with u hu
    refine Sᵥₙ_eq_of_gram_factor (ρ u) (C u) (M u) ?_ ?_
    · dsimp [M]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V₀ * S₀),
        ← hρ0_fact, ← Matrix.mul_assoc, hu.1]
    · simp only [C, hu, ↓reduceDIte]; rfl
  -- Derivative of Cmat at u₀
  have hCmat_deriv : HasDerivAt Cmat ((V₀ * S₀)ᴴ * G'ᴴ * (V₀ * S₀) + (V₀ * S₀)ᴴ * G' * (V₀ * S₀)) u₀ := by
    have hGH_deriv : HasDerivAt (fun u => (G u)ᴴ) G'ᴴ u₀ := matrix_hasDerivAt_conjTranspose hG_deriv
    have hGG_deriv : HasDerivAt (fun u => (G u)ᴴ * G u) (G'ᴴ * G u₀ + (G u₀)ᴴ * G') u₀ :=
      matrix_hasDerivAt_mul hGH_deriv hG_deriv
    have hCmat_eq : Cmat = fun u => (V₀ * S₀)ᴴ * ((G u)ᴴ * G u) * (V₀ * S₀) := by
      funext u; dsimp [Cmat, M]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hCmat_eq]
    have hd := matrix_hasDerivAt_mul_const (V₀ * S₀) (matrix_hasDerivAt_const_mul (V₀ * S₀)ᴴ hGG_deriv)
    simpa [hG0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_add, Matrix.add_mul] using hd
  have hC_deriv : HasDerivAt (fun u => (C u).m)
      ((V₀ * S₀)ᴴ * G'ᴴ * (V₀ * S₀) + (V₀ * S₀)ᴴ * G' * (V₀ * S₀)) u₀ :=
    matrix_hasDerivAt_congr_of_eventuallyEq hCmat_deriv hC_eq_ev
  have hS_C_deriv := hasDerivAt_Svn_posDef C _ u₀ hC_pos_ev hC_deriv
  have hS_ρ_deriv := hS_C_deriv.congr_of_eventuallyEq hS_eq_ev
  -- Convert trace on d_pos back to trace on d
  refine hS_ρ_deriv.congr_deriv ?_
  congr 1; apply congrArg Complex.re
  have hC0_diag : (C u₀).m = Matrix.diagonal (fun j : d_pos => (q j.1 : ℂ)) := by
    have h0 : good u₀ := hgood_ev.self_of_nhds
    change (C u₀).m = _
    have hCm : (C u₀).m = Cmat u₀ := hC_eq_ev.self_of_nhds
    rw [hCm]
    simp only [Cmat, M, hG0, Matrix.one_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hS0_H : S₀ᴴ = S₀ := by
      ext i j; simp only [S₀, Matrix.diagonal_conjTranspose]
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [hS0_H, Matrix.conjTranspose_one, Matrix.one_mul, ← Matrix.mul_assoc V₀ᴴ V₀, hV0_iso, Matrix.one_mul]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext j
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt j.2.le]
  have hC0_log : (C u₀).M.log.mat = Matrix.diagonal (fun j : d_pos => (Real.log (q j.1) : ℂ)) := by
    have hdiag_eq : (C u₀).M = HermitianMat.diagonal ℂ (fun j : d_pos => q j.1) := by
      ext i j; exact congrFun₂ hC0_diag i j
    rw [hdiag_eq, HermitianMat.log, HermitianMat.cfc_diagonal]
    rfl
  have hρ0_log : (ρ u₀).M.log.mat =
      V₀ * Matrix.diagonal (fun j : d_pos => (Real.log (q j.1) : ℂ)) * V₀ᴴ := by
    rw [HermitianMat.log, cfc_toMat_spectral (ρ u₀).M Real.log]
    ext a b
    have hL : (U * Matrix.diagonal (fun i => (Real.log (q i) : ℂ)) * Uᴴ) a b =
        ∑ i : d, U a i * (Real.log (q i) : ℂ) * star (U b i) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have hR : (V₀ * Matrix.diagonal (fun j : d_pos => (Real.log (q j.1) : ℂ)) * V₀ᴴ) a b =
        ∑ j : d_pos, U a j.1 * (Real.log (q j.1) : ℂ) * star (U b j.1) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
        simp only [V₀, Matrix.of_apply]
    rw [hL, hR]
    have hfilt : ∑ i : d, U a i * (Real.log (q i) : ℂ) * star (U b i) =
        ∑ i ∈ Finset.univ.filter (fun i : d => 0 < q i), U a i * (Real.log (q i) : ℂ) * star (U b i) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have h0 : q i = 0 := le_antisymm hi ((ρ u₀).psd.eigenvalues_nonneg i)
      simp [h0]
    rw [hfilt]
    symm
    exact Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hC0_log, hρ0_log, hρ0_fact]
  have hS0_H : S₀ᴴ = S₀ := by
    ext i j; simp only [S₀, Matrix.diagonal_conjTranspose]
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  let Ldiag : Matrix d_pos d_pos ℂ := Matrix.diagonal (fun j : d_pos => (Real.log (q j.1) : ℂ))
  have hS0_comm : S₀ * Ldiag * S₀ = (S₀ * S₀) * Ldiag := by
    simp only [S₀, Ldiag, Matrix.diagonal_mul_diagonal]
    congr 1; funext j; ring
  have hterm_eq : ∀ X : Matrix d d ℂ,
      ((V₀ * S₀)ᴴ * X * (V₀ * S₀) * Ldiag).trace =
      (X * (V₀ * S₀ * (V₀ * S₀)ᴴ) * (V₀ * Ldiag * V₀ᴴ)).trace := by
    intro X
    have h1 : V₀ * (S₀ * S₀) * Ldiag * V₀ᴴ = (V₀ * S₀ * (V₀ * S₀)ᴴ) * (V₀ * Ldiag * V₀ᴴ) := by
      rw [Matrix.conjTranspose_mul, hS0_H]
      calc V₀ * (S₀ * S₀) * Ldiag * V₀ᴴ
          = V₀ * S₀ * S₀ * (1 : Matrix d_pos d_pos ℂ) * Ldiag * V₀ᴴ := by
              simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = V₀ * S₀ * S₀ * (V₀ᴴ * V₀) * Ldiag * V₀ᴴ := by rw [hV0_iso]
        _ = (V₀ * S₀ * (S₀ * V₀ᴴ)) * (V₀ * Ldiag * V₀ᴴ) := by simp only [Matrix.mul_assoc]
    calc ((V₀ * S₀)ᴴ * X * (V₀ * S₀) * Ldiag).trace
        = (S₀ * (V₀ᴴ * X * V₀ * S₀ * Ldiag)).trace := by
            rw [Matrix.conjTranspose_mul, hS0_H]; simp only [Matrix.mul_assoc]
      _ = (V₀ᴴ * X * V₀ * S₀ * Ldiag * S₀).trace := Matrix.trace_mul_comm _ _
      _ = (V₀ᴴ * (X * V₀ * (S₀ * Ldiag * S₀))).trace := by simp only [Matrix.mul_assoc]
      _ = (X * V₀ * (S₀ * Ldiag * S₀) * V₀ᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (X * (V₀ * (S₀ * S₀) * Ldiag * V₀ᴴ)).trace := by rw [hS0_comm]; simp only [Matrix.mul_assoc]
      _ = (X * (V₀ * S₀ * (V₀ * S₀)ᴴ) * (V₀ * Ldiag * V₀ᴴ)).trace := by rw [h1]; simp only [Matrix.mul_assoc]
  have hcomm_ρlog : (V₀ * S₀ * (V₀ * S₀)ᴴ) * (V₀ * Ldiag * V₀ᴴ) =
      (V₀ * Ldiag * V₀ᴴ) * (V₀ * S₀ * (V₀ * S₀)ᴴ) := by
    rw [Matrix.conjTranspose_mul, hS0_H]
    have hdiag_comm : (S₀ * S₀) * Ldiag = Ldiag * (S₀ * S₀) := by
      simp only [S₀, Ldiag, Matrix.diagonal_mul_diagonal]
      congr 1; funext j; ring
    calc V₀ * S₀ * (S₀ * V₀ᴴ) * (V₀ * Ldiag * V₀ᴴ)
        = V₀ * (S₀ * S₀) * (V₀ᴴ * V₀) * Ldiag * V₀ᴴ := by simp only [Matrix.mul_assoc]
      _ = V₀ * ((S₀ * S₀) * Ldiag) * V₀ᴴ := by rw [hV0_iso, Matrix.mul_one, Matrix.mul_assoc V₀]
      _ = V₀ * (Ldiag * (S₀ * S₀)) * V₀ᴴ := by rw [hdiag_comm]
      _ = V₀ * Ldiag * (V₀ᴴ * V₀) * (S₀ * S₀) * V₀ᴴ := by rw [hV0_iso]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (V₀ * Ldiag * V₀ᴴ) * (V₀ * S₀ * (S₀ * V₀ᴴ)) := by simp only [Matrix.mul_assoc]
  change (((V₀ * S₀)ᴴ * G'ᴴ * (V₀ * S₀) + (V₀ * S₀)ᴴ * G' * (V₀ * S₀)) * Ldiag).trace =
      ((G' * (V₀ * S₀ * (V₀ * S₀)ᴴ) + (V₀ * S₀ * (V₀ * S₀)ᴴ) * G'ᴴ) * (V₀ * Ldiag * V₀ᴴ)).trace
  rw [add_mul, Matrix.trace_add, hterm_eq G'ᴴ, hterm_eq G', add_mul, Matrix.trace_add, add_comm]
  congr 1
  calc (G'ᴴ * (V₀ * S₀ * (V₀ * S₀)ᴴ) * (V₀ * Ldiag * V₀ᴴ)).trace
      = (G'ᴴ * ((V₀ * Ldiag * V₀ᴴ) * (V₀ * S₀ * (V₀ * S₀)ᴴ))).trace := by
          rw [Matrix.mul_assoc, hcomm_ρlog]
    _ = ((V₀ * S₀ * (V₀ * S₀)ᴴ) * G'ᴴ * (V₀ * Ldiag * V₀ᴴ)).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- Elementary logarithm commutator integral (`sec_information.tex:342`):
    `2 ∫_0^{π/2} sin θ cos θ (q_m - q_l) / (sin² θ q_l + cos² θ q_m) dθ = log q_m - log q_l`. -/
lemma log_commutator_integral {qm ql : ℝ} (hqm : 0 < qm) (hql : 0 < ql) :
    2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ * Real.cos θ * (qm - ql) / ((Real.sin θ) ^ 2 * ql + (Real.cos θ) ^ 2 * qm) =
    Real.log qm - Real.log ql := by
  let D : ℝ → ℝ := fun θ => (Real.sin θ) ^ 2 * ql + (Real.cos θ) ^ 2 * qm
  let F : ℝ → ℝ := fun θ => -Real.log (D θ)
  have hD_pos : ∀ θ : ℝ, 0 < D θ := fun θ => optPred_denom_pos hqm hql θ
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (2 * (Real.sin θ * Real.cos θ * (qm - ql) / D θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => (Real.sin x) ^ 2 * ql) (2 * Real.sin θ * Real.cos θ * ql) θ := by
      have hs := ((Real.hasDerivAt_sin θ).pow 2).mul_const ql
      refine hs.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun x => (Real.cos x) ^ 2 * qm) (-2 * Real.cos θ * Real.sin θ * qm) θ := by
      have hc := ((Real.hasDerivAt_cos θ).pow 2).mul_const qm
      refine hc.congr_deriv ?_; ring
    have hD : HasDerivAt D (2 * Real.sin θ * Real.cos θ * (ql - qm)) θ := by
      refine (h1.add h2).congr_deriv ?_; ring
    have hF := (hD.log (hD_pos θ).ne').neg
    refine hF.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun θ => 2 * (Real.sin θ * Real.cos θ * (qm - ql) / D θ))
      MeasureTheory.volume 0 (Real.pi / 2) := by
    refine (Continuous.mul continuous_const
      (((Real.continuous_sin.mul Real.continuous_cos).mul continuous_const).div
        (((Real.continuous_sin.pow 2).mul continuous_const).add
          ((Real.continuous_cos.pow 2).mul continuous_const))
        (fun θ => (hD_pos θ).ne'))).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at h
  rw [h]
  simp [F, D, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

/-- **Controlled Entropy Derivative (`eq:controlled-entropy`, `sec_information.tex:358–360`)**:
    Sum version handling any finite family `(x_a, K_a)` with `K_aᴴ = -K_a`:
    if `ρ(u) = mixState p (ρ_s u)` obeys a smooth congruence `G(u) ρ(u₀) G(u)ᴴ` with `G(u₀) = 1`
    and `G' ρ(u₀) + ρ(u₀) G'ᴴ = ∑_a [K_a, M_{x_a}]`, then
    `d/du S(ρ(u)) = π E_θ [∑_a ⟨J_θ(P_θ(x_a)), J'_θ(K_a)⟩]`. -/
theorem controlled_entropy_deriv_sum {S d ι : Type} [Fintype S] [Fintype d] [DecidableEq d]
    [Fintype ι]
    (p : ProbDistribution S) (ρ_s : ℝ → S → MState d)
    (G : ℝ → Matrix d d ℂ) (G' : Matrix d d ℂ) (u₀ : ℝ)
    (hG0 : G u₀ = 1) (hG_deriv : HasDerivAt G G' u₀)
    (hρ_cong : ∀ᶠ u in nhds u₀, (mixState p (ρ_s u)).m = G u * (mixState p (ρ_s u₀)).m * (G u)ᴴ)
    (x : ι → S → ℝ) (K : ι → Matrix d d ℂ) (hK : ∀ a : ι, (K a)ᴴ = -K a)
    (hgen : G' * (mixState p (ρ_s u₀)).m + (mixState p (ρ_s u₀)).m * G'ᴴ =
      ∑ a : ι, (K a * (weightedMoment p (ρ_s u₀) (x a)).mat -
        (weightedMoment p (ρ_s u₀) (x a)).mat * K a)) :
    HasDerivAt (fun u => Sᵥₙ (mixState p (ρ_s u)))
      (Real.pi * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∑ a : ι, pairInner p (ρ_s u₀)
          (J_theta θ (optPred p (ρ_s u₀) θ (x a))) (J_theta_prime θ (K a)))) u₀ := by
  have hd := hasDerivAt_Svn_of_congruence (fun u => mixState p (ρ_s u)) G G' u₀ hG0 hG_deriv hρ_cong
  refine hd.congr_deriv ?_
  let ρ₀ := mixState p (ρ_s u₀)
  let U : Matrix d d ℂ := ρ₀.M.H.eigenvectorUnitary.val
  let q : d → ℝ := ρ₀.M.H.eigenvalues
  have hU_mul : Uᴴ * U = 1 :=
    (Matrix.mem_unitaryGroup_iff' (A := U)).mp ρ₀.M.H.eigenvectorUnitary.2
  have hU_mul' : U * Uᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff (A := U)).mp ρ₀.M.H.eigenvectorUnitary.2
  have hspec : ρ₀.m = U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ := by
    simpa [U, q, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      ρ₀.M.H.spectral_theorem
  have hlog : ρ₀.M.log.mat = U * Matrix.diagonal (fun i => (Real.log (q i) : ℂ)) * Uᴴ :=
    cfc_toMat_spectral ρ₀.M Real.log
  -- Prove term by term for each a : ι
  have hsingle : ∀ a : ι,
      -((K a * (weightedMoment p (ρ_s u₀) (x a)).mat -
          (weightedMoment p (ρ_s u₀) (x a)).mat * K a) * ρ₀.M.log.mat).trace.re =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        pairInner p (ρ_s u₀) (J_theta θ (optPred p (ρ_s u₀) θ (x a))) (J_theta_prime θ (K a)) := by
    intro a
    simp_rw [pairInner_J_theta_J_theta_prime p (ρ_s u₀) _ _ (K a) (hK a)]
    -- First show 2 ∫ sin θ cos θ (ρ₀ P_θ - P_θ ρ₀) dθ = log ρ₀ M_x - M_x log ρ₀ entrywise
    let Mx := (weightedMoment p (ρ_s u₀) (x a)).mat
    let Mtilde := Uᴴ * Mx * U
    have hcomm_int : ∀ i j : d,
        (2 : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m) i j =
        (ρ₀.M.log.mat * Mx - Mx * ρ₀.M.log.mat) i j := by
      intro i j
      have hcomm_diag : ∀ θ : ℝ,
          ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m =
          U * (Matrix.of fun m l =>
            if q m = 0 ∨ q l = 0 then (0 : ℂ)
            else Mtilde m l *
              (((q m - q l) / ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ)) * Uᴴ := by
        intro θ
        unfold optPred
        dsimp only
        rw [hspec]
        let D : Matrix d d ℂ := Matrix.diagonal (fun i => (q i : ℂ))
        let Ptilde : Matrix d d ℂ := Matrix.of fun m l =>
          if q m = 0 ∨ q l = 0 then (0 : ℂ)
          else Mtilde m l / ((((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m : ℝ) : ℂ))
        have hL : (U * D * Uᴴ) * (U * Ptilde * Uᴴ) = U * (D * Ptilde) * Uᴴ := by
          calc U * D * Uᴴ * (U * Ptilde * Uᴴ)
              = U * (D * (Uᴴ * U) * Ptilde) * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = U * (D * Ptilde) * Uᴴ := by rw [hU_mul, Matrix.mul_one]
        have hR : (U * Ptilde * Uᴴ) * (U * D * Uᴴ) = U * (Ptilde * D) * Uᴴ := by
          calc U * Ptilde * Uᴴ * (U * D * Uᴴ)
              = U * (Ptilde * (Uᴴ * U) * D) * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = U * (Ptilde * D) * Uᴴ := by rw [hU_mul, Matrix.mul_one]
        change (U * D * Uᴴ) * (U * Ptilde * Uᴴ) - (U * Ptilde * Uᴴ) * (U * D * Uᴴ) = _
        rw [hL, hR, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2
        ext m l
        simp only [D, Ptilde, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
        split_ifs with h
        · simp
        · push_cast; ring
      have hcont_ml : ∀ m l : d, IntervalIntegrable (fun θ : ℝ =>
          ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (if q m = 0 ∨ q l = 0 then (0 : ℂ)
              else Mtilde m l *
                (((q m - q l) / ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ)))
          MeasureTheory.volume 0 (Real.pi / 2) := by
        intro m l
        by_cases h : q m = 0 ∨ q l = 0
        · simp only [h, ↓reduceIte, mul_zero]; exact intervalIntegrable_const
        · simp only [h, ↓reduceIte]
          push Not at h
          have hm : 0 < q m := lt_of_le_of_ne (ρ₀.psd.eigenvalues_nonneg m) (Ne.symm h.1)
          have hl : 0 < q l := lt_of_le_of_ne (ρ₀.psd.eigenvalues_nonneg l) (Ne.symm h.2)
          refine (Continuous.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.mul Real.continuous_cos))
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.div (((Real.continuous_sin.pow 2).mul continuous_const).add
                ((Real.continuous_cos.pow 2).mul continuous_const))
                (fun θ => (optPred_denom_pos hm hl θ).ne'))))).intervalIntegrable _ _
      have hint_ml : ∀ m l : d,
          (2 : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
            ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
              (if q m = 0 ∨ q l = 0 then (0 : ℂ)
                else Mtilde m l *
                  (((q m - q l) / ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ)) =
          Mtilde m l * ((Real.log (q m) - Real.log (q l) : ℝ) : ℂ) := by
        intro m l
        by_cases h : q m = 0 ∨ q l = 0
        · simp only [h, ↓reduceIte, mul_zero, intervalIntegral.integral_zero]
          have h0 := weightedMoment_eigenvector_vanish p (ρ_s u₀) (x a) m l h
          change (0 : ℂ) = Mtilde m l * _
          rw [show Mtilde m l = 0 from h0, zero_mul]
        · simp only [h, ↓reduceIte]
          push Not at h
          have hm : 0 < q m := lt_of_le_of_ne (ρ₀.psd.eigenvalues_nonneg m) (Ne.symm h.1)
          have hl : 0 < q l := lt_of_le_of_ne (ρ₀.psd.eigenvalues_nonneg l) (Ne.symm h.2)
          have hrew : (fun θ : ℝ => ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
                (Mtilde m l * (((q m - q l) / ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ))) =
              fun θ => Mtilde m l * (((Real.sin θ * Real.cos θ * (q m - q l) /
                ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ)) := by
            funext θ
            rw [mul_left_comm, ← Complex.ofReal_mul]
            congr 1; apply congrArg Complex.ofReal; ring
          rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
          have hlog_int := log_commutator_integral hm hl
          calc (2 : ℂ) * (Mtilde m l * ((∫ θ in (0 : ℝ)..(Real.pi / 2),
                  Real.sin θ * Real.cos θ * (q m - q l) / ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ))
              = Mtilde m l * (((2 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
                  Real.sin θ * Real.cos θ * (q m - q l) / ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ) := by
                  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
            _ = Mtilde m l * ((Real.log (q m) - Real.log (q l) : ℝ) : ℂ) := by rw [hlog_int]
      have hexp : ∀ θ : ℝ, ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m) i j =
          ∑ m : d, ∑ l : d, U i m * (((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (if q m = 0 ∨ q l = 0 then (0 : ℂ)
              else Mtilde m l *
                (((q m - q l) / ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ))) * Uᴴ l j := by
        intro θ
        rw [hcomm_diag θ]
        simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hexp]
      have hint_m : ∀ m : d, IntervalIntegrable (fun θ : ℝ =>
          ∑ l : d, U i m * (((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (if q m = 0 ∨ q l = 0 then (0 : ℂ)
              else Mtilde m l *
                (((q m - q l) / ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ))) * Uᴴ l j)
          MeasureTheory.volume 0 (Real.pi / 2) := fun m =>
        intervalIntegrable_finsetSum Finset.univ _ fun l _ =>
          ((hcont_ml m l).const_mul (U i m)).mul_const (Uᴴ l j)
      rw [intervalIntegral.integral_finsetSum fun m _ => hint_m m]
      have hinner_ml : ∀ m : d,
          ∫ θ in (0 : ℝ)..(Real.pi / 2), ∑ l : d, U i m * (((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (if q m = 0 ∨ q l = 0 then (0 : ℂ)
              else Mtilde m l *
                (((q m - q l) / ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ))) * Uᴴ l j =
          ∑ l : d, U i m * (∫ θ in (0 : ℝ)..(Real.pi / 2), ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (if q m = 0 ∨ q l = 0 then (0 : ℂ)
              else Mtilde m l *
                (((q m - q l) / ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ))) * Uᴴ l j := by
        intro m
        rw [intervalIntegral.integral_finsetSum fun l _ => ((hcont_ml m l).const_mul (U i m)).mul_const (Uᴴ l j)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      simp_rw [hinner_ml, Finset.mul_sum]
      have hmove : ∀ m l : d,
          (2 : ℂ) * (U i m * (∫ θ in (0 : ℝ)..(Real.pi / 2),
            ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
              (if q m = 0 ∨ q l = 0 then (0 : ℂ)
                else Mtilde m l *
                  (((q m - q l) / ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ))) * Uᴴ l j) =
          U i m * ((2 : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
            ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
              (if q m = 0 ∨ q l = 0 then (0 : ℂ)
                else Mtilde m l *
                  (((q m - q l) / ((Real.sin θ) ^ 2 * q l + (Real.cos θ) ^ 2 * q m) : ℝ) : ℂ))) * Uᴴ l j :=
        fun _ _ => by ring
      simp_rw [hmove, hint_ml]
      have hrhs : ρ₀.M.log.mat * Mx - Mx * ρ₀.M.log.mat =
          U * (Matrix.of fun m l => Mtilde m l * ((Real.log (q m) - Real.log (q l) : ℝ) : ℂ)) * Uᴴ := by
        rw [hlog]
        have hMx_eq : Mx = U * Mtilde * Uᴴ := by
          dsimp [Mtilde]; simp only [Matrix.mul_assoc]; rw [hU_mul', Matrix.mul_one, ← Matrix.mul_assoc, hU_mul', Matrix.one_mul]
        conv_lhs => rw [hMx_eq]
        let Llog : Matrix d d ℂ := Matrix.diagonal (fun i => (Real.log (q i) : ℂ))
        have hL1 : (U * Llog * Uᴴ) * (U * Mtilde * Uᴴ) = U * (Llog * Mtilde) * Uᴴ := by
          calc U * Llog * Uᴴ * (U * Mtilde * Uᴴ)
              = U * (Llog * (Uᴴ * U) * Mtilde) * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = U * (Llog * Mtilde) * Uᴴ := by rw [hU_mul, Matrix.mul_one]
        have hR1 : (U * Mtilde * Uᴴ) * (U * Llog * Uᴴ) = U * (Mtilde * Llog) * Uᴴ := by
          calc U * Mtilde * Uᴴ * (U * Llog * Uᴴ)
              = U * (Mtilde * (Uᴴ * U) * Llog) * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = U * (Mtilde * Llog) * Uᴴ := by rw [hU_mul, Matrix.mul_one]
        change (U * Llog * Uᴴ) * (U * Mtilde * Uᴴ) - (U * Mtilde * Uᴴ) * (U * Llog * Uᴴ) = _
        rw [hL1, hR1, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext m l
        simp only [Llog, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
        push_cast; ring
      rw [hrhs]
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    -- Pair with K a and take trace.re
    have htr_c : (2 : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
          (K a * (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m)).trace =
        (K a * (ρ₀.M.log.mat * Mx - Mx * ρ₀.M.log.mat)).trace := by
      have hcont_comm : ∀ i j : d, IntervalIntegrable (fun θ : ℝ =>
          ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m) i j)
          MeasureTheory.volume 0 (Real.pi / 2) := fun i j =>
        ((Complex.continuous_ofReal.comp (Real.continuous_sin.mul Real.continuous_cos)).mul
          ((continuous_apply j).comp ((continuous_apply i).comp
            ((continuous_const.mul (optPred_continuous p (ρ_s u₀) (x a))).sub
              ((optPred_continuous p (ρ_s u₀) (x a)).mul continuous_const))))).intervalIntegrable _ _
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      have hmove0 : ∀ θ : ℝ, ∑ i : d, ∑ j : d, ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (K a i j * (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m) j i) =
          ∑ i : d, ∑ j : d, K a i j * (((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m) j i) :=
        fun θ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hmove0]
      have hint_i : ∀ i : d, IntervalIntegrable (fun θ : ℝ =>
          ∑ j : d, K a i j * (((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m) j i))
          MeasureTheory.volume 0 (Real.pi / 2) := fun i =>
        intervalIntegrable_finsetSum Finset.univ _ fun j _ => (hcont_comm j i).const_mul (K a i j)
      rw [intervalIntegral.integral_finsetSum fun i _ => hint_i i]
      have hinner_i : ∀ i : d,
          ∫ θ in (0 : ℝ)..(Real.pi / 2), ∑ j : d, K a i j * (((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m) j i) =
          ∑ j : d, K a i j * ∫ θ in (0 : ℝ)..(Real.pi / 2), ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
            (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m) j i := by
        intro i
        rw [intervalIntegral.integral_finsetSum fun j _ => (hcont_comm j i).const_mul (K a i j)]
        refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
      simp_rw [hinner_i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← hcomm_int j i]; ring
    have hcyc : -((K a * Mx - Mx * K a) * ρ₀.M.log.mat).trace =
        (K a * (ρ₀.M.log.mat * Mx - Mx * ρ₀.M.log.mat)).trace := by
      simp only [sub_mul, Matrix.mul_sub, Matrix.trace_sub]
      have h1 : (K a * Mx * ρ₀.M.log.mat).trace = (K a * (Mx * ρ₀.M.log.mat)).trace := by
        rw [Matrix.mul_assoc]
      have h2 : (Mx * K a * ρ₀.M.log.mat).trace = (K a * (ρ₀.M.log.mat * Mx)).trace := by
        calc (Mx * K a * ρ₀.M.log.mat).trace
            = (ρ₀.M.log.mat * (Mx * K a)).trace := Matrix.trace_mul_comm _ _
          _ = (ρ₀.M.log.mat * Mx * K a).trace := by rw [Matrix.mul_assoc]
          _ = (K a * (ρ₀.M.log.mat * Mx)).trace := Matrix.trace_mul_comm _ _
      rw [h1, h2]; ring
    have hre1 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ * Real.cos θ *
          (K a * (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m)).trace.re =
        (∫ θ in (0 : ℝ)..(Real.pi / 2), ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
          (K a * (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m)).trace).re := by
      have hcont_tr : Continuous (fun θ : ℝ => ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
          (K a * (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m)).trace) :=
        (Complex.continuous_ofReal.comp (Real.continuous_sin.mul Real.continuous_cos)).mul
          ((continuous_const.mul ((continuous_const.mul (optPred_continuous p (ρ_s u₀) (x a))).sub
            ((optPred_continuous p (ρ_s u₀) (x a)).mul continuous_const))).matrix_trace)
      have hmap := (Complex.reCLM.intervalIntegral_comp_comm
        (hcont_tr.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))).symm
      rw [show (∫ θ in (0 : ℝ)..(Real.pi / 2), ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
          (K a * (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m)).trace).re =
        Complex.reCLM (∫ θ in (0 : ℝ)..(Real.pi / 2), ((Real.sin θ * Real.cos θ : ℝ) : ℂ) *
          (K a * (ρ₀.m * optPred p (ρ_s u₀) θ (x a) - optPred p (ρ_s u₀) θ (x a) * ρ₀.m)).trace) from rfl, hmap]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre1]
    have hre2 := congrArg Complex.re htr_c
    rw [← hcyc, Complex.neg_re] at hre2
    simpa [Complex.mul_re] using hre2.symm
  -- Sum hsingle over a : ι
  have hcont_pair : ∀ a : ι, IntervalIntegrable (fun θ : ℝ =>
      pairInner p (ρ_s u₀) (J_theta θ (optPred p (ρ_s u₀) θ (x a))) (J_theta_prime θ (K a)))
      MeasureTheory.volume 0 (Real.pi / 2) := by
    intro a
    simp_rw [pairInner_J_theta_J_theta_prime p (ρ_s u₀) _ _ (K a) (hK a)]
    exact ((Real.continuous_sin.mul Real.continuous_cos).mul
      (Complex.continuous_re.comp ((continuous_const.mul
        ((continuous_const.mul (optPred_continuous p (ρ_s u₀) (x a))).sub
          ((optPred_continuous p (ρ_s u₀) (x a)).mul continuous_const))).matrix_trace))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun a _ => hcont_pair a,
    ← mul_assoc, mul_div_cancel₀ _ Real.pi_pos.ne', Finset.mul_sum]
  rw [hgen, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => hsingle a

/-- Single-generator specialization of `controlled_entropy_deriv_sum` (`eq:controlled-entropy`). -/
theorem controlled_entropy_deriv {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : ℝ → S → MState d)
    (G : ℝ → Matrix d d ℂ) (G' : Matrix d d ℂ) (u₀ : ℝ)
    (hG0 : G u₀ = 1) (hG_deriv : HasDerivAt G G' u₀)
    (hρ_cong : ∀ᶠ u in nhds u₀, (mixState p (ρ_s u)).m = G u * (mixState p (ρ_s u₀)).m * (G u)ᴴ)
    (x : S → ℝ) (K : Matrix d d ℂ) (hK : Kᴴ = -K)
    (hgen : G' * (mixState p (ρ_s u₀)).m + (mixState p (ρ_s u₀)).m * G'ᴴ =
      K * (weightedMoment p (ρ_s u₀) x).mat - (weightedMoment p (ρ_s u₀) x).mat * K) :
    HasDerivAt (fun u => Sᵥₙ (mixState p (ρ_s u)))
      (Real.pi * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        pairInner p (ρ_s u₀)
          (J_theta θ (optPred p (ρ_s u₀) θ x)) (J_theta_prime θ K))) u₀ := by
  simpa using controlled_entropy_deriv_sum (ι := Unit) p ρ_s G G' u₀ hG0 hG_deriv hρ_cong
    (fun _ => x) (fun _ => K) (fun _ => hK) (by simpa using hgen)


end LemGainCore

end WUP.InfoGain
