import WUP.Foundations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Weak Measurement Core (`WUP.WeakMeasurement.Core`)

Formalizes Appendix A (`app_measurement.tex`) of *What Uncertainty Protects*
using real `MState`, `HermitianMat`, `POVM`, `Qubit`, `unitaryEvol`, `heis`,
and `QuantumTest` objects from `WUP.Foundations`:

1. **Covariance identities (`eq:amplitude`, `eq:keep-conserve`):**
   `cov_identity_amplitude` and `cov_identity_conserve`, via
   `calY1 = Y + i Z = Y(I - X)` annihilating `|+⟩`.
2. **Stopping-time work bounds (`eq:stop-work`):**
   `nonincreasing_stop_work`, `nonincreasing_stop_work_unif`, and the
   singularity-free `t = u^2` version `nonincreasing_stop_work_sq` (Blueprint §4.3).
3. **Lemma A.2 (`lem_conservation`, `lem:conservation` / `lem:unread`):**
   Multi-probe weak measurement `H = I ⊗ F + u ∑_i Z_i ⊗ R_i` on `|+⟩^{⊗ M} ⊗ ω`,
   with readout bias `|h_i - m_i| ≤ (u^2/2) Tr(σ R_i^2)`, field conservation
   `|Tr((σ - ω) F)| ≤ u^2 ∑_i Var_σ(R_i)`, conditional spin prediction
   `E[(E[Y_i | Y_{-i}] - sin(2 u c_i))^2] ≤ 4 u^2 Tr(σ (R_i - c_i I)^2)`,
   and the classical randomized replay identity for `σ = ∫_0^1 ω_t dt`.
4. **Lemma A.3 (`lem_update`, `lem:update`):**
   Control-work identity `control_work_identity` (`eq:control-work`), saving
   identity `loss_saving_identity`, singularity-free `u ∈ [0, 1]` loss-update
   identity `lem_update` (`eq:loss-update`, for both operator and scalar
   predictions), plus `binary_field_simplification` (`eq:binary-overview`)
   and `fresh_move_identity` (`eq:fresh-move`).
5. **Lemma A.4 (`lem_start_pulse`, `lem:start-pulse`):**
   Cold-start symmetry bound `‖E[U† A U] - A‖ ≤ 2 κ^2 (‖E G^2‖ + ‖F‖) ‖A‖`.
6. **Lemma A.5 (`lem_occupation`, `lem:occupation`):**
   Graded Hilbert-space occupation norm bound `D_m(t) ≤ (a t)^m / √(m!)`.
-/

noncomputable section

namespace WUP.WeakMeasurement

open BigOperators Matrix MeasureTheory Set WUP.Foundations
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-! ## Helper Layer: Unitary Evolution ODE Uniqueness, Spectral Order, and Integration -/

/-- Uniqueness for Schrödinger evolution: if `g(0) = 1` and `g'(s) = (-i H) g(s)`,
    then `g(t) = unitaryEvol H t`. -/
lemma unitaryEvol_unique_of_hasDerivAt {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) {g : ℝ → Matrix d d ℂ}
    (hg0 : g 0 = 1)
    (hgd : ∀ s : ℝ,
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
      let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      HasDerivAt g (((-Complex.I) • H.mat) * g s) s) (t : ℝ) :
    g t = unitaryEvol H t := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  let f : ℝ → Matrix d d ℂ := fun s => (unitaryEvol H s)ᴴ * g s
  have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have h1 := hasDerivAt_unitaryEvol_conjTranspose H s
    have h2 := hgd s
    have h12 : HasDerivAt f _ s := h1.mul h2
    refine h12.congr_deriv ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
    abel
  have hconst : f t = f 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hf_deriv s) (continuous_const.intervalIntegrable 0 t)
    simp only [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hf0 : f 0 = 1 := by simp [f, hg0]
  rw [hf0] at hconst
  have hu : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H t)
  calc g t = 1 * g t := (Matrix.one_mul _).symm
    _ = (unitaryEvol H t * (unitaryEvol H t)ᴴ) * g t := by rw [hu]
    _ = unitaryEvol H t * f t := by simp only [f, Matrix.mul_assoc]
    _ = unitaryEvol H t := by rw [hconst, Matrix.mul_one]

/-- Continuity of `t ↦ unitaryEvol H t`. -/
lemma continuous_unitaryEvol {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) :
    Continuous (fun s : ℝ => unitaryEvol H s) := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  exact Differentiable.continuous fun s => (hasDerivAt_unitaryEvol H s).differentiableAt

/-- Continuity of `t ↦ heis H t X`. -/
lemma continuous_heis {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (X : Matrix d d ℂ) :
    Continuous (fun s : ℝ => heis H s X) := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  exact Differentiable.continuous fun s => (heis_deriv H s X).differentiableAt

/-- Pull `i [H, ·]` inside `heis H s`: `i [H, heis H s X] = heis H s (i [H, X])`. -/
lemma heis_comm_H {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (s : ℝ) (X : Matrix d d ℂ) :
    Complex.I • (H.mat * heis H s X - heis H s X * H.mat) =
      heis H s (Complex.I • (H.mat * X - X * H.mat)) := by
  have hcomm_H : unitaryEvol H s * H.mat = H.mat * unitaryEvol H s := unitaryEvol_comm_H H s
  have hcomm_H' : (unitaryEvol H s)ᴴ * H.mat = H.mat * (unitaryEvol H s)ᴴ := by
    rw [unitaryEvol_conjTranspose]; exact unitaryEvol_comm_H H (-s)
  unfold heis
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (unitaryEvol H s)ᴴ H.mat, hcomm_H', Matrix.mul_assoc, ← hcomm_H]

/-- Unitary evolution of a real diagonal Hermitian matrix is diagonal with complex phases. -/
lemma unitaryEvol_diagonal {d : Type} [Fintype d] [DecidableEq d]
    (v : d → ℝ) (t : ℝ) :
    unitaryEvol ⟨Matrix.diagonal (fun i => (v i : ℂ)), by
      show (Matrix.diagonal (fun i => (v i : ℂ)))ᴴ = Matrix.diagonal (fun i => (v i : ℂ))
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]⟩ t =
      Matrix.diagonal (fun i => Complex.exp (-Complex.I * ((t * v i : ℝ) : ℂ))) := by
  let H : HermitianMat d ℂ := ⟨Matrix.diagonal (fun i => (v i : ℂ)), by
    show (Matrix.diagonal (fun i => (v i : ℂ)))ᴴ = Matrix.diagonal (fun i => (v i : ℂ))
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]⟩
  symm
  refine unitaryEvol_unique_of_hasDerivAt H
    (g := fun r => Matrix.diagonal (fun i => Complex.exp (-Complex.I * ((r * v i : ℝ) : ℂ))))
    (by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]) ?_ t
  intro s
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  by_cases hij : i = j
  · subst hij
    have hfun : (fun r : ℝ =>
        Matrix.diagonal (fun k => Complex.exp (-Complex.I * ((r * v k : ℝ) : ℂ))) i i) =
        fun r : ℝ => Complex.exp (r * (-Complex.I * (v i : ℂ))) := by
      funext r; simp only [Matrix.diagonal_apply_eq, Complex.ofReal_mul]; congr 1; ring
    rw [hfun]
    have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * (-Complex.I * (v i : ℂ)))
        (-Complex.I * (v i : ℂ)) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (-Complex.I * (v i : ℂ))
    have hexp := (Complex.hasDerivAt_exp _).comp s hlin
    refine hexp.congr_deriv ?_
    change Complex.exp ((s : ℂ) * (-Complex.I * (v i : ℂ))) * (-Complex.I * (v i : ℂ)) =
      (((-Complex.I) • Matrix.diagonal (fun k => (v k : ℂ))) *
        Matrix.diagonal (fun k => Complex.exp (-Complex.I * ((s * v k : ℝ) : ℂ)))) i i
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      Complex.ofReal_mul]
    rw [mul_comm]
    congr 1
    congr 1; ring
  · have hfun : (fun r : ℝ =>
        Matrix.diagonal (fun k => Complex.exp (-Complex.I * ((r * v k : ℝ) : ℂ))) i j) =
        fun _ => 0 := by funext r; simp [Matrix.diagonal_apply_ne, hij]
    rw [hfun]
    have hzero : (((-Complex.I) • H.mat) *
        Matrix.diagonal (fun k => Complex.exp (-Complex.I * ((s * v k : ℝ) : ℂ)))) i j = 0 := by
      change (((-Complex.I) • Matrix.diagonal (fun k => (v k : ℂ))) *
        Matrix.diagonal (fun k => Complex.exp (-Complex.I * ((s * v k : ℝ) : ℂ)))) i j = 0
      simp [Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hij]
    rw [hzero]
    exact hasDerivAt_const s 0

/-- Unitary evolution of a real multiple of identity `r • 1`. -/
lemma unitaryEvol_smul_one {d : Type} [Fintype d] [DecidableEq d] (r t : ℝ) :
    unitaryEvol (r • (1 : HermitianMat d ℂ)) t =
      Complex.exp (-Complex.I * ((t * r : ℝ) : ℂ)) • (1 : Matrix d d ℂ) := by
  have hmat : (r • (1 : HermitianMat d ℂ)) =
      ⟨Matrix.diagonal (fun _ : d => (r : ℂ)), by
        show (Matrix.diagonal (fun _ : d => (r : ℂ)))ᴴ = Matrix.diagonal (fun _ : d => (r : ℂ))
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]⟩ := by
    apply Subtype.ext
    ext i j
    by_cases h : i = j
    · subst h; simp [Complex.real_smul]
    · simp [h]
  rw [hmat, unitaryEvol_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Unitary conjugation commutes with `unitaryEvol`:
    `unitaryEvol (V * H * V†) t = V * unitaryEvol H t * V†`. -/
lemma unitaryEvol_conj_unitary {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (V : Matrix d d ℂ) (hV : V ∈ Matrix.unitaryGroup d ℂ) (t : ℝ) :
    unitaryEvol ⟨V * H.mat * Vᴴ, by
      show (V * H.mat * Vᴴ)ᴴ = V * H.mat * Vᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, H.H, Matrix.mul_assoc]⟩ t =
      V * unitaryEvol H t * Vᴴ := by
  have hVV : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hV
  have hV'V : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hV
  let HV : HermitianMat d ℂ := ⟨V * H.mat * Vᴴ, by
    show (V * H.mat * Vᴴ)ᴴ = V * H.mat * Vᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, H.H, Matrix.mul_assoc]⟩
  symm
  refine unitaryEvol_unique_of_hasDerivAt HV
    (g := fun r => V * unitaryEvol H r * Vᴴ) (by simp [hVV]) ?_ t
  intro s
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  have hd := ((hasDerivAt_unitaryEvol H s).const_mul V).mul_const Vᴴ
  refine hd.congr_deriv ?_
  change V * (((-Complex.I) • H.mat) * unitaryEvol H s) * Vᴴ =
    ((-Complex.I) • (V * H.mat * Vᴴ)) * (V * unitaryEvol H s * Vᴴ)
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV'V, Matrix.one_mul]

/-- Unitary evolution of commuting Hamiltonians factors:
    `unitaryEvol (H₁ + H₂) t = unitaryEvol H₁ t * unitaryEvol H₂ t`. -/
lemma unitaryEvol_add_of_commute {d : Type} [Fintype d] [DecidableEq d]
    (H₁ H₂ : HermitianMat d ℂ) (hcomm : H₁.mat * H₂.mat = H₂.mat * H₁.mat) (t : ℝ) :
    unitaryEvol (H₁ + H₂) t = unitaryEvol H₁ t * unitaryEvol H₂ t := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold unitaryEvol
  rw [HermitianMat.mat_add, smul_add]
  exact NormedSpace.exp_add_of_commute (((show Commute H₁.mat H₂.mat from hcomm).smul_left _).smul_right _)

/-- Unitary conjugation of a mixed state `ρ ↦ U ρ U†`. -/
def mstateConj {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (ρ : MState d) : MState d where
  M := ⟨U * ρ.M.mat * Uᴴ, by
    show (U * ρ.M.mat * Uᴴ)ᴴ = U * ρ.M.mat * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ρ.M.H, Matrix.mul_assoc]⟩
  nonneg := HermitianMat.zero_le_iff.mpr ((HermitianMat.zero_le_iff.mp ρ.nonneg).mul_mul_conjTranspose_same U)
  tr := by
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    have htr : (U * ρ.m * Uᴴ).trace = ρ.m.trace := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    change RCLike.re (U * ρ.m * Uᴴ).trace = 1
    rw [htr]
    exact ρ.tr

@[simp]
lemma mstateConj_m {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (ρ : MState d) :
    (mstateConj U hU ρ).m = U * ρ.m * Uᴴ := rfl

lemma mstateConj_exp_val {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ)
    (ρ : MState d) (A : HermitianMat d ℂ) :
    (mstateConj U hU ρ).exp_val A = RCLike.re (ρ.m * (Uᴴ * A.mat * U)).trace := by
  change RCLike.re ((U * ρ.m * Uᴴ) * A.mat).trace = _
  congr 1
  calc ((U * ρ.m * Uᴴ) * A.mat).trace
      = ((U * ρ.m) * (Uᴴ * A.mat)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Uᴴ * A.mat) * (U * ρ.m)).trace := Matrix.trace_mul_comm _ _
    _ = ((Uᴴ * A.mat * U) * ρ.m).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ.m * (Uᴴ * A.mat * U)).trace := Matrix.trace_mul_comm _ _

/-- Pure-state expectation value `⟨ψ | Q | ψ⟩ = ψ† Q ψ`. -/
def vecExpVal {d : Type} [Fintype d] (ψ : EuclideanSpace ℂ d) (Q : Matrix d d ℂ) : ℂ :=
  star ψ.ofLp ⬝ᵥ (Q *ᵥ ψ.ofLp)

lemma vecExpVal_mul {d : Type} [Fintype d] (ψ : EuclideanSpace ℂ d) (A B : Matrix d d ℂ) :
    vecExpVal ψ (A * B) = star (Aᴴ *ᵥ ψ.ofLp) ⬝ᵥ (B *ᵥ ψ.ofLp) := by
  unfold vecExpVal
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  ext i
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

lemma vecExpVal_hermitian_im {d : Type} [Fintype d] (ψ : EuclideanSpace ℂ d)
    {Q : Matrix d d ℂ} (hQ : Q.IsHermitian) :
    (vecExpVal ψ Q).im = 0 := by
  have hconj : star (vecExpVal ψ Q) = vecExpVal ψ Q := by
    unfold vecExpVal
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', star_star, Pi.star_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hQij : star (Q j i) = Q i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun₂ hQ i j
    rw [hQij]; ring
  have him : -(vecExpVal ψ Q).im = (vecExpVal ψ Q).im := by
    simpa [Complex.star_def] using congrArg Complex.im hconj
  linarith

lemma vecExpVal_conjTranspose_mul_self {d : Type} [Fintype d]
    (ψ : EuclideanSpace ℂ d) (A : Matrix d d ℂ) :
    vecExpVal ψ (Aᴴ * A) = (‖WithLp.toLp 2 (A *ᵥ ψ.ofLp)‖ ^ 2 : ℝ) := by
  rw [vecExpVal_mul, Matrix.conjTranspose_conjTranspose]
  simp only [EuclideanSpace.norm_sq_eq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma vecExpVal_add {d : Type} [Fintype d] (ψ : EuclideanSpace ℂ d) (A B : Matrix d d ℂ) :
    vecExpVal ψ (A + B) = vecExpVal ψ A + vecExpVal ψ B := by
  simp [vecExpVal, Matrix.add_mulVec, dotProduct_add]

lemma vecExpVal_smul {d : Type} [Fintype d] (ψ : EuclideanSpace ℂ d) (c : ℂ) (A : Matrix d d ℂ) :
    vecExpVal ψ (c • A) = c * vecExpVal ψ A := by
  simp [vecExpVal, Matrix.smul_mulVec, dotProduct_smul]

lemma trace_pure_mul {d : Type} [Fintype d] [DecidableEq d]
    (ψ : Ket d) (Q : Matrix d d ℂ) :
    ((MState.pure ψ).m * Q).trace = vecExpVal (WithLp.toLp 2 ψ.vec) Q := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply,
    vecExpVal, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ψ.vec i * starRingEnd ℂ (ψ.vec j) * Q j i =
    starRingEnd ℂ (ψ.vec j) * (Q j i * ψ.vec i)
  ring

/-- Spectral decomposition of any mixed state `ρ` into orthonormal eigenstates. -/
lemma mstate_spectral_decomp {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) :
    ∃ (p : d → ℝ) (φ : d → Ket d),
      (∀ k, 0 ≤ p k) ∧
      (∑ k, p k = 1) ∧
      (ρ.m = ∑ k : d, (p k : ℂ) • (MState.pure (φ k)).m) := by
  let p : d → ℝ := ρ.M.H.eigenvalues
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k => (HermitianMat.zero_le_iff.mp ρ.nonneg).eigenvalues_nonneg k
  have hphi_norm : ∀ k : d, ∑ x : d, ‖(ρ.M.H.eigenvectorBasis k).ofLp x‖ ^ 2 = 1 := by
    intro k
    have h1 := (ρ.M.H.eigenvectorBasis k).norm_sq_eq
    have hu : ‖ρ.M.H.eigenvectorBasis k‖ = 1 := ρ.M.H.eigenvectorBasis.orthonormal.1 k
    rw [hu, one_pow] at h1
    exact h1.symm
  let φ : d → Ket d := fun k => ⟨(ρ.M.H.eigenvectorBasis k).ofLp, hphi_norm k⟩
  have hdecomp : ρ.m = ∑ k : d, (p k : ℂ) • (MState.pure (φ k)).m := by
    have hspec := ρ.M.H.spectral_theorem
    set U := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
    have hspec' : ρ.m = U * Matrix.diagonal (fun k => (p k : ℂ)) * Uᴴ := by
      have h1 : ρ.M.mat = U * Matrix.diagonal (fun k => (p k : ℂ)) * star U := by
        simpa [U, p, Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec
      exact h1
    rw [hspec']
    ext x y
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, MState.pure_apply, smul_eq_mul, φ, Complex.star_def]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hUx : U x k = (ρ.M.H.eigenvectorBasis k).ofLp x := by
      simp [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    have hUy : U y k = (ρ.M.H.eigenvectorBasis k).ofLp y := by
      simp [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [hUx, hUy]
    change (ρ.M.H.eigenvectorBasis k).ofLp x * (p k : ℂ) * starRingEnd ℂ ((ρ.M.H.eigenvectorBasis k).ofLp y) =
      (p k : ℂ) * ((ρ.M.H.eigenvectorBasis k).ofLp x * starRingEnd ℂ ((ρ.M.H.eigenvectorBasis k).ofLp y))
    ring
  have hp_sum : ∑ k, p k = 1 := by
    have htr := congrArg Matrix.trace hdecomp
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] at htr
    have htr1 : ∀ k : d, (MState.pure (φ k)).m.trace = 1 := by
      intro k
      have heq : ((MState.pure (φ k)).M.trace : ℂ) = (MState.pure (φ k)).m.trace := by
        simp
      rw [← heq, (MState.pure (φ k)).tr]
      simp
    have hρtr : ρ.m.trace = 1 := by
      have heq : (ρ.M.trace : ℂ) = ρ.m.trace := by
        simp
      rw [← heq, ρ.tr]
      simp
    simp_rw [htr1, mul_one] at htr
    rw [hρtr, ← Complex.ofReal_sum] at htr
    exact_mod_cast htr.symm
  exact ⟨p, φ, hp_nonneg, hp_sum, hdecomp⟩

open scoped Matrix.Norms.L2Operator in
/-- If a Hermitian matrix `A` satisfies `-c I ≤ A ≤ c I` (with `0 ≤ c`), then `‖A‖ ≤ c`
    in L2 operator norm. -/
lemma hermitian_l2_opNorm_le_of_bounds {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hlo : (-c) • (1 : HermitianMat d ℂ) ≤ A) (hhi : A ≤ c • (1 : HermitianMat d ℂ)) :
    ‖A.mat‖ ≤ c := by
  have hspec := A.H.spectral_theorem
  set U := (A.H.eigenvectorUnitary : Matrix d d ℂ)
  have hA : A.mat = U * Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * Uᴴ := by
    have h1 : A.mat = U * Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec
    exact h1
  have heig_le : ∀ i : d, |A.H.eigenvalues i| ≤ c := by
    intro i
    have h1 : A.H.eigenvalues i ≤ c := HermitianMat.le_smul_one_imp_eigenvalues_le A c hhi i
    have h2 : -c ≤ A.H.eigenvalues i := by
      have hquad := (HermitianMat.le_iff_mulVec_le (A := (-c) • (1 : HermitianMat d ℂ)) (B := A)).mp hlo
        (A.H.eigenvectorBasis i).ofLp
      have hv : star (A.H.eigenvectorBasis i).ofLp ⬝ᵥ (A.H.eigenvectorBasis i).ofLp = 1 := by
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
        simp [A.H.eigenvectorBasis.orthonormal.1 i]
      have hmul : A.mat *ᵥ (A.H.eigenvectorBasis i).ofLp =
          (A.H.eigenvalues i : ℂ) • (A.H.eigenvectorBasis i).ofLp := by
        simpa using A.H.mulVec_eigenvectorBasis i
      rw [hmul, dotProduct_smul, hv, smul_eq_mul, mul_one] at hquad
      have hlhs : star (A.H.eigenvectorBasis i).ofLp ⬝ᵥ
          (((-c) • (1 : HermitianMat d ℂ)).mat *ᵥ (A.H.eigenvectorBasis i).ofLp) = (-c : ℂ) := by
        have h1' : ((-c) • (1 : HermitianMat d ℂ)).mat *ᵥ (A.H.eigenvectorBasis i).ofLp =
            ((-c : ℝ) : ℂ) • (A.H.eigenvectorBasis i).ofLp := by
          rw [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_mulVec, Matrix.one_mulVec]
          ext k; simp [Complex.real_smul]
        rw [h1', dotProduct_smul, hv, smul_eq_mul, mul_one]
        push_cast; rfl
      rw [hlhs] at hquad
      exact_mod_cast hquad
    exact abs_le.mpr ⟨h2, h1⟩
  have hdiag : ‖Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ))‖ ≤ c := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_
    simpa [Complex.norm_real, Real.norm_eq_abs] using heig_le i
  have hU1 : ‖U‖ ≤ 1 := unitary_l2_opNorm_le_one A.H.eigenvectorUnitary.2
  have hU2 : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU1
  rw [hA]
  calc ‖U * Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * Uᴴ‖
      ≤ ‖U * Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ))‖ * ‖Uᴴ‖ := norm_mul_le _ _
    _ ≤ (‖U‖ * ‖Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ))‖) * ‖Uᴴ‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * c) * 1 := by gcongr
    _ = c := by ring

open scoped Matrix.Norms.L2Operator in
/-- Every Hermitian matrix satisfies `-‖A‖ • 1 ≤ A ≤ ‖A‖ • 1` in the Loewner order. -/
lemma hermitian_bounds_of_l2_opNorm {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) :
    (-‖A.mat‖) • (1 : HermitianMat d ℂ) ≤ A ∧ A ≤ ‖A.mat‖ • (1 : HermitianMat d ℂ) := by
  have heig : ∀ i : d, |A.H.eigenvalues i| ≤ ‖A.mat‖ := by
    intro i
    let v := A.H.eigenvectorBasis i
    have hv1 : ‖v‖ = 1 := A.H.eigenvectorBasis.orthonormal.1 i
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) A.mat v = (A.H.eigenvalues i : ℂ) • v := by
      ext j
      simpa [Matrix.ofLp_toEuclideanCLM, v] using congrFun (A.H.mulVec_eigenvectorBasis i) j
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A.mat) v
    rw [hmul, norm_smul, hv1, mul_one, Matrix.l2_opNorm_toEuclideanCLM, Complex.norm_real,
      Real.norm_eq_abs] at hle
    simpa using hle
  constructor
  · rw [HermitianMat.le_iff]
    have hspec := A.H.spectral_theorem
    set U := (A.H.eigenvectorUnitary : Matrix d d ℂ)
    have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp A.H.eigenvectorUnitary.2
    have hA : A.mat = U * Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * Uᴴ := by
      have h1 : A.mat = U * Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec
      exact h1
    have hdecomp : (A - (-‖A.mat‖) • (1 : HermitianMat d ℂ)).mat =
        U * Matrix.diagonal (fun i => ((A.H.eigenvalues i + ‖A.mat‖ : ℝ) : ℂ)) * Uᴴ := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
      have hI : (-‖A.mat‖ : ℝ) • (1 : Matrix d d ℂ) =
          U * Matrix.diagonal (fun _ => ((-‖A.mat‖ : ℝ) : ℂ)) * Uᴴ := by
        have hcomm : U * Matrix.diagonal (fun _ => ((-‖A.mat‖ : ℝ) : ℂ)) =
            ((-‖A.mat‖ : ℝ) : ℂ) • U := by
          ext i j; simp [Matrix.mul_diagonal, mul_comm]
        rw [hcomm, Matrix.smul_mul, hUU]
        ext i j; simp [Complex.real_smul]
      rw [hI]
      nth_rw 1 [hA]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdecomp]
    have hdiag : (Matrix.diagonal (fun i => ((A.H.eigenvalues i + ‖A.mat‖ : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have h1 := (abs_le.mp (heig i)).1
      exact_mod_cast (show 0 ≤ A.H.eigenvalues i + ‖A.mat‖ by linarith)
    exact hdiag.mul_mul_conjTranspose_same U
  · exact HermitianMat.eigenvalues_le_imp_le_smul_one A ‖A.mat‖ fun i => (abs_le.mp (heig i)).2

/-- Real Cauchy-Schwarz for continuous functions on `[0, 1]`. -/
lemma integral_cauchy_schwarz_Icc {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, f t * g t) ^ 2 ≤
      (∫ t in (0 : ℝ)..1, f t ^ 2) * (∫ t in (0 : ℝ)..1, g t ^ 2) := by
  have hf2 : IntervalIntegrable (fun t => f t ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hg2 : IntervalIntegrable (fun t => g t ^ 2) volume 0 1 :=
    (hg.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hfg : IntervalIntegrable (fun t => f t * g t) volume 0 1 :=
    (hf.mul hg).intervalIntegrable_of_Icc zero_le_one
  set A := ∫ t in (0 : ℝ)..1, f t ^ 2
  set B := ∫ t in (0 : ℝ)..1, f t * g t
  set C := ∫ t in (0 : ℝ)..1, g t ^ 2
  have hquad : ∀ r : ℝ, 0 ≤ A * r ^ 2 + 2 * B * r + C := by
    intro r
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (r * f t + g t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    have hexp : ∀ t : ℝ, (r * f t + g t) ^ 2 =
        r ^ 2 * f t ^ 2 + (2 * r) * (f t * g t) + g t ^ 2 := fun t => by ring
    simp_rw [hexp] at hnonneg
    have h1 : IntervalIntegrable (fun t => r ^ 2 * f t ^ 2) volume 0 1 := hf2.const_mul _
    have h2 : IntervalIntegrable (fun t => (2 * r) * (f t * g t)) volume 0 1 := hfg.const_mul _
    rw [intervalIntegral.integral_add (h1.add h2) hg2,
      intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnonneg
    linarith
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hlin : ∀ r : ℝ, 0 ≤ 2 * B * r + C := by
      intro r; simpa [hA0] using hquad r
    have hB0 : B = 0 := by
      by_contra hB
      have hcontra := hlin (-(C + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      have hsimp : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
        field_simp [h2B]; ring
      linarith
    simp [hA0, hB0]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-! ## 1. Qubit `|+⟩` States and Covariance Identities (`eq:amplitude`, `eq:keep-conserve`) -/

/-- Single-qubit `|+⟩ = (|0⟩ + |1⟩) / √2` ket. -/
def ketPlus : Ket Qubit where
  vec := fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ)
  normalized' := by
    rw [Fin.sum_univ_two]
    simp only [Complex.norm_real, Real.norm_eq_abs, one_div, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- `M`-qubit product state `|+⟩^{⊗ M}` on `QubitVec M`. -/
def ketPlusAll (M : ℕ) : Ket (QubitVec M) where
  vec := fun _ => (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ)
  normalized' := by
    simp only [Complex.norm_real, Real.norm_eq_abs, one_div, inv_pow, abs_inv,
      abs_pow, abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    rw [← pow_mul, mul_comm M 2, pow_mul,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
    push_cast
    exact mul_inv_cancel₀ h2

/-- Single-qubit ladder operator `𝒴 = Y + i Z = Y (I - X)`. -/
def calY1 : Matrix Qubit Qubit ℂ :=
  (Qubit.Y : Matrix Qubit Qubit ℂ) + Complex.I • (Qubit.Z : Matrix Qubit Qubit ℂ)

lemma calY1_eq_Y_mul_one_sub_X :
    calY1 = (Qubit.Y : Matrix Qubit Qubit ℂ) * ((1 : Matrix Qubit Qubit ℂ) - Qubit.X) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [calY1, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]

lemma calY1_conj_mul_self :
    (1 / 4 : ℂ) • (calY1ᴴ * calY1) =
      (1 / 2 : ℂ) • ((1 : Matrix Qubit Qubit ℂ) - Qubit.X) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [calY1, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma calY1_mulVec_ketPlus : calY1 *ᵥ ketPlus.vec = 0 := by
  ext i
  fin_cases i <;>
    simp [calY1, ketPlus, Qubit.Y, Qubit.Z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma Z_mulVec_ketPlus_eq_I_smul_Y :
    (Qubit.Z : Matrix Qubit Qubit ℂ) *ᵥ ketPlus.vec =
      Complex.I • ((Qubit.Y : Matrix Qubit Qubit ℂ) *ᵥ ketPlus.vec) := by
  ext i
  fin_cases i <;>
    simp [ketPlus, Qubit.Y, Qubit.Z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← mul_assoc]

/-- **Covariance identity (`eq:amplitude`):**
    If Hermitian `ν, P₀` satisfy `ν ψ = i P₀ ψ`, then for every matrix `Q`:
    `Re ⟨ψ | ν Q | ψ⟩ = Im ⟨ψ | P₀ Q | ψ⟩` and
    `Re ⟨ψ | P₀ Q | ψ⟩ = - Im ⟨ψ | ν Q | ψ⟩`. -/
theorem cov_identity_amplitude {d : Type} [Fintype d]
    (ψ : EuclideanSpace ℂ d) {ν P₀ : Matrix d d ℂ}
    (hν : ν.IsHermitian) (hP₀ : P₀.IsHermitian)
    (hrel : ν *ᵥ ψ.ofLp = Complex.I • (P₀ *ᵥ ψ.ofLp))
    (Q : Matrix d d ℂ) :
    (vecExpVal ψ (ν * Q)).re = (vecExpVal ψ (P₀ * Q)).im ∧
    (vecExpVal ψ (P₀ * Q)).re = -(vecExpVal ψ (ν * Q)).im := by
  have hmain : vecExpVal ψ (ν * Q) = (-Complex.I) * vecExpVal ψ (P₀ * Q) := by
    rw [vecExpVal_mul, vecExpVal_mul, show νᴴ = ν from hν, show P₀ᴴ = P₀ from hP₀, hrel]
    simp [star_smul, smul_dotProduct]
  constructor
  · rw [hmain]; simp
  · rw [hmain]; simp

/-- **Covariance conservation identity (`eq:keep-conserve`):**
    If Hermitian `ν, P₀, A₀` satisfy `ν ψ = i P₀ ψ` and `P₀` commutes with `A₀`, then
    `Re ⟨ψ | ν A(t) | ψ⟩ = Im ⟨ψ | P₀ A(t) | ψ⟩ = - ∫_0^t Im ⟨ψ | Ṗ(s) A(t) | ψ⟩ ds`. -/
theorem cov_identity_conserve {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ψ : EuclideanSpace ℂ d)
    {ν P₀ A₀ : Matrix d d ℂ}
    (hν : ν.IsHermitian) (hP₀ : P₀.IsHermitian) (hA₀ : A₀.IsHermitian)
    (hrel : ν *ᵥ ψ.ofLp = Complex.I • (P₀ *ᵥ ψ.ofLp))
    (hcomm : P₀ * A₀ = A₀ * P₀) (t : ℝ) :
    (vecExpVal ψ (ν * heis H t A₀)).re = (vecExpVal ψ (P₀ * heis H t A₀)).im ∧
    (vecExpVal ψ (P₀ * heis H t A₀)).im =
      - ∫ s in (0 : ℝ)..t,
          (vecExpVal ψ ((Complex.I • (H.mat * heis H s P₀ - heis H s P₀ * H.mat)) *
            heis H t A₀)).im := by
  have hamp := (cov_identity_amplitude ψ hν hP₀ hrel (heis H t A₀)).1
  refine ⟨hamp, ?_⟩
  let g : ℝ → ℝ := fun s => (vecExpVal ψ (heis H s P₀ * heis H t A₀)).im
  let g' : ℝ → ℝ := fun s =>
    (vecExpVal ψ ((Complex.I • (H.mat * heis H s P₀ - heis H s P₀ * H.mat)) *
      heis H t A₀)).im
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  let L_lin : Matrix d d ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (vecExpVal ψ (M * heis H t A₀)).im
      map_add' := fun M₁ M₂ => by simp [Matrix.add_mul, vecExpVal_add]
      map_smul' := fun r M => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hr : (r • M) * heis H t A₀ = (r : ℂ) • (M * heis H t A₀) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hr, vecExpVal_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero] }
  let L : Matrix d d ℂ →L[ℝ] ℝ := L_lin.toContinuousLinearMap
  have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s =>
    L.hasFDerivAt.comp_hasDerivAt s (heis_deriv H s P₀)
  have hcont_heis : Continuous (fun s : ℝ => heis H s P₀) := continuous_heis H P₀
  have hcont_g' : Continuous g' := by
    have hmul : Continuous (fun s : ℝ =>
        Complex.I • (H.mat * heis H s P₀ - heis H s P₀ * H.mat)) :=
      ((continuous_const.mul hcont_heis).sub (hcont_heis.mul continuous_const)).const_smul Complex.I
    exact L.continuous.comp hmul
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s) (hcont_g'.intervalIntegrable 0 t)
  have hg0 : g 0 = (vecExpVal ψ (P₀ * heis H t A₀)).im := by simp [g]
  have hgt : g t = 0 := by
    have hcomm_t : heis H t P₀ * heis H t A₀ = heis H t A₀ * heis H t P₀ := by
      unfold heis
      have hu : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H t)
      calc (unitaryEvol H t)ᴴ * P₀ * unitaryEvol H t *
            ((unitaryEvol H t)ᴴ * A₀ * unitaryEvol H t)
          = (unitaryEvol H t)ᴴ * P₀ * (unitaryEvol H t * (unitaryEvol H t)ᴴ) *
            A₀ * unitaryEvol H t := by simp only [Matrix.mul_assoc]
        _ = (unitaryEvol H t)ᴴ * (P₀ * A₀) * unitaryEvol H t := by
            rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (unitaryEvol H t)ᴴ * (A₀ * P₀) * unitaryEvol H t := by rw [hcomm]
        _ = (unitaryEvol H t)ᴴ * A₀ * (unitaryEvol H t * (unitaryEvol H t)ᴴ) *
            P₀ * unitaryEvol H t := by
            rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (unitaryEvol H t)ᴴ * A₀ * unitaryEvol H t *
            ((unitaryEvol H t)ᴴ * P₀ * unitaryEvol H t) := by simp only [Matrix.mul_assoc]
    have hPtH : (heis H t P₀).IsHermitian := by
      unfold heis Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hP₀, Matrix.mul_assoc]
    have hAtH : (heis H t A₀).IsHermitian := by
      unfold heis Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hA₀, Matrix.mul_assoc]
    have hprodH : (heis H t P₀ * heis H t A₀).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, hPtH, hAtH, ← hcomm_t]
    exact vecExpVal_hermitian_im ψ hprodH
  linarith

/-! ## 2. Stopping-Time Work Inequalities (`eq:stop-work`) -/

/-- **Nonincreasing stopping-density work bound (`eq:stop-work`):**
    For continuous nonnegative `a` and continuous nonnegative nonincreasing `w` on `[0, 1]`,
    `2 ∫_0^1 w(t) a(t) (∫_0^t a(s) ds) dt ≤ (∫_0^1 √w(t) a(t) dt)^2 ≤ ∫_0^1 w(t) a(t)^2 dt`. -/
theorem nonincreasing_stop_work {a w : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Icc 0 1)) (ha_nn : ∀ t ∈ Icc 0 1, 0 ≤ a t)
    (hw_cont : ContinuousOn w (Icc 0 1)) (hw_nn : ∀ t ∈ Icc 0 1, 0 ≤ w t)
    (hw_anti : AntitoneOn w (Icc 0 1)) :
    2 * ∫ t in (0 : ℝ)..1, w t * a t * (∫ s in (0 : ℝ)..t, a s) ≤
      (∫ t in (0 : ℝ)..1, Real.sqrt (w t) * a t) ^ 2 ∧
    (∫ t in (0 : ℝ)..1, Real.sqrt (w t) * a t) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, w t * a t ^ 2 := by
  let f : ℝ → ℝ := fun t => Real.sqrt (w t) * a t
  have hf_cont : ContinuousOn f (Icc 0 1) := (Real.continuous_sqrt.comp_continuousOn hw_cont).mul ha_cont
  have hf_int : ∀ t ∈ Icc (0 : ℝ) 1, IntervalIntegrable f volume 0 t := fun t ht =>
    (hf_cont.mono (by intro x hx; rw [uIcc_of_le ht.1] at hx; exact ⟨hx.1, hx.2.trans ht.2⟩)).intervalIntegrable
  let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f s
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) (μ := volume)
      (by rw [uIcc_of_le zero_le_one]; exact hf_cont.integrableOn_Icc)
    rwa [uIcc_of_le zero_le_one] at hc
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f t) t := by
    intro t ht
    have hint : IntervalIntegrable f volume 0 t := hf_int t ⟨ht.1.le, ht.2.le⟩
    have hcontAt : ContinuousAt f t := hf_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hmeas : StronglyMeasurableAtFilter f (nhds t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf_cont.mono Ioo_subset_Icc_self) t ht
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hFsq_eq : 2 * ∫ t in (0 : ℝ)..1, f t * F t = (∫ t in (0 : ℝ)..1, f t) ^ 2 := by
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => F x ^ 2) (2 * (f t * F t)) t := by
      intro t ht
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hF_deriv t ht).fun_pow 2
    have hint2 : IntervalIntegrable (fun t => 2 * (f t * F t)) volume 0 1 :=
      (continuousOn_const.mul (hf_cont.mul hF_cont)).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((continuous_pow 2).comp_continuousOn hF_cont) hd hint2
    have hF0 : F 0 = 0 := by simp [F]
    dsimp only [Function.comp_def] at hftc
    rw [intervalIntegral.integral_const_mul, hF0, zero_pow two_ne_zero, sub_zero] at hftc
    exact hftc
  constructor
  · have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        w t * a t * (∫ s in (0 : ℝ)..t, a s) ≤ f t * F t := by
      intro t ht
      have hinner : Real.sqrt (w t) * (∫ s in (0 : ℝ)..t, a s) ≤ F t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on ht.1
          (((continuousOn_const.mul ha_cont).mono
            (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_of_Icc ht.1)
          (hf_int t ht) fun s hs => ?_
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have hle : Real.sqrt (w t) ≤ Real.sqrt (w s) := Real.sqrt_le_sqrt (hw_anti hs1 ht hs.2)
        exact mul_le_mul_of_nonneg_right hle (ha_nn s hs1)
      calc w t * a t * (∫ s in (0 : ℝ)..t, a s)
          = (Real.sqrt (w t) * a t) * (Real.sqrt (w t) * (∫ s in (0 : ℝ)..t, a s)) := by
            rw [show (Real.sqrt (w t) * a t) * (Real.sqrt (w t) * ∫ s in (0 : ℝ)..t, a s) =
                (Real.sqrt (w t) * Real.sqrt (w t)) * a t * ∫ s in (0 : ℝ)..t, a s by ring,
              Real.mul_self_sqrt (hw_nn t ht)]
        _ ≤ f t * F t :=
            mul_le_mul_of_nonneg_left hinner (mul_nonneg (Real.sqrt_nonneg _) (ha_nn t ht))
    have hA_cont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, a s) (Icc 0 1) := by
      have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) (μ := volume)
        (by rw [uIcc_of_le zero_le_one]; exact ha_cont.integrableOn_Icc)
      rwa [uIcc_of_le zero_le_one] at hc
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hw_cont.mul ha_cont).mul hA_cont |>.intervalIntegrable_of_Icc zero_le_one)
      ((hf_cont.mul hF_cont).intervalIntegrable_of_Icc zero_le_one) hpt
    simp only [Pi.mul_apply] at hmono
    linarith [hFsq_eq]
  · have hcs := integral_cauchy_schwarz_Icc (f := fun _ => (1 : ℝ)) (g := f)
      continuousOn_const hf_cont
    simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one] at hcs
    have hfsq : ∫ t in (0 : ℝ)..1, f t ^ 2 = ∫ t in (0 : ℝ)..1, w t * a t ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [f, mul_pow, Real.sq_sqrt (hw_nn t ht)]
    linarith

/-- Uniform stopping-time specialization of `eq:stop-work` (`w ≡ 1`). -/
theorem nonincreasing_stop_work_unif {a : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Icc 0 1)) (ha_nn : ∀ t ∈ Icc 0 1, 0 ≤ a t) :
    2 * ∫ t in (0 : ℝ)..1, a t * (∫ s in (0 : ℝ)..t, a s) ≤
      ∫ t in (0 : ℝ)..1, a t ^ 2 := by
  have h := nonincreasing_stop_work ha_cont ha_nn continuousOn_const
    (fun _ _ => zero_le_one) (fun _ _ _ _ _ => le_rfl)
  simpa using h.1.trans h.2

/-- **Singularity-free `t = u^2` stopping-time work bound (`eq:stop-work`, Blueprint §4.3):**
    Directly parameterized in the uniform draw `u ∈ [0, 1]` with zero endpoint singularity:
    `2 ∫_0^1 a(u^2) (∫_0^{u^2} a(s) ds) du ≤ ∫_0^1 a(u^2)^2 du`. -/
theorem nonincreasing_stop_work_sq {a : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Icc 0 1)) (ha_nn : ∀ t ∈ Icc 0 1, 0 ≤ a t) :
    2 * ∫ u in (0 : ℝ)..1, a (u ^ 2) * (∫ s in (0 : ℝ)..(u ^ 2), a s) ≤
      ∫ u in (0 : ℝ)..1, a (u ^ 2) ^ 2 := by
  have hsq_mem : ∀ u ∈ Icc (0 : ℝ) 1, u ^ 2 ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨sq_nonneg u, by nlinarith [hu.1, hu.2]⟩
  have ha_sq_cont : ContinuousOn (fun u => a (u ^ 2)) (Icc 0 1) :=
    ha_cont.comp (continuous_pow 2).continuousOn (fun u hu => hsq_mem u hu)
  let g : ℝ → ℝ := fun u => Real.sqrt u * a (u ^ 2)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    Real.continuous_sqrt.continuousOn.mul ha_sq_cont
  let G : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, g v
  have hG_cont : ContinuousOn G (Icc 0 1) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) (μ := volume)
      (by rw [uIcc_of_le zero_le_one]; exact hg_cont.integrableOn_Icc)
    rwa [uIcc_of_le zero_le_one] at hc
  have hG_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt G (g u) u := by
    intro u hu
    have hint : IntervalIntegrable g volume 0 u :=
      (hg_cont.mono (fun x hx => by
        rw [uIcc_of_le hu.1.le] at hx; exact ⟨hx.1, hx.2.trans hu.2.le⟩)).intervalIntegrable
    have hcontAt : ContinuousAt g u := hg_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hmeas : StronglyMeasurableAtFilter g (nhds u) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono Ioo_subset_Icc_self) u hu
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hsub : ∀ u ∈ Icc (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..(u ^ 2), a s = ∫ v in (0 : ℝ)..u, a (v ^ 2) * (2 * v) := by
    intro u hu
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (a := (0 : ℝ)) (b := u) (f := fun v => v ^ 2) (f' := fun v => 2 * v) (g := a)
      (fun v _ => by simpa using hasDerivAt_pow 2 v)
      (by fun_prop)
      (ha_cont.mono (by
        rintro _ ⟨v, hv, rfl⟩
        rw [uIcc_of_le hu.1] at hv
        exact hsq_mem v ⟨hv.1, hv.2.trans hu.2⟩))
    simpa [Function.comp_def] using hcomp.symm
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
      a (u ^ 2) * (∫ s in (0 : ℝ)..(u ^ 2), a s) ≤ 2 * (g u * G u) := by
    intro u hu
    rw [hsub u hu]
    have hinner : ∫ v in (0 : ℝ)..u, a (v ^ 2) * (2 * v) ≤ 2 * Real.sqrt u * G u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hu.1
        ((ha_sq_cont.mul (continuous_const.mul continuous_id).continuousOn |>.mono
          (fun v hv => ⟨hv.1, hv.2.trans hu.2⟩)).intervalIntegrable_of_Icc hu.1)
        ((continuousOn_const.mul hg_cont |>.mono
          (fun v hv => ⟨hv.1, hv.2.trans hu.2⟩)).intervalIntegrable_of_Icc hu.1)
        fun v hv => ?_
      have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
      have hv_le : v ≤ Real.sqrt u * Real.sqrt v := by
        have hsq : v ^ 2 ≤ (Real.sqrt u * Real.sqrt v) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hu.1, Real.sq_sqrt hv.1]
          nlinarith [hv.1, hv.2]
        have hsqrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq hv.1, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))] at hsqrt
      have ha_v : 0 ≤ a (v ^ 2) := ha_nn (v ^ 2) (hsq_mem v hv1)
      dsimp only [g]
      nlinarith
    have ha_u : 0 ≤ a (u ^ 2) := ha_nn (u ^ 2) (hsq_mem u hu)
    calc a (u ^ 2) * (∫ v in (0 : ℝ)..u, a (v ^ 2) * (2 * v))
        ≤ a (u ^ 2) * (2 * Real.sqrt u * G u) := mul_le_mul_of_nonneg_left hinner ha_u
      _ = 2 * (g u * G u) := by dsimp only [g]; ring
  have hA_cont : ContinuousOn (fun u => ∫ s in (0 : ℝ)..(u ^ 2), a s) (Icc 0 1) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) (μ := volume)
      (by rw [uIcc_of_le zero_le_one]; exact ha_cont.integrableOn_Icc)
    rw [uIcc_of_le zero_le_one] at hc
    exact hc.comp (continuous_pow 2).continuousOn (fun u hu => hsq_mem u hu)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((ha_sq_cont.mul hA_cont).intervalIntegrable_of_Icc zero_le_one)
    ((continuousOn_const.mul (hg_cont.mul hG_cont)).intervalIntegrable_of_Icc zero_le_one) hpt
  have hGsq : ∫ u in (0 : ℝ)..1, 2 * (g u * G u) = (∫ u in (0 : ℝ)..1, g u) ^ 2 := by
    have hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => G x ^ 2) (2 * (g u * G u)) u := by
      intro u hu
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hG_deriv u hu).fun_pow 2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((continuous_pow 2).comp_continuousOn hG_cont) hd
      ((continuousOn_const.mul (hg_cont.mul hG_cont)).intervalIntegrable_of_Icc zero_le_one)
    have hG0 : G 0 = 0 := by simp [G]
    dsimp only [Function.comp_def] at hftc
    rw [hG0, zero_pow two_ne_zero, sub_zero] at hftc
    exact hftc
  have hcs := integral_cauchy_schwarz_Icc (f := Real.sqrt) (g := fun u => a (u ^ 2))
    Real.continuous_sqrt.continuousOn ha_sq_cont
  have hsqrt_int : ∫ u in (0 : ℝ)..1, Real.sqrt u ^ 2 = 1 / 2 := by
    have hcongr : ∫ u in (0 : ℝ)..1, Real.sqrt u ^ 2 = ∫ u in (0 : ℝ)..1, u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le zero_le_one] at hu
      exact Real.sq_sqrt hu.1
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => u ^ 2 / 2) (f' := fun u : ℝ => u) (a := 0) (b := 1)
      (fun u _ => by simpa [mul_comm] using (hasDerivAt_pow 2 u).div_const 2)
      (continuous_id.intervalIntegrable 0 1)
    rw [hftc]
    norm_num
  rw [hsqrt_int] at hcs
  simp only [Pi.mul_apply, g] at hmono
  dsimp only [g] at hGsq
  linarith [hmono, hGsq, hcs]

/-! ## 3. Multi-Probe Weak Measurement & Lemma A.2 (`lem_conservation`) -/

/-- Sign `±1` associated with a computational basis bit `b : Qubit` (`0 ↦ +1`, `1 ↦ -1`). -/
def qubitSign (b : Qubit) : ℝ := if b = 0 then 1 else -1

/-- Single-site Pauli string acting as `p` on probe `i : Fin M` and `I` elsewhere. -/
def probePauli (M : ℕ) (i : Fin M) (p : Pauli1) : PauliString M :=
  fun j => if j = i then p else .I

/-- Probe Pauli `X_i`, `Y_i`, `Z_i` on `QubitVec M`. -/
def probeX (M : ℕ) (i : Fin M) : Matrix (QubitVec M) (QubitVec M) ℂ := pauliMat (probePauli M i .X)
def probeY (M : ℕ) (i : Fin M) : Matrix (QubitVec M) (QubitVec M) ℂ := pauliMat (probePauli M i .Y)
def probeZ (M : ℕ) (i : Fin M) : Matrix (QubitVec M) (QubitVec M) ℂ := pauliMat (probePauli M i .Z)

/-- Flip-detection projection `|-⟩⟨-|_i = (I - X_i) / 2` on probe `i`. -/
def probeProjMinus (M : ℕ) (i : Fin M) : HermitianMat (QubitVec M) ℂ :=
  (1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec M) ℂ) - pauliHerm (probePauli M i .X))

lemma probeProjMinus_nonneg (M : ℕ) (i : Fin M) : 0 ≤ probeProjMinus M i := by
  rw [HermitianMat.zero_le_iff]
  have hsq : ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) - probeX M i)ᴴ *
      ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) - probeX M i) =
      (2 : ℂ) • ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) - probeX M i) := by
    have hXH : (probeX M i)ᴴ = probeX M i := pauliMat_hermitian _
    have hX2 : probeX M i * probeX M i = 1 := pauliMat_sq_one _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hXH, sub_mul, mul_sub, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hX2]
    ext a b; simp; ring
  have heq : (probeProjMinus M i).mat =
      ((1 / 4 : ℝ) : ℂ) •
        (((1 : Matrix (QubitVec M) (QubitVec M) ℂ) - probeX M i)ᴴ *
          ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) - probeX M i)) := by
    rw [hsq, smul_smul]
    ext a b
    simp only [probeProjMinus, HermitianMat.mat_smul, HermitianMat.mat_sub, HermitianMat.mat_one,
      Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
    change ((1 / 2 : ℝ) : ℂ) * ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) a b - probeX M i a b) = _
    push_cast; ring
  rw [heq]
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self
    ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) - probeX M i)
  have hsmul : (0 : ℂ) ≤ ((1 / 4 : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 4)
  exact hpsd.smul hsmul

lemma probeZ_apply (M : ℕ) (i : Fin M) (x y : QubitVec M) :
    probeZ M i x y = if x = y then (qubitSign (x i) : ℂ) else 0 := by
  simp only [probeZ, pauliMat_apply, probePauli]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single i]
    · simp only [↓reduceIte, pauli1Mat, qubitSign]
      generalize hb : x i = b; fin_cases b <;> simp [Qubit.Z]
    · intro j _ hji; simp [hji, pauli1Mat]
    · simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ j : Fin M, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, pauli1Mat]
      generalize ha : x j = a at hj ⊢; generalize hb : y j = b at hj ⊢
      fin_cases a <;> fin_cases b <;> simp_all [Qubit.Z]
    · simp [hji, pauli1Mat, hj]

lemma probeZ_mul_probeY_commutator (M : ℕ) (i : Fin M) :
    probeZ M i * probeY M i - probeY M i * probeZ M i =
      ((-2 : ℂ) * Complex.I) • probeX M i := by
  ext x z
  rw [Matrix.sub_apply, probeZ, probeY, probeX, pauliMat_mul_apply, pauliMat_mul_apply,
    Matrix.smul_apply, pauliMat_apply, smul_eq_mul]
  have hZY1 : (Qubit.Z : Matrix Qubit Qubit ℂ) * Qubit.Y = (-Complex.I) • Qubit.X := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hYZ1 : (Qubit.Y : Matrix Qubit Qubit ℂ) * Qubit.Z = Complex.I • Qubit.X := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest1 :
      (∏ j ∈ Finset.univ.erase i, (pauli1Mat (probePauli M i .Z j) * pauli1Mat (probePauli M i .Y j)) (x j) (z j)) =
      (∏ j ∈ Finset.univ.erase i, pauli1Mat (probePauli M i .X j) (x j) (z j)) := by
    refine Finset.prod_congr rfl fun j hj => by simp [probePauli, Finset.ne_of_mem_erase hj, pauli1Mat]
  have hrest2 :
      (∏ j ∈ Finset.univ.erase i, (pauli1Mat (probePauli M i .Y j) * pauli1Mat (probePauli M i .Z j)) (x j) (z j)) =
      (∏ j ∈ Finset.univ.erase i, pauli1Mat (probePauli M i .X j) (x j) (z j)) := by
    refine Finset.prod_congr rfl fun j hj => by simp [probePauli, Finset.ne_of_mem_erase hj, pauli1Mat]
  rw [hrest1, hrest2]
  simp only [probePauli, ↓reduceIte, pauli1Mat, hZY1, hYZ1, Matrix.smul_apply, smul_eq_mul]
  ring

lemma probeZ_comm_probeY_of_ne (M : ℕ) {i j : Fin M} (hji : j ≠ i) :
    probeZ M j * probeY M i = probeY M i * probeZ M j := by
  refine pauliMat_comm_of_symplectic_zero ?_
  unfold pauliSymplectic
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkj : k = j
  · subst hkj; simp [probePauli, hji, pauli1Symplectic, pauli1X, pauli1Z]
  · simp [probePauli, hkj, pauli1Symplectic, pauli1X, pauli1Z]

lemma probeZ_mulVec_ketPlusAll (M : ℕ) (i : Fin M) :
    probeZ M i *ᵥ (ketPlusAll M).vec =
      Complex.I • (probeY M i *ᵥ (ketPlusAll M).vec) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ketPlusAll]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc]
  congr 1
  simp only [probeZ, probeY, pauliMat_apply]
  have hprod : ∀ p : Pauli1,
      ∑ y : QubitVec M, (∏ j : Fin M, pauli1Mat (probePauli M i p j) (x j) (y j)) =
        ∏ j : Fin M, ∑ b : Qubit, pauli1Mat (probePauli M i p j) (x j) b := fun p => by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (j : Fin M) (b : Qubit) => pauli1Mat (probePauli M i p j) (x j) b)).symm
  rw [hprod .Z, hprod .Y, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
  have hrest :
      (∏ j ∈ Finset.univ.erase i, ∑ b : Qubit, pauli1Mat (probePauli M i .Z j) (x j) b) =
      (∏ j ∈ Finset.univ.erase i, ∑ b : Qubit, pauli1Mat (probePauli M i .Y j) (x j) b) := by
    refine Finset.prod_congr rfl fun j hj => by simp [probePauli, Finset.ne_of_mem_erase hj]
  rw [hrest]
  congr 1
  simp only [probePauli, ↓reduceIte, pauli1Mat, Fin.sum_univ_two]
  generalize hb : x i = b; fin_cases b <;> simp [Qubit.Z, Qubit.Y]

/-- Branch Hamiltonian `H_z = F + u ∑_i z_i R_i` on data space `d`. -/
def branchH {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) (z : QubitVec M) :
    HermitianMat d ℂ :=
  F + ∑ i : Fin M, (u * qubitSign (z i)) • R i

/-- Block-diagonal embedding of `B : QubitVec M → Matrix d d ℂ` into `QubitVec M × d`. -/
def blockDiag {M : ℕ} {d : Type}
    (B : QubitVec M → Matrix d d ℂ) : Matrix (QubitVec M × d) (QubitVec M × d) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then B p.1 p.2 q.2 else 0

lemma blockDiag_mul {M : ℕ} {d : Type} [Fintype d]
    (B₁ B₂ : QubitVec M → Matrix d d ℂ) :
    blockDiag B₁ * blockDiag B₂ = blockDiag (fun z => B₁ z * B₂ z) := by
  ext ⟨z₁, x⟩ ⟨z₂, y⟩
  simp only [blockDiag, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z₁]
  · by_cases hz : z₁ = z₂
    · subst hz; simp
    · simp [hz]
  · intro z _ hne
    refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hne]
  · simp

lemma blockDiag_one {M : ℕ} {d : Type} [DecidableEq d] :
    blockDiag (M := M) (fun _ => (1 : Matrix d d ℂ)) = 1 := by
  ext ⟨z₁, x⟩ ⟨z₂, y⟩
  by_cases hz : z₁ = z₂ <;> by_cases hxy : x = y <;> simp [blockDiag, hz, hxy, Matrix.one_apply]

lemma blockDiag_smul {M : ℕ} {d : Type} (c : ℂ) (B : QubitVec M → Matrix d d ℂ) :
    blockDiag (fun z => c • B z) = c • blockDiag B := by
  ext ⟨z₁, x⟩ ⟨z₂, y⟩
  by_cases hz : z₁ = z₂ <;> simp [blockDiag, hz]

lemma blockDiag_conjTranspose {M : ℕ} {d : Type} (B : QubitVec M → Matrix d d ℂ) :
    (blockDiag B)ᴴ = blockDiag (fun z => (B z)ᴴ) := by
  ext ⟨z₁, x⟩ ⟨z₂, y⟩
  by_cases hz : z₁ = z₂
  · subst hz; simp [blockDiag]
  · simp [blockDiag, hz, Ne.symm hz]

/-- Multi-probe weak-measurement Hamiltonian `H = I ⊗ F + u ∑_i Z_i ⊗ R_i` on `QubitVec M × d`. -/
def weakMeasH {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) :
    HermitianMat (QubitVec M × d) ℂ :=
  ⟨blockDiag (fun z => (branchH F R u z).mat), by
    show (blockDiag (fun z => (branchH F R u z).mat))ᴴ = blockDiag (fun z => (branchH F R u z).mat)
    rw [blockDiag_conjTranspose]
    congr 1; funext z; exact (branchH F R u z).H⟩

lemma weakMeasH_eq_sum {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) :
    (weakMeasH F R u).mat =
      (1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ F.mat +
      ∑ i : Fin M, (u : ℂ) • (probeZ M i ⊗ₖ (R i).mat) := by
  ext ⟨z₁, x⟩ ⟨z₂, y⟩
  change blockDiag (fun z => (branchH F R u z).mat) (z₁, x) (z₂, y) = _
  simp only [blockDiag, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, probeZ_apply,
    branchH, HermitianMat.mat_add, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
    Complex.real_smul, smul_eq_mul]
  by_cases hz : z₁ = z₂
  · subst hz
    simp only [↓reduceIte, one_mul, Complex.ofReal_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  · simp [hz]

lemma unitaryEvol_blockDiag {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (H : QubitVec M → HermitianMat d ℂ) (t : ℝ) :
    unitaryEvol ⟨blockDiag (fun z => (H z).mat), by
      show (blockDiag (fun z => (H z).mat))ᴴ = blockDiag (fun z => (H z).mat)
      rw [blockDiag_conjTranspose]
      congr 1; funext z; exact (H z).H⟩ t =
      blockDiag (fun z => unitaryEvol (H z) t) := by
  let Hblk : HermitianMat (QubitVec M × d) ℂ :=
    ⟨blockDiag (fun z => (H z).mat), by
      show (blockDiag (fun z => (H z).mat))ᴴ = blockDiag (fun z => (H z).mat)
      rw [blockDiag_conjTranspose]
      congr 1; funext z; exact (H z).H⟩
  symm
  refine unitaryEvol_unique_of_hasDerivAt Hblk
    (g := fun r => blockDiag (fun z => unitaryEvol (H z) r))
    (by simp [blockDiag_one]) ?_ t
  intro s
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec M × d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec M × d)
  let _ : NormedAlgebra ℝ (Matrix (QubitVec M × d) (QubitVec M × d) ℂ) :=
    NormedAlgebra.restrictScalars ℝ ℂ _
  refine hasDerivAt_pi.mpr fun ⟨z₁, x⟩ => hasDerivAt_pi.mpr fun ⟨z₂, y⟩ => ?_
  have hmul : ((-Complex.I) • Hblk.mat) * blockDiag (fun z => unitaryEvol (H z) s) =
      blockDiag (fun z => ((-Complex.I) • (H z).mat) * unitaryEvol (H z) s) := by
    change ((-Complex.I) • blockDiag (fun z => (H z).mat)) * blockDiag (fun z => unitaryEvol (H z) s) = _
    simp only [← blockDiag_smul, blockDiag_mul]
  by_cases hz : z₁ = z₂
  · subst hz
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
    let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
    have h1 := hasDerivAt_unitaryEvol (H z₁) s
    let eval_xy : Matrix d d ℂ →L[ℝ] ℂ :=
      ({ toFun := fun A => A x y
         map_add' := fun _ _ => rfl
         map_smul' := fun r A => by simp [Complex.real_smul] } :
        Matrix d d ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
    have hd := eval_xy.hasFDerivAt.comp_hasDerivAt s h1
    have hfun : (fun r => blockDiag (fun z => unitaryEvol (H z) r) (z₁, x) (z₁, y)) =
        (eval_xy ∘ fun r => unitaryEvol (H z₁) r) := by
      funext r
      change blockDiag (fun z => unitaryEvol (H z) r) (z₁, x) (z₁, y) = unitaryEvol (H z₁) r x y
      simp [blockDiag]
    rw [hfun, hmul]
    refine hd.congr_deriv ?_
    change ((-Complex.I) • (H z₁).mat * unitaryEvol (H z₁) s) x y =
      blockDiag (fun z => (-Complex.I) • (H z).mat * unitaryEvol (H z) s) (z₁, x) (z₁, y)
    simp [blockDiag]
  · have hfun : (fun r => blockDiag (fun z => unitaryEvol (H z) r) (z₁, x) (z₂, y)) = fun _ => 0 := by
      funext r; simp [blockDiag, hz]
    rw [hfun, hmul]
    simp only [blockDiag, Matrix.of_apply, hz, ↓reduceIte]
    exact hasDerivAt_const s 0

/-- Joint probe-data state `ρ_t = U(t) (|+⟩⟨+|^{⊗ M} ⊗ ω) U(t)†` at time `t`. -/
def weakMeasState {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (t : ℝ) : MState (QubitVec M × d) :=
  mstateConj (unitaryEvol (weakMeasH F R u) t)
    (unitaryEvol_unitary (weakMeasH F R u) t)
    ((MState.pure (ketPlusAll M)) ⊗ᴹ ω)

/-- Reduced data state `ω_t = Tr_probe(ρ_t)` at time `t`. -/
def reducedDataState {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (t : ℝ) : MState d :=
  (weakMeasState F R u ω t).traceLeft

/-- Exact block-diagonal formula for `ω_t`: uniform average over `z ∈ {±1}^M` of `U_z(t) ω U_z(t)†`. -/
theorem reducedDataState_eq_avg {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (t : ℝ) :
    (reducedDataState F R u ω t).m =
      (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) •
        ∑ z : QubitVec M,
          unitaryEvol (branchH F R u z) t * ω.m * (unitaryEvol (branchH F R u z) t)ᴴ := by
  have hU : unitaryEvol (weakMeasH F R u) t =
      blockDiag (fun z => unitaryEvol (branchH F R u z) t) :=
    unitaryEvol_blockDiag (branchH F R u) t
  have hplus : ∀ z : QubitVec M, (MState.pure (ketPlusAll M)).m z z = ((1 : ℝ) / (2 ^ M : ℝ) : ℂ) := by
    intro z
    change (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) * starRingEnd ℂ (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) =
      ((1 : ℝ) / (2 ^ M : ℝ) : ℂ)
    rw [Complex.conj_ofReal]
    norm_cast
    rw [← mul_pow, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow, one_div]
    push_cast; rfl
  ext x y
  change ∑ z : QubitVec M, (weakMeasState F R u ω t).m (z, x) (z, y) = _
  simp only [weakMeasState, mstateConj_m, hU, blockDiag_conjTranspose, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
  · simp only [blockDiag, Matrix.of_apply, ↓reduceIte]
    have hinner : ∀ k : d,
        (∑ p : QubitVec M × d,
          (if z = p.1 then unitaryEvol (branchH F R u z) t x p.2 else 0) *
            ((MState.pure (ketPlusAll M)) ⊗ᴹ ω).m p (z, k)) =
        (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) *
          ∑ j : d, unitaryEvol (branchH F R u z) t x j * ω.m j k := by
      intro k
      rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
      · simp only [↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hprod : ((MState.pure (ketPlusAll M)) ⊗ᴹ ω).m (z, j) (z, k) =
            (MState.pure (ketPlusAll M)).m z z * ω.m j k := rfl
        rw [hprod, hplus z]
        ring
      · intro z' _ hz'
        refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hz']
      · simp
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun k _ => by ring
  · intro z' _ hz'
    refine Finset.sum_eq_zero fun k _ => by simp [blockDiag, hz']
  · simp

lemma continuous_reducedDataState_entry {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (x y : d) :
    Continuous (fun t : ℝ => (reducedDataState F R u ω t).m x y) := by
  have hcont_evol : ∀ z : QubitVec M, Continuous (fun t : ℝ => unitaryEvol (branchH F R u z) t) :=
    fun z => continuous_unitaryEvol (branchH F R u z)
  have hfun : (fun t : ℝ => (reducedDataState F R u ω t).m x y) =
      fun t => (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) *
        ∑ z : QubitVec M, ∑ k : d, ∑ j : d,
          unitaryEvol (branchH F R u z) t x j * ω.m j k *
            star (unitaryEvol (branchH F R u z) t y k) := by
    funext t
    rw [reducedDataState_eq_avg]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, Finset.sum_mul]
  rw [hfun]
  refine continuous_const.mul (continuous_finsetSum _ fun z _ =>
    continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ => ?_)
  have hc1 : Continuous (fun t => unitaryEvol (branchH F R u z) t x j) :=
    (continuous_apply j).comp ((continuous_apply x).comp (hcont_evol z))
  have hc2 : Continuous (fun t => star (unitaryEvol (branchH F R u z) t y k)) :=
    continuous_star.comp ((continuous_apply k).comp ((continuous_apply y).comp (hcont_evol z)))
  exact (hc1.mul continuous_const).mul hc2

/-- Time-averaged replay state `σ = ∫_0^1 ω_t dt` as a genuine `MState d`. -/
def replayState {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) : MState d where
  M := ⟨Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).M.mat x y, by
    show (Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).M.mat x y)ᴴ =
      Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).M.mat x y
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    have hconj : star (∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m y x) =
        ∫ t in (0 : ℝ)..1, star ((reducedDataState F R u ω t).m y x) := by
      simpa [Complex.star_def] using
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
          ((continuous_reducedDataState_entry F R u ω y x).intervalIntegrable 0 1)).symm
    change star (∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m y x) =
      ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m x y
    rw [hconj]
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact congrFun₂ (reducedDataState F R u ω t).M.H x y⟩
  nonneg := by
    refine HermitianMat.zero_le_iff.mpr (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩)
    · show (Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).M.mat x y)ᴴ =
        Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).M.mat x y
      ext x y
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      have hconj : star (∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m y x) =
          ∫ t in (0 : ℝ)..1, star ((reducedDataState F R u ω t).m y x) := by
        simpa [Complex.star_def] using
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
            ((continuous_reducedDataState_entry F R u ω y x).intervalIntegrable 0 1)).symm
      change star (∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m y x) =
        ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m x y
      rw [hconj]
      refine intervalIntegral.integral_congr fun t _ => ?_
      exact congrFun₂ (reducedDataState F R u ω t).M.H x y
    · intro v
      have hquad : star v ⬝ᵥ
          ((Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m x y) *ᵥ v) =
          ∫ t in (0 : ℝ)..1, star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
        have hint : ∀ x y : d, IntervalIntegrable
            (fun t => star (v x) * ((reducedDataState F R u ω t).m x y * v y)) volume 0 1 :=
          fun x y => ((continuous_const.mul ((continuous_reducedDataState_entry F R u ω x y).mul
            continuous_const)).intervalIntegrable 0 1)
        calc ∑ x : d, star (v x) * ∑ y : d, (∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m x y) * v y
            = ∑ x : d, ∑ y : d, ∫ t in (0 : ℝ)..1,
                star (v x) * ((reducedDataState F R u ω t).m x y * v y) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
          _ = ∫ t in (0 : ℝ)..1, ∑ x : d, ∑ y : d,
                star (v x) * ((reducedDataState F R u ω t).m x y * v y) := by
              rw [intervalIntegral.integral_finsetSum]
              · refine Finset.sum_congr rfl fun x _ =>
                  (intervalIntegral.integral_finsetSum (fun y _ => hint x y)).symm
              · intro x _
                exact (continuous_finsetSum _ fun y _ =>
                  continuous_const.mul ((continuous_reducedDataState_entry F R u ω x y).mul
                    continuous_const)).intervalIntegrable 0 1
          _ = ∫ t in (0 : ℝ)..1, ∑ x : d, star (v x) * ∑ y : d, (reducedDataState F R u ω t).m x y * v y := by
              refine intervalIntegral.integral_congr fun t _ => ?_
              refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
      change 0 ≤ star v ⬝ᵥ
        ((Matrix.of fun x y => ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m x y) *ᵥ v)
      rw [hquad]
      have hre_int : IntervalIntegrable
          (fun t => star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v)) volume 0 1 := by
        refine Continuous.intervalIntegrable ?_ 0 1
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
          continuous_const.mul ((continuous_reducedDataState_entry F R u ω x y).mul continuous_const)
      rw [Complex.nonneg_iff]
      constructor
      · have hre := Complex.reCLM.intervalIntegral_comp_comm hre_int
        change 0 ≤ Complex.reCLM (∫ t in (0 : ℝ)..1, star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v))
        rw [← hre]
        exact intervalIntegral.integral_nonneg zero_le_one fun t _ =>
          (Complex.nonneg_iff.mp
            ((HermitianMat.zero_le_iff.mp (reducedDataState F R u ω t).nonneg).dotProduct_mulVec_nonneg v)).1
      · have him := Complex.imCLM.intervalIntegral_comp_comm hre_int
        change 0 = Complex.imCLM (∫ t in (0 : ℝ)..1, star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v))
        rw [← him]
        symm
        have hzero : ∀ t ∈ uIcc (0 : ℝ) 1,
            Complex.imCLM (star v ⬝ᵥ ((reducedDataState F R u ω t).m *ᵥ v)) = 0 := fun t _ =>
          ((Complex.nonneg_iff.mp
            ((HermitianMat.zero_le_iff.mp (reducedDataState F R u ω t).nonneg).dotProduct_mulVec_nonneg v)).2).symm
        rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  tr := by
    change RCLike.re (∑ x : d, ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m x x) = 1
    have hint : ∀ x : d, IntervalIntegrable
        (fun t => (reducedDataState F R u ω t).m x x) volume 0 1 :=
      fun x => (continuous_reducedDataState_entry F R u ω x x).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_finsetSum (fun x _ => hint x)]
    have htr1 : ∀ t ∈ uIcc (0 : ℝ) 1,
        (∑ x : d, (reducedDataState F R u ω t).m x x) = (1 : ℂ) := by
      intro t _
      have heq : ((reducedDataState F R u ω t).M.trace : ℂ) = (reducedDataState F R u ω t).m.trace := by
        simp
      change (reducedDataState F R u ω t).m.trace = 1
      rw [← heq, (reducedDataState F R u ω t).tr]
      simp
    rw [intervalIntegral.integral_congr htr1]
    simp

lemma replayState_exp_val {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (A : HermitianMat d ℂ) :
    (replayState F R u ω).exp_val A =
      ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).exp_val A := by
  change RCLike.re ((replayState F R u ω).m * A.mat).trace = _
  have htr : ((replayState F R u ω).m * A.mat).trace =
      ∫ t in (0 : ℝ)..1, ((reducedDataState F R u ω t).m * A.mat).trace := by
    change (∑ x : d, ∑ y : d, (∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m x y) * A.mat y x) =
      ∫ t in (0 : ℝ)..1, ∑ x : d, ∑ y : d, (reducedDataState F R u ω t).m x y * A.mat y x
    have hint : ∀ x y : d, IntervalIntegrable
        (fun t => (reducedDataState F R u ω t).m x y * A.mat y x) volume 0 1 :=
      fun x y => ((continuous_reducedDataState_entry F R u ω x y).mul continuous_const).intervalIntegrable 0 1
    calc ∑ x : d, ∑ y : d, (∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m x y) * A.mat y x
        = ∑ x : d, ∑ y : d, ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m x y * A.mat y x := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← intervalIntegral.integral_mul_const]
      _ = ∫ t in (0 : ℝ)..1, ∑ x : d, ∑ y : d, (reducedDataState F R u ω t).m x y * A.mat y x := by
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun x _ =>
              (intervalIntegral.integral_finsetSum (fun y _ => hint x y)).symm
          · intro x _
            exact (continuous_finsetSum _ fun y _ =>
              (continuous_reducedDataState_entry F R u ω x y).mul continuous_const).intervalIntegrable 0 1
  rw [htr]
  have hint_tr : IntervalIntegrable
      (fun t => ((reducedDataState F R u ω t).m * A.mat).trace) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      (continuous_reducedDataState_entry F R u ω x y).mul continuous_const
  exact (Complex.reCLM.intervalIntegral_comp_comm hint_tr).symm

lemma replayState_exp_val_spectral {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) {p : d → ℝ} {φ : d → Ket d}
    (hω_decomp : ω.m = ∑ k : d, (p k : ℂ) • (MState.pure (φ k)).m)
    (B : HermitianMat d ℂ) :
    (replayState F R u ω).exp_val B =
      ∑ k : d, p k * (replayState F R u (MState.pure (φ k))).exp_val B := by
  rw [replayState_exp_val]
  simp_rw [replayState_exp_val]
  have hred_lin : ∀ s : ℝ, (reducedDataState F R u ω s).exp_val B =
      ∑ k : d, p k * (reducedDataState F R u (MState.pure (φ k)) s).exp_val B := by
    intro s
    have hmat : (reducedDataState F R u ω s).m =
        ∑ k : d, (p k : ℂ) • (reducedDataState F R u (MState.pure (φ k)) s).m := by
      rw [reducedDataState_eq_avg]
      simp_rw [reducedDataState_eq_avg]
      ext x y
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hconj : (unitaryEvol (branchH F R u z) s * ω.m * (unitaryEvol (branchH F R u z) s)ᴴ) x y =
          ∑ k : d, (p k : ℂ) * (unitaryEvol (branchH F R u z) s * (MState.pure (φ k)).m *
            (unitaryEvol (branchH F R u z) s)ᴴ) x y := by
        rw [hω_decomp, Matrix.mul_sum, Finset.sum_mul, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      rw [hconj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    change Complex.re ((reducedDataState F R u ω s).m * B.mat).trace = _
    rw [hmat, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  have hint_k : ∀ k : d, IntervalIntegrable
      (fun s => p k * (reducedDataState F R u (MState.pure (φ k)) s).exp_val B) volume 0 1 := by
    intro k
    refine Continuous.intervalIntegrable ?_ 0 1
    refine continuous_const.mul (Complex.continuous_re.comp ?_)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      (continuous_reducedDataState_entry F R u (MState.pure (φ k)) x y).mul continuous_const
  calc ∫ s in (0 : ℝ)..1, (reducedDataState F R u ω s).exp_val B
      = ∫ s in (0 : ℝ)..1, ∑ k : d, p k * (reducedDataState F R u (MState.pure (φ k)) s).exp_val B :=
        intervalIntegral.integral_congr fun s _ => hred_lin s
    _ = ∑ k : d, ∫ s in (0 : ℝ)..1, p k * (reducedDataState F R u (MState.pure (φ k)) s).exp_val B :=
        intervalIntegral.integral_finsetSum fun k _ => hint_k k
    _ = ∑ k : d, p k * ∫ s in (0 : ℝ)..1, (reducedDataState F R u (MState.pure (φ k)) s).exp_val B := by
        refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _

/-- **Classical randomized replay identity (`lem:conservation`):**
    `σ = ∫_0^1 (1 / 2^M) ∑_{z ∈ {±1}^M} U_z(t) ω U_z(t)† dt`. -/
theorem replayState_classical_identity {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (x y : d) :
    (replayState F R u ω).m x y =
      ∫ t in (0 : ℝ)..1,
        (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) *
          ∑ z : QubitVec M,
            (unitaryEvol (branchH F R u z) t * ω.m * (unitaryEvol (branchH F R u z) t)ᴴ) x y := by
  change ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m x y = _
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [reducedDataState_eq_avg]
  simp [Matrix.smul_apply, Matrix.sum_apply]

/-- Frame invariance: shifting `R_i ↦ R_i - c_i I` leaves `ω_t` (and hence `σ`) unchanged. -/
lemma reducedDataState_shift_eq {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (c : Fin M → ℝ) (ω : MState d) (t : ℝ) :
    reducedDataState F (fun i => R i - c i • (1 : HermitianMat d ℂ)) u ω t =
      reducedDataState F R u ω t := by
  apply MState.ext_m
  rw [reducedDataState_eq_avg, reducedDataState_eq_avg]
  refine congrArg ((((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) • ·) (Finset.sum_congr rfl fun z _ => ?_)
  set α : ℝ := ∑ i : Fin M, (u * qubitSign (z i)) * c i
  have hshift : branchH F (fun i => R i - c i • (1 : HermitianMat d ℂ)) u z =
      branchH F R u z + (-α) • (1 : HermitianMat d ℂ) := by
    unfold branchH
    ext x y
    simp only [HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_finset_sum,
      HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.add_apply, Matrix.sub_apply,
      Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, α, Complex.ofReal_neg,
      Complex.ofReal_sum, Complex.ofReal_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul]
    rw [← sub_eq_add_neg, ← add_sub_assoc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcomm : (branchH F R u z).mat * ((-α) • (1 : HermitianMat d ℂ)).mat =
      ((-α) • (1 : HermitianMat d ℂ)).mat * (branchH F R u z).mat := by
    simp [HermitianMat.mat_smul]
  rw [hshift, unitaryEvol_add_of_commute _ _ hcomm, unitaryEvol_smul_one]
  set θ : ℝ := t * (-α)
  have hphase : Complex.exp (-Complex.I * (θ : ℂ)) * star (Complex.exp (-Complex.I * (θ : ℂ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [← Complex.exp_add]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.conjTranspose_smul,
    smul_smul, mul_comm (star _), hphase, one_smul]

lemma replayState_shift_eq {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (c : Fin M → ℝ) (ω : MState d) :
    replayState F (fun i => R i - c i • (1 : HermitianMat d ℂ)) u ω =
      replayState F R u ω := by
  apply MState.ext_m
  ext x y
  change ∫ t in (0 : ℝ)..1, (reducedDataState F (fun i => R i - c i • 1) u ω t).m x y =
    ∫ t in (0 : ℝ)..1, (reducedDataState F R u ω t).m x y
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [reducedDataState_shift_eq]

/-- Trace of `ρ_t * (I ⊗ A)` equals `ω_t.exp_val A`. -/
lemma weakMeasState_exp_val_data {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (t : ℝ) (A : HermitianMat d ℂ) :
    (weakMeasState F R u ω t).exp_val ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ A) =
      (reducedDataState F R u ω t).exp_val A := by
  change RCLike.re ((weakMeasState F R u ω t).m * ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ A.mat)).trace =
    RCLike.re ((reducedDataState F R u ω t).m * A.mat).trace
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  change ∑ z : QubitVec M, ∑ x : d, ∑ z' : QubitVec M, ∑ y : d,
      (weakMeasState F R u ω t).m (z, x) (z', y) * ((if z' = z then (1 : ℂ) else 0) * A.mat y x) =
    ∑ x : d, ∑ y : d, (∑ z : QubitVec M, (weakMeasState F R u ω t).m (z, x) (z, y)) * A.mat y x
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro z' _ hz'; refine Finset.sum_eq_zero fun y _ => by simp [hz']
  · simp

/-- Exact Heisenberg derivative of `Y_i ⊗ I` under `weakMeasH F R u`:
    `i [H, Y_i(s)] = 2 u * heis H s (X_i ⊗ R_i)`. -/
lemma weakMeasH_comm_probeY {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) (i : Fin M) :
    Complex.I • ((weakMeasH F R u).mat * (probeY M i ⊗ₖ (1 : Matrix d d ℂ)) -
      (probeY M i ⊗ₖ (1 : Matrix d d ℂ)) * (weakMeasH F R u).mat) =
      ((2 * u : ℝ) : ℂ) • (probeX M i ⊗ₖ (R i).mat) := by
  rw [weakMeasH_eq_sum]
  simp only [Matrix.add_mul, Matrix.mul_add, Finset.sum_mul, Finset.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hF : (probeY M i ⊗ₖ F.mat) - (probeY M i ⊗ₖ F.mat) = 0 := sub_self _
  have hsum :
      (∑ j : Fin M, (u : ℂ) • ((probeZ M j * probeY M i) ⊗ₖ (R j).mat)) -
      (∑ j : Fin M, (u : ℂ) • ((probeY M i * probeZ M j) ⊗ₖ (R j).mat)) =
      (u : ℂ) • ((probeZ M i * probeY M i - probeY M i * probeZ M i) ⊗ₖ (R i).mat) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [← smul_sub]
      congr 1
      ext ⟨z₁, x⟩ ⟨z₂, y⟩
      simp [Matrix.sub_apply, Matrix.kroneckerMap_apply]; ring
    · intro j _ hji
      rw [probeZ_comm_probeY_of_ne M hji, sub_self]
    · simp
  calc Complex.I • ((probeY M i ⊗ₖ F.mat + ∑ j : Fin M, (u : ℂ) • ((probeZ M j * probeY M i) ⊗ₖ (R j).mat)) -
          (probeY M i ⊗ₖ F.mat + ∑ j : Fin M, (u : ℂ) • ((probeY M i * probeZ M j) ⊗ₖ (R j).mat)))
      = Complex.I • ((∑ j : Fin M, (u : ℂ) • ((probeZ M j * probeY M i) ⊗ₖ (R j).mat)) -
          (∑ j : Fin M, (u : ℂ) • ((probeY M i * probeZ M j) ⊗ₖ (R j).mat))) := by
        congr 1; abel
    _ = Complex.I • ((u : ℂ) • ((probeZ M i * probeY M i - probeY M i * probeZ M i) ⊗ₖ (R i).mat)) := by
        rw [hsum]
    _ = ((2 * u : ℝ) : ℂ) • (probeX M i ⊗ₖ (R i).mat) := by
        rw [probeZ_mul_probeY_commutator, Matrix.smul_kronecker, smul_smul, smul_smul]
        congr 1
        push_cast
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (-2 * (u : ℂ)) * hI2

/-- Flip probability `p_-(t) = Tr(ρ_t (|-⟩⟨-|_i ⊗ I))` on probe `i` at time `t`. -/
def flipProb {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (i : Fin M) (t : ℝ) : ℝ :=
  (weakMeasState F R u ω t).exp_val (probeProjMinus M i ⊗ₖ (1 : HermitianMat d ℂ))

/-- **Frame flip bound (`eq:frame-flip`):**
    For `0 ≤ t ≤ 1`, `p_-(t) ≤ u^2 * t * Tr(σ R_i^2)` (applied in shifted frame `R_i - c_i I`
    this bounds `p_-(t)` by `u^2 * t * Tr(σ (R_i - c_i I)^2)`). -/
theorem frame_flip_bound {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) {u : ℝ} (hu : 0 ≤ u)
    (ω : MState d) (i : Fin M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    flipProb F R u ω i t ≤ u ^ 2 * t * (replayState F R u ω).exp_val (R i ^ 2) := by
  -- First prove for any pure data state `φ : Ket d`, then sum via spectral decomposition of `ω`.
  have hpure : ∀ (φ : Ket d),
      flipProb F R u (MState.pure φ) i t ≤
        u ^ 2 * t * (replayState F R u (MState.pure φ)).exp_val (R i ^ 2) := by
    intro φ
    let H := weakMeasH F R u
    let ψ : EuclideanSpace ℂ (QubitVec M × d) := WithLp.toLp 2 (ketPlusAll M ⊗ᵠ φ).vec
    let calYi : Matrix (QubitVec M × d) (QubitVec M × d) ℂ :=
      (probeY M i + Complex.I • probeZ M i) ⊗ₖ (1 : Matrix d d ℂ)
    -- `calYi *ᵥ ψ = 0`
    have hcalY0 : calYi *ᵥ ψ.ofLp = 0 := by
      ext ⟨z, x⟩
      have hvec : ∀ a : QubitVec M, ∀ b : d,
          ψ.ofLp (a, b) = (ketPlusAll M).vec a * φ.vec b := fun _ _ => rfl
      simp only [calYi, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hvec,
        Pi.zero_apply]
      have hinner : ∀ a : QubitVec M,
          ∑ b : d, ((probeY M i z a + Complex.I * probeZ M i z a) * (if x = b then 1 else 0)) *
              ((ketPlusAll M).vec a * φ.vec b) =
            (probeY M i z a + Complex.I * probeZ M i z a) * (ketPlusAll M).vec a * φ.vec x := by
        intro a
        rw [Finset.sum_eq_single x]
        · simp [mul_assoc]
        · intro b _ hbx; simp [Ne.symm hbx]
        · simp
      simp_rw [hinner, ← Finset.sum_mul]
      have h0 : ∑ a : QubitVec M, (probeY M i z a + Complex.I * probeZ M i z a) * (ketPlusAll M).vec a = 0 := by
        have hZ := congrFun (probeZ_mulVec_ketPlusAll M i) z
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hZ
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hZ]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (∑ a : QubitVec M, probeY M i z a * (ketPlusAll M).vec a) * hI2
      rw [h0, zero_mul]
    -- `calYi† * calYi = 4 • (probeProjMinus M i ⊗ 1)`
    have hcalY_sq : calYiᴴ * calYi = (4 : ℂ) • ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ)) := by
      have hYH : (probeY M i)ᴴ = probeY M i := pauliMat_hermitian _
      have hZH : (probeZ M i)ᴴ = probeZ M i := pauliMat_hermitian _
      have hY2 : probeY M i * probeY M i = 1 := pauliMat_sq_one _
      have hZ2 : probeZ M i * probeZ M i = 1 := pauliMat_sq_one _
      have hcomm := probeZ_mul_probeY_commutator M i
      have hYZ_sub : probeY M i * probeZ M i - probeZ M i * probeY M i =
          (2 * Complex.I) • probeX M i := by
        have := congrArg Neg.neg hcomm
        simpa [neg_sub, neg_smul, mul_assoc] using this
      have hcal1 : (probeY M i + Complex.I • probeZ M i)ᴴ * (probeY M i + Complex.I • probeZ M i) =
          (2 : ℂ) • ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) - probeX M i) := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hYH, hZH, Complex.star_def,
          Complex.conj_I, neg_smul, add_mul, mul_add, mul_add, hY2, Matrix.mul_smul,
          Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.smul_mul,
          hZ2]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have hterm : Complex.I • -((Complex.I • (1 : Matrix (QubitVec M) (QubitVec M) ℂ))) = 1 := by
          rw [smul_neg, smul_smul, hI2]; simp
        rw [hterm]
        have hmid : Complex.I • (probeY M i * probeZ M i) + -(Complex.I • (probeZ M i * probeY M i)) =
            ((-2 : ℂ)) • probeX M i := by
          rw [← sub_eq_add_neg, ← smul_sub, hYZ_sub, smul_smul]
          congr 1; linear_combination 2 * hI2
        calc (1 : Matrix (QubitVec M) (QubitVec M) ℂ) + Complex.I • (probeY M i * probeZ M i) +
              (-(Complex.I • (probeZ M i * probeY M i)) + 1)
            = (1 + 1) + (Complex.I • (probeY M i * probeZ M i) +
                -(Complex.I • (probeZ M i * probeY M i))) := by abel
          _ = (2 : ℂ) • 1 + ((-2 : ℂ)) • probeX M i := by
              rw [hmid]; ext a b; simp [two_smul]
          _ = (2 : ℂ) • (1 - probeX M i) := by ext a b; simp; ring
      simp only [calYi, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hcal1, Matrix.smul_kronecker]
      ext ⟨a, x⟩ ⟨b, y⟩
      simp [probeProjMinus, probeX, Complex.real_smul]
      ring
    -- `flipProb = (1/4) ‖heis H t calYi *ᵥ ψ‖^2`
    have hflip_norm :
        flipProb F R u (MState.pure φ) i t =
          (1 / 4 : ℝ) * ‖WithLp.toLp 2 ((heis H t calYi) *ᵥ ψ.ofLp)‖ ^ 2 := by
      have h1 : flipProb F R u (MState.pure φ) i t =
          RCLike.re (((MState.pure (ketPlusAll M ⊗ᵠ φ)).m *
            heis H t ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ))).trace) := by
        unfold flipProb weakMeasState
        rw [← MState.pure_prod_pure, mstateConj_exp_val]
        rfl
      rw [h1, trace_pure_mul]
      have hheis_sq : (heis H t calYi)ᴴ * heis H t calYi =
          (4 : ℂ) • heis H t ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ)) := by
        unfold heis
        have hu : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 :=
          (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H t)
        calc ((unitaryEvol H t)ᴴ * calYi * unitaryEvol H t)ᴴ *
              ((unitaryEvol H t)ᴴ * calYi * unitaryEvol H t)
            = (unitaryEvol H t)ᴴ * calYiᴴ * (unitaryEvol H t * (unitaryEvol H t)ᴴ) *
              calYi * unitaryEvol H t := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = (unitaryEvol H t)ᴴ * (calYiᴴ * calYi) * unitaryEvol H t := by
              rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (4 : ℂ) • ((unitaryEvol H t)ᴴ * ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ)) *
                unitaryEvol H t) := by
              rw [hcalY_sq, Matrix.mul_smul, Matrix.smul_mul]
      have hv := vecExpVal_conjTranspose_mul_self ψ (heis H t calYi)
      rw [hheis_sq, vecExpVal_smul] at hv
      have hre := congrArg Complex.re hv
      simp only [Complex.ofReal_re] at hre
      have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
      rw [h4, Complex.re_ofReal_mul] at hre
      change (vecExpVal ψ (heis H t ((probeProjMinus M i).mat ⊗ₖ 1))).re = _
      linarith
    -- Derivative of `s ↦ (heis H s calYi) *ᵥ ψ` is `2 u * heis H s (X_i ⊗ R_i) *ᵥ ψ`!
    -- Because `Z_i ⊗ 1` commutes with `H`, `heis H s (Z_i ⊗ 1) = Z_i ⊗ 1` (constant!).
    have hZ_comm_H : H.mat * (probeZ M i ⊗ₖ (1 : Matrix d d ℂ)) =
        (probeZ M i ⊗ₖ (1 : Matrix d d ℂ)) * H.mat := by
      ext ⟨z₁, x⟩ ⟨z₂, y⟩
      simp only [H, weakMeasH, blockDiag, Matrix.mul_apply,
        Matrix.kroneckerMap_apply, probeZ_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single z₁, Finset.sum_eq_single z₂]
      · by_cases hz : z₁ = z₂
        · subst hz
          rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro k _ hkx; simp [Ne.symm hkx]
          · simp
          · intro k _ hky; simp [hky]
          · simp
        · simp [hz]
      · intro z' _ hz'; refine Finset.sum_eq_zero fun k _ => by simp [hz']
      · simp
      · intro z' _ hz'; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hz']
      · simp
    let v_fun : ℝ → EuclideanSpace ℂ (QubitVec M × d) :=
      fun s => WithLp.toLp 2 ((heis H s calYi) *ᵥ ψ.ofLp)
    let v'_fun : ℝ → EuclideanSpace ℂ (QubitVec M × d) :=
      fun s => WithLp.toLp 2 ((((2 * u : ℝ) : ℂ) • heis H s (probeX M i ⊗ₖ (R i).mat)) *ᵥ ψ.ofLp)
    have hv_deriv : ∀ s : ℝ, HasDerivAt v_fun (v'_fun s) s := by
      intro s
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec M × d)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec M × d)
      let _ : NormedAlgebra ℝ (Matrix (QubitVec M × d) (QubitVec M × d) ℂ) :=
        NormedAlgebra.restrictScalars ℝ ℂ _
      let applyΨ_lin : Matrix (QubitVec M × d) (QubitVec M × d) ℂ →ₗ[ℝ]
          EuclideanSpace ℂ (QubitVec M × d) :=
        { toFun := fun M => WithLp.toLp 2 (M *ᵥ ψ.ofLp)
          map_add' := fun M₁ M₂ => by ext p; simp [Matrix.add_mulVec]
          map_smul' := fun r M => by ext p; simp [Matrix.smul_mulVec, Complex.real_smul] }
      let applyΨ : Matrix (QubitVec M × d) (QubitVec M × d) ℂ →L[ℝ]
          EuclideanSpace ℂ (QubitVec M × d) := applyΨ_lin.toContinuousLinearMap
      have hhd := heis_deriv H s calYi
      have hcomm_calY : Complex.I • (H.mat * heis H s calYi - heis H s calYi * H.mat) =
          ((2 * u : ℝ) : ℂ) • heis H s (probeX M i ⊗ₖ (R i).mat) := by
        rw [heis_comm_H]
        have hcal_comm : Complex.I • (H.mat * calYi - calYi * H.mat) =
            ((2 * u : ℝ) : ℂ) • (probeX M i ⊗ₖ (R i).mat) := by
          have hcal_split : calYi =
              (probeY M i ⊗ₖ (1 : Matrix d d ℂ)) + Complex.I • (probeZ M i ⊗ₖ (1 : Matrix d d ℂ)) := by
            simp [calYi, Matrix.add_kronecker, Matrix.smul_kronecker]
          have hdiff : H.mat * calYi - calYi * H.mat =
              H.mat * (probeY M i ⊗ₖ (1 : Matrix d d ℂ)) - (probeY M i ⊗ₖ (1 : Matrix d d ℂ)) * H.mat := by
            rw [hcal_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hZ_comm_H]
            abel
          rw [hdiff]
          exact weakMeasH_comm_probeY F R u i
        rw [hcal_comm]
        unfold heis
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [hcomm_calY] at hhd
      exact applyΨ.hasFDerivAt.comp_hasDerivAt s hhd
    have hv'_norm : ∀ s : ℝ,
        ‖v'_fun s‖ = 2 * u * Real.sqrt ((reducedDataState F R u (MState.pure φ) s).exp_val (R i ^ 2)) := by
      intro s
      have hsq : ‖v'_fun s‖ ^ 2 =
          (2 * u) ^ 2 * (reducedDataState F R u (MState.pure φ) s).exp_val (R i ^ 2) := by
        have hv1 := vecExpVal_conjTranspose_mul_self ψ
          (((2 * u : ℝ) : ℂ) • heis H s (probeX M i ⊗ₖ (R i).mat))
        have hX2 : probeX M i * probeX M i = 1 := pauliMat_sq_one _
        have hXH : (probeX M i)ᴴ = probeX M i := pauliMat_hermitian _
        have hheis_sq :
            ((((2 * u : ℝ) : ℂ) • heis H s (probeX M i ⊗ₖ (R i).mat))ᴴ *
              (((2 * u : ℝ) : ℂ) • heis H s (probeX M i ⊗ₖ (R i).mat))) =
            (((2 * u) ^ 2 : ℝ) : ℂ) • heis H s ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ (R i ^ 2).mat) := by
          have hu : unitaryEvol H s * (unitaryEvol H s)ᴴ = 1 :=
            (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H s)
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Complex.star_def, Complex.conj_ofReal]
          congr 1
          · push_cast; ring
          · unfold heis
            calc ((unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (R i).mat) * unitaryEvol H s)ᴴ *
                  ((unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (R i).mat) * unitaryEvol H s)
                = (unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (R i).mat)ᴴ *
                  (unitaryEvol H s * (unitaryEvol H s)ᴴ) *
                  (probeX M i ⊗ₖ (R i).mat) * unitaryEvol H s := by
                  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
              _ = (unitaryEvol H s)ᴴ * ((probeX M i ⊗ₖ (R i).mat)ᴴ * (probeX M i ⊗ₖ (R i).mat)) *
                    unitaryEvol H s := by
                  rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = (unitaryEvol H s)ᴴ * ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ (R i ^ 2).mat) * unitaryEvol H s := by
                  rw [Matrix.conjTranspose_kronecker, hXH, (R i).H, ← Matrix.mul_kronecker_mul,
                    hX2, HermitianMat.mat_pow, sq]
        rw [hheis_sq, vecExpVal_smul] at hv1
        have hre := congrArg Complex.re hv1
        simp only [Complex.re_ofReal_mul, Complex.ofReal_re] at hre
        have hexp : (vecExpVal ψ (heis H s ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ (R i ^ 2).mat))).re =
            (reducedDataState F R u (MState.pure φ) s).exp_val (R i ^ 2) := by
          rw [← weakMeasState_exp_val_data]
          unfold weakMeasState
          rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]
          rfl
        rw [hexp] at hre
        exact hre.symm
      have hnn : 0 ≤ (reducedDataState F R u (MState.pure φ) s).exp_val (R i ^ 2) := by
        refine MState.exp_val_nonneg _ ?_
        rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
        nth_rw 1 [← (R i).H]
        exact Matrix.posSemidef_conjTranspose_mul_self _
      have hrhs_nn : 0 ≤ 2 * u * Real.sqrt ((reducedDataState F R u (MState.pure φ) s).exp_val (R i ^ 2)) :=
        mul_nonneg (mul_nonneg (by norm_num) hu) (Real.sqrt_nonneg _)
      have hsq2 : ‖v'_fun s‖ ^ 2 =
          (2 * u * Real.sqrt ((reducedDataState F R u (MState.pure φ) s).exp_val (R i ^ 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnn]
        exact hsq
      nlinarith [norm_nonneg (v'_fun s), hrhs_nn]
    have hv'_cont : Continuous v'_fun := by
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec M × d)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec M × d)
      let _ : NormedAlgebra ℝ (Matrix (QubitVec M × d) (QubitVec M × d) ℂ) :=
        NormedAlgebra.restrictScalars ℝ ℂ _
      have hch : Continuous (fun s => heis H s (probeX M i ⊗ₖ (R i).mat)) :=
        continuous_heis H (probeX M i ⊗ₖ (R i).mat)
      let applyΨ_lin : Matrix (QubitVec M × d) (QubitVec M × d) ℂ →ₗ[ℝ]
          EuclideanSpace ℂ (QubitVec M × d) :=
        { toFun := fun M => WithLp.toLp 2 (M *ᵥ ψ.ofLp)
          map_add' := fun M₁ M₂ => by ext p; simp [Matrix.add_mulVec]
          map_smul' := fun r M => by ext p; simp [Matrix.smul_mulVec, Complex.real_smul] }
      exact applyΨ_lin.toContinuousLinearMap.continuous.comp (hch.const_smul ((2 * u : ℝ) : ℂ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hv_deriv s) (hv'_cont.intervalIntegrable 0 t)
    have hv0 : v_fun 0 = 0 := by
      ext p; simp [v_fun, hcalY0]
    rw [hv0, sub_zero] at hftc
    have hnorm_le : ‖v_fun t‖ ≤ ∫ s in (0 : ℝ)..t, ‖v'_fun s‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm ht0
    have hsqrt_cont : Continuous (fun s => Real.sqrt ((reducedDataState F R u (MState.pure φ) s).exp_val (R i ^ 2))) := by
      refine Real.continuous_sqrt.comp ?_
      change Continuous (fun s => Complex.re (((reducedDataState F R u (MState.pure φ) s).m * (R i ^ 2).mat).trace))
      refine Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        (continuous_reducedDataState_entry F R u (MState.pure φ) x y).mul continuous_const
    -- Apply Cauchy-Schwarz on `[0, t]`: `(∫_0^t g)^2 ≤ t * ∫_0^t g^2 ≤ t * ∫_0^1 g^2`
    let g_fn : ℝ → ℝ := fun s => Real.sqrt ((reducedDataState F R u (MState.pure φ) s).exp_val (R i ^ 2))
    have hnorm_bound : ‖v_fun t‖ ≤ 2 * u * ∫ s in (0 : ℝ)..t, g_fn s := by
      calc ‖v_fun t‖ ≤ ∫ s in (0 : ℝ)..t, ‖v'_fun s‖ := hnorm_le
        _ = ∫ s in (0 : ℝ)..t, 2 * u * g_fn s := by
            refine intervalIntegral.integral_congr fun s _ => hv'_norm s
        _ = 2 * u * ∫ s in (0 : ℝ)..t, g_fn s := intervalIntegral.integral_const_mul _ _
    have hint_g_sq : (∫ s in (0 : ℝ)..t, g_fn s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, g_fn s ^ 2 := by
      by_cases ht_eq : t = 0
      · subst ht_eq; simp
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        have hcs := integral_cauchy_schwarz_Icc (f := fun _ => (1 : ℝ)) (g := fun s => g_fn (t * s))
          continuousOn_const ((hsqrt_cont.comp (continuous_const.mul continuous_id)).continuousOn)
        simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          mul_one] at hcs
        have hch1 : ∫ s in (0 : ℝ)..1, g_fn (t * s) = t⁻¹ * ∫ s in (0 : ℝ)..t, g_fn s := by
          simpa using intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (f := g_fn) htpos.ne'
        have hch2 : ∫ s in (0 : ℝ)..1, g_fn (t * s) ^ 2 = t⁻¹ * ∫ s in (0 : ℝ)..t, g_fn s ^ 2 := by
          simpa using intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
            (f := fun s => g_fn s ^ 2) htpos.ne'
        rw [hch1, hch2, mul_pow, inv_pow] at hcs
        have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
        have := mul_le_mul_of_nonneg_left hcs ht2.le
        field_simp [htpos.ne'] at this ⊢
        linarith
    have hint_le_1 : ∫ s in (0 : ℝ)..t, g_fn s ^ 2 ≤ ∫ s in (0 : ℝ)..1, g_fn s ^ 2 := by
      have hnn : ∀ s : ℝ, 0 ≤ g_fn s ^ 2 := fun s => sq_nonneg _
      have hint_cont : Continuous (fun s => g_fn s ^ 2) := hsqrt_cont.pow 2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hint_cont.intervalIntegrable 0 t) (hint_cont.intervalIntegrable t 1)
      have htail : 0 ≤ ∫ s in t..1, g_fn s ^ 2 :=
        intervalIntegral.integral_nonneg ht1 fun s _ => hnn s
      linarith
    have hg_sq_eq : ∫ s in (0 : ℝ)..1, g_fn s ^ 2 =
        (replayState F R u (MState.pure φ)).exp_val (R i ^ 2) := by
      rw [replayState_exp_val]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hnn : 0 ≤ (reducedDataState F R u (MState.pure φ) s).exp_val (R i ^ 2) := by
        refine MState.exp_val_nonneg _ ?_
        rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
        nth_rw 1 [← (R i).H]
        exact Matrix.posSemidef_conjTranspose_mul_self _
      exact Real.sq_sqrt hnn
    have hnorm_sq_le : ‖v_fun t‖ ^ 2 ≤
        4 * u ^ 2 * t * (replayState F R u (MState.pure φ)).exp_val (R i ^ 2) := by
      have hnn_int : 0 ≤ 2 * u * ∫ s in (0 : ℝ)..t, g_fn s :=
        mul_nonneg (mul_nonneg (by norm_num) hu)
          (intervalIntegral.integral_nonneg ht0 fun s _ => Real.sqrt_nonneg _)
      calc ‖v_fun t‖ ^ 2
          ≤ (2 * u * ∫ s in (0 : ℝ)..t, g_fn s) ^ 2 := by
            nlinarith [norm_nonneg (v_fun t), hnorm_bound, hnn_int]
        _ = 4 * u ^ 2 * (∫ s in (0 : ℝ)..t, g_fn s) ^ 2 := by ring
        _ ≤ 4 * u ^ 2 * (t * ∫ s in (0 : ℝ)..t, g_fn s ^ 2) := by
            gcongr
        _ ≤ 4 * u ^ 2 * (t * ∫ s in (0 : ℝ)..1, g_fn s ^ 2) := by
            gcongr
        _ = 4 * u ^ 2 * t * (replayState F R u (MState.pure φ)).exp_val (R i ^ 2) := by
            rw [hg_sq_eq]; ring
    rw [hflip_norm]
    linarith
  -- Extend from pure states to arbitrary mixed `ω` by spectral decomposition
  obtain ⟨p, φ, hp_nn, _, hω_decomp⟩ := mstate_spectral_decomp ω
  have hflip_lin : flipProb F R u ω i t = ∑ k : d, p k * flipProb F R u (MState.pure (φ k)) i t := by
    unfold flipProb weakMeasState
    rw [mstateConj_exp_val]
    simp only [mstateConj_exp_val]
    have hprod_decomp : ((MState.pure (ketPlusAll M)) ⊗ᴹ ω).m =
        ∑ k : d, (p k : ℂ) • ((MState.pure (ketPlusAll M)) ⊗ᴹ MState.pure (φ k)).m := by
      ext ⟨z₁, x⟩ ⟨z₂, y⟩
      change (MState.pure (ketPlusAll M)).m z₁ z₂ * ω.m x y =
        (∑ k : d, (p k : ℂ) • ((MState.pure (ketPlusAll M)).m ⊗ₖ (MState.pure (φ k)).m)) (z₁, x) (z₂, y)
      rw [hω_decomp]
      simp [Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum, mul_left_comm]
    rw [hprod_decomp, Finset.sum_mul, Matrix.trace_sum]
    change Complex.re (∑ k : d, (((p k : ℂ) • ((MState.pure (ketPlusAll M)) ⊗ᴹ MState.pure (φ k)).m) *
      ((unitaryEvol (weakMeasH F R u) t)ᴴ * (probeProjMinus M i ⊗ₖ (1 : HermitianMat d ℂ)).mat *
        unitaryEvol (weakMeasH F R u) t)).trace) = _
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
      Complex.re_ofReal_mul]
    rfl
  have hrep_lin : (replayState F R u ω).exp_val (R i ^ 2) =
      ∑ k : d, p k * (replayState F R u (MState.pure (φ k))).exp_val (R i ^ 2) :=
    replayState_exp_val_spectral F R u ω hω_decomp (R i ^ 2)
  rw [hflip_lin, hrep_lin, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  calc p k * flipProb F R u (MState.pure (φ k)) i t
      ≤ p k * (u ^ 2 * t * (replayState F R u (MState.pure (φ k))).exp_val (R i ^ 2)) :=
        mul_le_mul_of_nonneg_left (hpure (φ k)) (hp_nn k)
    _ = u ^ 2 * t * (p k * (replayState F R u (MState.pure (φ k))).exp_val (R i ^ 2)) := by ring

/-- **Bloch-disk inequality for any `2 × 2` PSD matrix `B`:**
    Writing `t = Re(Tr B)`, `bx = Re(Tr(B X))`, `by = Re(Tr(B Y))`, we have
    `bx^2 + by^2 ≤ t^2` and, for every angle `θ`,
    `t * ((if t = 0 then 0 else (cos θ * by + sin θ * bx) / t) - sin θ)^2 ≤ 2 * (t - bx)`. -/
theorem qubit_psd_bloch_bound {B : Matrix Qubit Qubit ℂ} (hB : B.PosSemidef) (θ : ℝ) :
    let t := B.trace.re
    let bx := (B * (Qubit.X : Matrix Qubit Qubit ℂ)).trace.re
    let by_ := (B * (Qubit.Y : Matrix Qubit Qubit ℂ)).trace.re
    bx ^ 2 + by_ ^ 2 ≤ t ^ 2 ∧
    t * ((if t = 0 then 0 else (Real.cos θ * by_ + Real.sin θ * bx) / t) - Real.sin θ) ^ 2 ≤
      2 * (t - bx) := by
  intro t bx by_
  have hH := hB.isHermitian
  have h00_im : (B 0 0).im = 0 := by
    have h := congrFun₂ hH 0 0
    have him := congrArg Complex.im h
    simp [Matrix.conjTranspose_apply] at him; linarith
  have h11_im : (B 1 1).im = 0 := by
    have h := congrFun₂ hH 1 1
    have him := congrArg Complex.im h
    simp [Matrix.conjTranspose_apply] at him; linarith
  have h10 : B 1 0 = star (B 0 1) := by
    have h := congrFun₂ hH 1 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have ht_eq : t = (B 0 0).re + (B 1 1).re := by
    simp [t, Matrix.trace, Fin.sum_univ_two]
  have hbx_eq : bx = 2 * (B 0 1).re := by
    simp [bx, Qubit.X, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h10]
    ring
  have hby_eq : by_ = -2 * (B 0 1).im := by
    simp [by_, Qubit.Y, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h10]
    ring
  have h00_nn : 0 ≤ (B 0 0).re := by
    have h := (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg (Pi.single 0 1))).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have h11_nn : 0 ≤ (B 1 1).re := by
    have h := (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg (Pi.single 1 1))).1
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hdet_nn : 0 ≤ (B 0 0).re * (B 1 1).re - ((B 0 1).re ^ 2 + (B 0 1).im ^ 2) := by
    have hd := (Complex.nonneg_iff.mp hB.det_nonneg).1
    have hdet_re : B.det.re = (B 0 0).re * (B 1 1).re - ((B 0 1).re ^ 2 + (B 0 1).im ^ 2) := by
      rw [Matrix.det_fin_two, h10]
      simp [Complex.mul_re, h00_im, h11_im]
      ring
    linarith
  have hbloch : bx ^ 2 + by_ ^ 2 ≤ t ^ 2 := by
    rw [ht_eq, hbx_eq, hby_eq]
    nlinarith [sq_nonneg ((B 0 0).re - (B 1 1).re), hdet_nn]
  refine ⟨hbloch, ?_⟩
  have ht_nn : 0 ≤ t := by linarith
  by_cases ht0 : t = 0
  · have hbx0 : bx = 0 := by nlinarith [hbloch, ht0, sq_nonneg by_]
    simp [ht0, hbx0]
  · have htpos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
    simp only [ht0, ↓reduceIte]
    have htrig : (Real.cos θ * by_ - Real.sin θ * (t - bx)) ^ 2 ≤ by_ ^ 2 + (t - bx) ^ 2 := by
      have hid : (Real.cos θ * by_ - Real.sin θ * (t - bx)) ^ 2 +
          (Real.sin θ * by_ + Real.cos θ * (t - bx)) ^ 2 =
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (by_ ^ 2 + (t - bx) ^ 2) := by ring
      rw [Real.cos_sq_add_sin_sq, one_mul] at hid
      nlinarith [sq_nonneg (Real.sin θ * by_ + Real.cos θ * (t - bx))]
    have hnum : (Real.cos θ * by_ - Real.sin θ * (t - bx)) ^ 2 ≤ 2 * t * (t - bx) := by
      nlinarith [htrig, hbloch]
    have hlhs : t * ((Real.cos θ * by_ + Real.sin θ * bx) / t - Real.sin θ) ^ 2 =
        (Real.cos θ * by_ - Real.sin θ * (t - bx)) ^ 2 / t := by
      field_simp [htpos.ne']; ring
    rw [hlhs, div_le_iff₀ htpos]
    linarith

/-- Single-qubit `Y`-eigenstates `|±i⟩` (`b = 0 ↦ +1`, `b = 1 ↦ -1`). -/
def ketY1 (b : Qubit) : Qubit → ℂ :=
  if b = 0 then ![((1 / Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  else ![((1 / Real.sqrt 2 : ℝ) : ℂ), -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)]

/-- `Y`-basis rank-1 projector `|y⟩⟨y| = (I ± Y) / 2` on one qubit. -/
def projY1 (b : Qubit) : Matrix Qubit Qubit ℂ :=
  Matrix.of fun a c => ketY1 b a * star (ketY1 b c)

lemma projY1_sum : projY1 0 + projY1 1 = 1 := by
  ext a c
  have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have h2inv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    have h2c : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
      simpa [Complex.ofReal_mul] using congrArg (fun r : ℝ => (r : ℂ)) h2
    rw [sq]; simpa [one_div] using h2c
  fin_cases a <;> fin_cases c <;>
    simp [projY1, ketY1, ← sq] <;>
    first | linear_combination 2 * h2inv | linear_combination 2 * h2inv - 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 * Complex.I_mul_I

lemma projY1_sub : projY1 0 - projY1 1 = (Qubit.Y : Matrix Qubit Qubit ℂ) := by
  ext a c
  have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have h2inv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    have h2c : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
      simpa [Complex.ofReal_mul] using congrArg (fun r : ℝ => (r : ℂ)) h2
    rw [sq]; simpa [one_div] using h2c
  fin_cases a <;> fin_cases c <;>
    simp [projY1, ketY1, Qubit.Y] <;>
    first | linear_combination -2 * Complex.I * h2inv | linear_combination 2 * Complex.I * h2inv

/-- Product `Y`-basis rank-1 ket `|y⟩ = ⨂_j |y_j⟩` on `QubitVec M`. -/
def ketYAll (M : ℕ) (y : QubitVec M) : QubitVec M → ℂ :=
  fun z => ∏ j : Fin M, ketY1 (y j) (z j)

/-- Product `Y`-basis rank-1 projector `|y⟩⟨y| = ⨂_j |y_j⟩⟨y_j|` on `QubitVec M`. -/
def projYAll (M : ℕ) (y : QubitVec M) : Matrix (QubitVec M) (QubitVec M) ℂ :=
  Matrix.of fun z₁ z₂ => ∏ j : Fin M, projY1 (y j) (z₁ j) (z₂ j)

lemma projYAll_eq_ket (M : ℕ) (y : QubitVec M) (z₁ z₂ : QubitVec M) :
    projYAll M y z₁ z₂ = ketYAll M y z₁ * star (ketYAll M y z₂) := by
  simp only [projYAll, ketYAll, projY1, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]

/-- Product `Y`-basis projector as a `HermitianMat`. -/
def projYAllHerm (M : ℕ) (y : QubitVec M) : HermitianMat (QubitVec M) ℂ :=
  ⟨projYAll M y, by
    show (projYAll M y)ᴴ = projYAll M y
    ext z₁ z₂
    simp only [Matrix.conjTranspose_apply, projYAll_eq_ket, star_mul', star_star, mul_comm]⟩

lemma projYAllHerm_nonneg (M : ℕ) (y : QubitVec M) : 0 ≤ projYAllHerm M y := by
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(projYAllHerm M y).H, fun v => ?_⟩
  have hval : star v ⬝ᵥ (projYAll M y *ᵥ v) =
      star (∑ z : QubitVec M, star (ketYAll M y z) * v z) *
        (∑ z : QubitVec M, star (ketYAll M y z) * v z) := by
    simp only [dotProduct, Matrix.mulVec, projYAll_eq_ket, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => by ring
  change 0 ≤ star v ⬝ᵥ (projYAll M y *ᵥ v)
  rw [hval, mul_comm, Complex.star_def, Complex.mul_conj]
  exact_mod_cast Complex.normSq_nonneg _

lemma projYAll_sum (M : ℕ) : ∑ y : QubitVec M, projYAll M y = 1 := by
  ext z₁ z₂
  simp only [Matrix.sum_apply, projYAll, Matrix.of_apply]
  have hprod : (∑ y : QubitVec M, ∏ j : Fin M, projY1 (y j) (z₁ j) (z₂ j)) =
      ∏ j : Fin M, ∑ b : Qubit, projY1 b (z₁ j) (z₂ j) := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (j : Fin M) (b : Qubit) => projY1 b (z₁ j) (z₂ j))).symm
  rw [hprod]
  have h1 : ∀ j : Fin M, ∑ b : Qubit, projY1 b (z₁ j) (z₂ j) =
      (1 : Matrix Qubit Qubit ℂ) (z₁ j) (z₂ j) := by
    intro j
    rw [Fin.sum_univ_two, ← Matrix.add_apply, projY1_sum]
  simp_rw [h1]
  by_cases hz : z₁ = z₂
  · subst hz; simp
  · simp only [Matrix.one_apply, hz, ↓reduceIte]
    have hex : ∃ j : Fin M, z₁ j ≠ z₂ j := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Genuine joint `Y`-basis measurement POVM on the `M` probes (tensor `I_data`). -/
def probeYPOVM (M : ℕ) (d : Type) [Fintype d] [DecidableEq d] :
    POVM (QubitVec M) (QubitVec M × d) where
  mats y := projYAllHerm M y ⊗ₖ (1 : HermitianMat d ℂ)
  nonneg y := by
    rw [HermitianMat.zero_le_iff]
    exact (HermitianMat.zero_le_iff.mp (projYAllHerm_nonneg M y)).kronecker Matrix.PosSemidef.one
  normalized := by
    ext ⟨z₁, x⟩ ⟨z₂, y⟩
    simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_one, Matrix.sum_apply,
      HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply]
    rw [← Finset.sum_mul, ← Matrix.sum_apply]
    change (∑ c : QubitVec M, projYAll M c) z₁ z₂ * (1 : Matrix d d ℂ) x y = _
    rw [projYAll_sum]
    by_cases hz : z₁ = z₂ <;> by_cases hxy : x = y <;> simp [hz, hxy, Matrix.one_apply]

/-- Born-rule probability of joint `Y`-measurement outcome `y : QubitVec M` at `t = 1`. -/
def probeYProb {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (y : QubitVec M) : ℝ :=
  (weakMeasState F R u ω 1).exp_val (projYAllHerm M y ⊗ₖ (1 : HermitianMat d ℂ))

lemma probeYProb_eq_povm {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (y : QubitVec M) :
    probeYProb F R u ω y =
      ((probeYPOVM M d).measure (weakMeasState F R u ω 1) y : ℝ) := by
  unfold probeYProb probeYPOVM MState.exp_val
  change ⟪(weakMeasState F R u ω 1).M, projYAllHerm M y ⊗ₖ (1 : HermitianMat d ℂ)⟫ =
    ⟪projYAllHerm M y ⊗ₖ (1 : HermitianMat d ℂ), (weakMeasState F R u ω 1).M⟫
  exact real_inner_comm _ _

/-- Mean `E[Y_i] = Tr(ρ_1 (Y_i ⊗ I))` of probe `i`'s `Y`-readout at `t = 1`. -/
def probeYMean {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (i : Fin M) : ℝ :=
  (weakMeasState F R u ω 1).exp_val (pauliHerm (probePauli M i .Y) ⊗ₖ (1 : HermitianMat d ℂ))

lemma probeYMean_eq_sum {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (i : Fin M) :
    probeYMean F R u ω i = ∑ y : QubitVec M, qubitSign (y i) * probeYProb F R u ω y := by
  have hmat : pauliHerm (probePauli M i .Y) =
      ∑ y : QubitVec M, qubitSign (y i) • projYAllHerm M y := by
    ext z₁ z₂
    rw [HermitianMat.mat_finset_sum]
    change pauliMat (probePauli M i .Y) z₁ z₂ =
      (∑ y : QubitVec M, (qubitSign (y i) : ℂ) • projYAll M y) z₁ z₂
    simp only [pauliMat_apply, Matrix.sum_apply, Matrix.smul_apply, projYAll, Matrix.of_apply, smul_eq_mul]
    have hprod :
        (∑ y : QubitVec M, (qubitSign (y i) : ℂ) * ∏ j : Fin M, projY1 (y j) (z₁ j) (z₂ j)) =
        ∏ j : Fin M, ∑ b : Qubit, (if j = i then (qubitSign b : ℂ) else 1) * projY1 b (z₁ j) (z₂ j) := by
      have hrew : ∀ y : QubitVec M,
          (qubitSign (y i) : ℂ) * ∏ j : Fin M, projY1 (y j) (z₁ j) (z₂ j) =
          ∏ j : Fin M, (if j = i then (qubitSign (y j) : ℂ) else 1) * projY1 (y j) (z₁ j) (z₂ j) := by
        intro y
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun j => (qubitSign (y j) : ℂ))]
        simp
      simp_rw [hrew]
      simpa [Fintype.piFinset_univ] using
        (Fintype.prod_sum (fun (j : Fin M) (b : Qubit) =>
          (if j = i then (qubitSign b : ℂ) else 1) * projY1 b (z₁ j) (z₂ j))).symm
    rw [hprod]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, probePauli, pauli1Mat, Fin.sum_univ_two, qubitSign]
      have hsub := congrFun₂ projY1_sub (z₁ j) (z₂ j)
      simpa [Matrix.sub_apply, sub_eq_add_neg] using hsub.symm
    · simp only [hji, ↓reduceIte, probePauli, pauli1Mat, Fin.sum_univ_two, one_mul]
      have hsum := congrFun₂ projY1_sum (z₁ j) (z₂ j)
      simpa [Matrix.add_apply] using hsum.symm
  have hkron_sum : (pauliHerm (probePauli M i .Y) ⊗ₖ (1 : HermitianMat d ℂ)) =
      ∑ y : QubitVec M, qubitSign (y i) • (projYAllHerm M y ⊗ₖ (1 : HermitianMat d ℂ)) := by
    rw [hmat]
    ext ⟨z₁, x⟩ ⟨z₂, y⟩
    simp only [HermitianMat.kronecker_mat, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
      HermitianMat.mat_one, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by ring
  unfold probeYMean probeYProb
  rw [hkron_sum]
  change Complex.re ((weakMeasState F R u ω 1).m *
    (∑ y : QubitVec M, qubitSign (y i) • (projYAllHerm M y ⊗ₖ (1 : HermitianMat d ℂ))).mat).trace = _
  rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [HermitianMat.mat_smul, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul]
  rfl

/-- Combine an outcome `b : Qubit` on probe `i` with `y_rest` on all other probes `j ≠ i`. -/
def insertBit {M : ℕ} (i : Fin M) (b : Qubit) (y_rest : {j : Fin M // j ≠ i} → Qubit) : QubitVec M :=
  fun j => if h : j = i then b else y_rest ⟨j, h⟩

/-- Marginal probability `P(Y_{-i} = y_rest)` of the other `M - 1` probe readouts. -/
def probeYOtherProb {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (i : Fin M) (y_rest : {j : Fin M // j ≠ i} → Qubit) : ℝ :=
  probeYProb F R u ω (insertBit i 0 y_rest) + probeYProb F R u ω (insertBit i 1 y_rest)

/-- Conditional expectation `E[Y_i | Y_{-i} = y_rest]` of probe `i` given the other outcomes. -/
def probeYCondMean {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ)
    (ω : MState d) (i : Fin M) (y_rest : {j : Fin M // j ≠ i} → Qubit) : ℝ :=
  if probeYOtherProb F R u ω i y_rest = 0 then 0
  else (probeYProb F R u ω (insertBit i 0 y_rest) -
        probeYProb F R u ω (insertBit i 1 y_rest)) /
        probeYOtherProb F R u ω i y_rest

open scoped Matrix.Norms.L2Operator in
/-- **Lemma A.2 (Part 1 — Readout bias):**
    For `0 < u` and `‖R_i‖ ≤ 1/2`, `|h_i - m_i| ≤ (u^2 / 2) * Tr(σ R_i^2)` where
    `h_i = E[Y_i] / (2 u)` and `m_i = Tr(σ R_i)`. -/
theorem lem_conservation_readout_bias {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) {u : ℝ} (hu : 0 < u)
    (ω : MState d) (i : Fin M) (hR_norm : ‖(R i).mat‖ ≤ 1 / 2) :
    |probeYMean F R u ω i / (2 * u) - (replayState F R u ω).exp_val (R i)| ≤
      (u ^ 2 / 2) * (replayState F R u ω).exp_val (R i ^ 2) := by
  let H := weakMeasH F R u
  let ρ0 := (MState.pure (ketPlusAll M)) ⊗ᴹ ω
  let g : ℝ → ℝ := fun t =>
    (weakMeasState F R u ω t).exp_val (pauliHerm (probePauli M i .Y) ⊗ₖ (1 : HermitianMat d ℂ))
  let g' : ℝ → ℝ := fun t =>
    (2 * u) * (weakMeasState F R u ω t).exp_val (pauliHerm (probePauli M i .X) ⊗ₖ R i)
  have hg_eq : ∀ t : ℝ, g t = (ρ0.m * heis H t (probeY M i ⊗ₖ (1 : Matrix d d ℂ))).trace.re := by
    intro t
    unfold g weakMeasState
    rw [mstateConj_exp_val]
    rfl
  have hg'_eq : ∀ t : ℝ,
      g' t = (ρ0.m * (((2 * u : ℝ) : ℂ) • heis H t (probeX M i ⊗ₖ (R i).mat))).trace.re := by
    intro t
    unfold g' weakMeasState
    rw [mstateConj_exp_val, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec M × d)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec M × d)
    let _ : NormedAlgebra ℝ (Matrix (QubitVec M × d) (QubitVec M × d) ℂ) :=
      NormedAlgebra.restrictScalars ℝ ℂ _
    let L_lin : Matrix (QubitVec M × d) (QubitVec M × d) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun A => (ρ0.m * A).trace.re
        map_add' := fun A B => by simp [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r A => by
          simp only [RingHom.id_apply, smul_eq_mul]
          have hr : ρ0.m * (r • A) = (r : ℂ) • (ρ0.m * A) := by
            ext a b
            simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hr, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] }
    have hpull : Complex.I • (H.mat * heis H t (probeY M i ⊗ₖ 1) -
        heis H t (probeY M i ⊗ₖ 1) * H.mat) =
        ((2 * u : ℝ) : ℂ) • heis H t (probeX M i ⊗ₖ (R i).mat) := by
      rw [heis_comm_H, weakMeasH_comm_probeY]
      unfold heis
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hd := L_lin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (heis_deriv H t (probeY M i ⊗ₖ 1))
    rw [hpull] at hd
    have hfun : g = fun s => L_lin.toContinuousLinearMap (heis H s (probeY M i ⊗ₖ 1)) :=
      funext hg_eq
    rw [hfun, hg'_eq t]
    exact hd
  have hg'_cont : Continuous g' := by
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec M × d)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec M × d)
    let _ : NormedAlgebra ℝ (Matrix (QubitVec M × d) (QubitVec M × d) ℂ) :=
      NormedAlgebra.restrictScalars ℝ ℂ _
    have hch : Continuous (fun t => heis H t (probeX M i ⊗ₖ (R i).mat)) :=
      continuous_heis H (probeX M i ⊗ₖ (R i).mat)
    let L_lin : Matrix (QubitVec M × d) (QubitVec M × d) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun A => (ρ0.m * A).trace.re
        map_add' := fun A B => by simp [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r A => by
          simp only [RingHom.id_apply, smul_eq_mul]
          have hr : ρ0.m * (r • A) = (r : ℂ) • (ρ0.m * A) := by
            ext a b
            simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hr, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] }
    have hfun : g' = fun t => L_lin.toContinuousLinearMap
        (((2 * u : ℝ) : ℂ) • heis H t (probeX M i ⊗ₖ (R i).mat)) := funext hg'_eq
    rw [hfun]
    exact L_lin.toContinuousLinearMap.continuous.comp ((continuous_const_smul ((2 * u : ℝ) : ℂ)).comp hch)
  have hg0 : g 0 = 0 := by
    rw [hg_eq 0, heis_zero]
    have htr : (ρ0.m * (probeY M i ⊗ₖ (1 : Matrix d d ℂ))).trace = 0 := by
      have hkron : ρ0.m * (probeY M i ⊗ₖ (1 : Matrix d d ℂ)) =
          ((MState.pure (ketPlusAll M)).m * probeY M i) ⊗ₖ (ω.m * 1) := by
        change ((MState.pure (ketPlusAll M)).m ⊗ₖ ω.m) * (probeY M i ⊗ₖ (1 : Matrix d d ℂ)) = _
        rw [← Matrix.mul_kronecker_mul]
      rw [hkron, Matrix.trace_kronecker]
      have hplusY : ((MState.pure (ketPlusAll M)).m * probeY M i).trace = 0 := by
        rw [trace_pure_mul]
        have hsum : vecExpVal (WithLp.toLp 2 (ketPlusAll M).vec) (probeY M i) =
            ((1 / 2 : ℝ) ^ M : ℂ) *
              ∏ j : Fin M, ∑ a : Qubit, ∑ b : Qubit, pauli1Mat (probePauli M i .Y j) a b := by
          simp only [vecExpVal, dotProduct, Matrix.mulVec, Pi.star_apply, ketPlusAll,
            Complex.star_def, Complex.conj_ofReal, probeY, pauliMat_apply]
          have hscale : ∀ z₁ z₂ : QubitVec M,
              (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) *
                ((∏ j : Fin M, pauli1Mat (probePauli M i .Y j) (z₁ j) (z₂ j)) *
                  (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ)) =
              ((1 / 2 : ℝ) ^ M : ℂ) * ∏ j : Fin M, pauli1Mat (probePauli M i .Y j) (z₁ j) (z₂ j) := by
            intro z₁ z₂
            have hsq : (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) =
                ((1 / 2 : ℝ) ^ M : ℂ) := by
              norm_cast
              rw [← mul_pow, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
            linear_combination (∏ j : Fin M, pauli1Mat (probePauli M i .Y j) (z₁ j) (z₂ j)) * hsq
          simp_rw [Finset.mul_sum, hscale, ← Finset.mul_sum]
          congr 1
          have hpair : (∑ z₁ : QubitVec M, ∑ z₂ : QubitVec M,
              ∏ j : Fin M, pauli1Mat (probePauli M i .Y j) (z₁ j) (z₂ j)) =
              ∑ p : Fin M → Qubit × Qubit, ∏ j : Fin M, pauli1Mat (probePauli M i .Y j) (p j).1 (p j).2 := by
            rw [← Fintype.sum_prod_type']
            let e : QubitVec M × QubitVec M ≃ (Fin M → Qubit × Qubit) :=
              { toFun := fun p j => (p.1 j, p.2 j)
                invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun _ => rfl }
            exact Fintype.sum_equiv e _ _ (fun _ => rfl)
          rw [hpair]
          have hprod := (Fintype.prod_sum (fun (j : Fin M) (ab : Qubit × Qubit) =>
            pauli1Mat (probePauli M i .Y j) ab.1 ab.2)).symm
          simpa [Fintype.piFinset_univ, Fintype.sum_prod_type] using hprod
        rw [hsum]
        have hzero : (∏ j : Fin M, ∑ a : Qubit, ∑ b : Qubit, pauli1Mat (probePauli M i .Y j) a b) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [probePauli, pauli1Mat, Fin.sum_univ_two, Qubit.Y]
        rw [hzero, mul_zero]
      rw [hplusY, zero_mul]
    rw [htr]; simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hg_deriv s) (hg'_cont.intervalIntegrable 0 1)
  rw [hg0, sub_zero] at hftc
  have hh_eq : probeYMean F R u ω i / (2 * u) =
      ∫ t in (0 : ℝ)..1, (weakMeasState F R u ω t).exp_val (pauliHerm (probePauli M i .X) ⊗ₖ R i) := by
    have h1 : probeYMean F R u ω i =
        (2 * u) * ∫ t in (0 : ℝ)..1,
          (weakMeasState F R u ω t).exp_val (pauliHerm (probePauli M i .X) ⊗ₖ R i) := by
      change g 1 = _
      rw [← hftc]
      exact intervalIntegral.integral_const_mul (2 * u) _
    rw [h1]
    have h2u : 2 * u ≠ 0 := by positivity
    field_simp [h2u]
  have hm_eq : (replayState F R u ω).exp_val (R i) =
      ∫ t in (0 : ℝ)..1, (weakMeasState F R u ω t).exp_val ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ R i) := by
    rw [replayState_exp_val]
    refine intervalIntegral.integral_congr fun t _ => (weakMeasState_exp_val_data F R u ω t (R i)).symm
  have hcont_X : Continuous (fun t : ℝ =>
      (weakMeasState F R u ω t).exp_val (pauliHerm (probePauli M i .X) ⊗ₖ R i)) := by
    have h2u : (2 * u) ≠ 0 := by positivity
    have hfun : (fun t : ℝ =>
        (weakMeasState F R u ω t).exp_val (pauliHerm (probePauli M i .X) ⊗ₖ R i)) =
        fun t => (2 * u)⁻¹ * g' t := by
      funext t; dsimp [g']; field_simp [h2u]
    rw [hfun]; exact continuous_const.mul hg'_cont
  have hcont_I : Continuous (fun t : ℝ =>
      (weakMeasState F R u ω t).exp_val ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ R i)) := by
    have hfun : (fun t : ℝ =>
        (weakMeasState F R u ω t).exp_val ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ R i)) =
        fun t => (reducedDataState F R u ω t).exp_val (R i) :=
      funext fun t => weakMeasState_exp_val_data F R u ω t (R i)
    rw [hfun]
    change Continuous (fun t => Complex.re (((reducedDataState F R u ω t).m * (R i).mat).trace))
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      (continuous_reducedDataState_entry F R u ω x y).mul continuous_const
  have hdiff_eq : probeYMean F R u ω i / (2 * u) - (replayState F R u ω).exp_val (R i) =
      ∫ t in (0 : ℝ)..1,
        ((weakMeasState F R u ω t).exp_val (pauliHerm (probePauli M i .X) ⊗ₖ R i) -
          (weakMeasState F R u ω t).exp_val ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ R i)) := by
    rw [hh_eq, hm_eq, ← intervalIntegral.integral_sub (hcont_X.intervalIntegrable 0 1)
      (hcont_I.intervalIntegrable 0 1)]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      |(weakMeasState F R u ω t).exp_val (pauliHerm (probePauli M i .X) ⊗ₖ R i) -
        (weakMeasState F R u ω t).exp_val ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ R i)| ≤
      u ^ 2 * t * (replayState F R u ω).exp_val (R i ^ 2) := by
    intro t ht
    have hsub_eq :
        (weakMeasState F R u ω t).exp_val (pauliHerm (probePauli M i .X) ⊗ₖ R i) -
          (weakMeasState F R u ω t).exp_val ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ R i) =
        -2 * (weakMeasState F R u ω t).exp_val (probeProjMinus M i ⊗ₖ R i) := by
      have hmat : pauliHerm (probePauli M i .X) ⊗ₖ R i -
          (1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ R i =
          (-2 : ℝ) • (probeProjMinus M i ⊗ₖ R i) := by
        ext ⟨z₁, x⟩ ⟨z₂, y⟩
        simp only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul,
          probeProjMinus, HermitianMat.mat_one, Matrix.one_apply]
        push_cast; ring
      change ⟪(weakMeasState F R u ω t).M, pauliHerm (probePauli M i .X) ⊗ₖ R i⟫ -
        ⟪(weakMeasState F R u ω t).M, (1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ R i⟫ =
        -2 * ⟪(weakMeasState F R u ω t).M, probeProjMinus M i ⊗ₖ R i⟫
      rw [← inner_sub_right, hmat, real_inner_smul_right]
    rw [hsub_eq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have hR_bds := hermitian_bounds_of_l2_opNorm (R i)
    have hR_hi : R i ≤ (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) := by
      refine hR_bds.2.trans ?_
      rw [HermitianMat.le_iff]
      have hmat : ((1 / 2 : ℝ) • (1 : HermitianMat d ℂ) - ‖(R i).mat‖ • (1 : HermitianMat d ℂ)).mat =
          (((1 / 2 - ‖(R i).mat‖ : ℝ) : ℂ)) • (1 : Matrix d d ℂ) := by
        ext a b
        simp only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring
      rw [hmat]
      exact Matrix.PosSemidef.one.smul (by exact_mod_cast (show 0 ≤ 1 / 2 - ‖(R i).mat‖ by linarith))
    have hR_lo : (-(1 / 2 : ℝ)) • (1 : HermitianMat d ℂ) ≤ R i := by
      refine le_trans ?_ hR_bds.1
      rw [HermitianMat.le_iff]
      have hmat : ((-‖(R i).mat‖) • (1 : HermitianMat d ℂ) - (-(1 / 2 : ℝ)) • (1 : HermitianMat d ℂ)).mat =
          (((1 / 2 - ‖(R i).mat‖ : ℝ) : ℂ)) • (1 : Matrix d d ℂ) := by
        ext a b
        simp only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring
      rw [hmat]
      exact Matrix.PosSemidef.one.smul (by exact_mod_cast (show 0 ≤ 1 / 2 - ‖(R i).mat‖ by linarith))
    have hP_nn := HermitianMat.zero_le_iff.mp (probeProjMinus_nonneg M i)
    have hhi_exp : (weakMeasState F R u ω t).exp_val (probeProjMinus M i ⊗ₖ R i) ≤
        (1 / 2 : ℝ) * flipProb F R u ω i t := by
      have hdiff_nn : 0 ≤ (1 / 2 : ℝ) • (probeProjMinus M i ⊗ₖ (1 : HermitianMat d ℂ)) -
          probeProjMinus M i ⊗ₖ R i := by
        rw [HermitianMat.zero_le_iff]
        have hmat : ((1 / 2 : ℝ) • (probeProjMinus M i ⊗ₖ (1 : HermitianMat d ℂ)) -
            probeProjMinus M i ⊗ₖ R i).mat =
            (probeProjMinus M i).mat ⊗ₖ ((1 / 2 : ℝ) • (1 : HermitianMat d ℂ) - R i).mat := by
          ext ⟨z₁, x⟩ ⟨z₂, y⟩
          simp only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
            HermitianMat.kronecker_mat, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.kroneckerMap_apply, Complex.real_smul]
          push_cast; ring
        rw [hmat]
        exact hP_nn.kronecker (HermitianMat.le_iff.mp hR_hi)
      have h0 := MState.exp_val_nonneg (weakMeasState F R u ω t) hdiff_nn
      change 0 ≤ ⟪(weakMeasState F R u ω t).M,
        (1 / 2 : ℝ) • (probeProjMinus M i ⊗ₖ (1 : HermitianMat d ℂ)) - probeProjMinus M i ⊗ₖ R i⟫ at h0
      rw [inner_sub_right, real_inner_smul_right] at h0
      unfold flipProb MState.exp_val
      linarith
    have hlo_exp : -((1 / 2 : ℝ) * flipProb F R u ω i t) ≤
        (weakMeasState F R u ω t).exp_val (probeProjMinus M i ⊗ₖ R i) := by
      have hdiff_nn : 0 ≤ probeProjMinus M i ⊗ₖ R i -
          (-(1 / 2 : ℝ)) • (probeProjMinus M i ⊗ₖ (1 : HermitianMat d ℂ)) := by
        rw [HermitianMat.zero_le_iff]
        have hmat : (probeProjMinus M i ⊗ₖ R i -
            (-(1 / 2 : ℝ)) • (probeProjMinus M i ⊗ₖ (1 : HermitianMat d ℂ))).mat =
            (probeProjMinus M i).mat ⊗ₖ (R i - (-(1 / 2 : ℝ)) • (1 : HermitianMat d ℂ)).mat := by
          ext ⟨z₁, x⟩ ⟨z₂, y⟩
          simp only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
            HermitianMat.kronecker_mat, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.kroneckerMap_apply, Complex.real_smul]
          push_cast; ring
        rw [hmat]
        exact hP_nn.kronecker (HermitianMat.le_iff.mp hR_lo)
      have h0 := MState.exp_val_nonneg (weakMeasState F R u ω t) hdiff_nn
      change 0 ≤ ⟪(weakMeasState F R u ω t).M,
        probeProjMinus M i ⊗ₖ R i - (-(1 / 2 : ℝ)) • (probeProjMinus M i ⊗ₖ (1 : HermitianMat d ℂ))⟫ at h0
      rw [inner_sub_right, real_inner_smul_right] at h0
      unfold flipProb MState.exp_val
      linarith
    have habs : |(weakMeasState F R u ω t).exp_val (probeProjMinus M i ⊗ₖ R i)| ≤
        (1 / 2 : ℝ) * flipProb F R u ω i t := abs_le.mpr ⟨hlo_exp, hhi_exp⟩
    have hflip := frame_flip_bound F R hu.le ω i ht.1 ht.2
    linarith
  rw [hdiff_eq]
  have habs_int :
      |∫ t in (0 : ℝ)..1,
        ((weakMeasState F R u ω t).exp_val (pauliHerm (probePauli M i .X) ⊗ₖ R i) -
          (weakMeasState F R u ω t).exp_val ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ R i))| ≤
      ∫ t in (0 : ℝ)..1,
        |(weakMeasState F R u ω t).exp_val (pauliHerm (probePauli M i .X) ⊗ₖ R i) -
          (weakMeasState F R u ω t).exp_val ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ R i)| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1) zero_le_one
        (f := fun t => (weakMeasState F R u ω t).exp_val (pauliHerm (probePauli M i .X) ⊗ₖ R i) -
          (weakMeasState F R u ω t).exp_val ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ R i))
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (((hcont_X.sub hcont_I).abs).intervalIntegrable 0 1)
    ((continuous_const.mul continuous_id |>.mul continuous_const).intervalIntegrable 0 1)
    hpt
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq] at hmono
  have hrhs : ∫ t in (0 : ℝ)..1, u ^ 2 * t * (replayState F R u ω).exp_val (R i ^ 2) =
      (u ^ 2 / 2) * (replayState F R u ω).exp_val (R i ^ 2) := by
    have hlin : (fun t : ℝ => u ^ 2 * t * (replayState F R u ω).exp_val (R i ^ 2)) =
        fun t => (u ^ 2 * (replayState F R u ω).exp_val (R i ^ 2)) * t := by
      funext t; ring
    rw [hlin, intervalIntegral.integral_const_mul]
    have ht_int : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => t ^ 2 / 2) (f' := fun t : ℝ => t) (a := 0) (b := 1)
        (fun t _ => by simpa [mul_comm] using (hasDerivAt_pow 2 t).div_const 2)
        (continuous_id.intervalIntegrable 0 1)
      rw [hftc]
      norm_num
    rw [ht_int]; ring
  linarith

private lemma continuous_heis_im_inner {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat (QubitVec M × d) ℂ) (ψ : EuclideanSpace ℂ (QubitVec M × d))
    (X Y : Matrix (QubitVec M × d) (QubitVec M × d) ℂ) :
    Continuous (fun s : ℝ => (vecExpVal ψ (heis H s X * Y)).im) := by
  refine Complex.continuous_im.comp ?_
  simp only [vecExpVal, dotProduct, Matrix.mulVec, Matrix.mul_apply]
  refine continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_finsetSum _ fun q _ =>
    (continuous_finsetSum _ fun r _ =>
      ((continuous_apply r).comp ((continuous_apply p).comp (continuous_heis H X))).mul continuous_const).mul
      continuous_const)

private lemma lem_conservation_field_pure_int {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (A : Fin M → HermitianMat d ℂ) (u : ℝ) (φ : Ket d) (t : ℝ) :
    (reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F =
      2 * u ^ 2 * ∫ s in (0 : ℝ)..t,
        ∑ i : Fin M,
          (vecExpVal (WithLp.toLp 2 (ketPlusAll M ⊗ᵠ φ).vec)
            (heis (weakMeasH F A u) s (probeX M i ⊗ₖ (A i).mat) *
              heis (weakMeasH F A u) t ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ (A i).mat))).im := by
  let H := weakMeasH F A u
  let ψ : EuclideanSpace ℂ (QubitVec M × d) := WithLp.toLp 2 (ketPlusAll M ⊗ᵠ φ).vec
  let I_M : Matrix (QubitVec M) (QubitVec M) ℂ := 1
  let I_d : Matrix d d ℂ := 1
  -- Energy conservation: `heis H t H.mat = H.mat`
  have hH_const : heis H t H.mat = H.mat := by
    have hu : (unitaryEvol H t)ᴴ * unitaryEvol H t = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary H t)
    unfold heis
    rw [Matrix.mul_assoc, ← unitaryEvol_comm_H H t, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hZ_heis : ∀ i : Fin M, heis H t (probeZ M i ⊗ₖ I_d) = probeZ M i ⊗ₖ I_d := by
    intro i
    unfold heis
    have hu : (unitaryEvol H t)ᴴ * unitaryEvol H t = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary H t)
    have hUZ : unitaryEvol H t * (probeZ M i ⊗ₖ I_d) = (probeZ M i ⊗ₖ I_d) * unitaryEvol H t := by
      have hU := unitaryEvol_blockDiag (branchH F A u) t
      change unitaryEvol H t = _ at hU
      rw [hU]
      ext ⟨z₁, x⟩ ⟨z₂, y⟩
      simp only [I_d, blockDiag, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
        probeZ_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single z₁, Finset.sum_eq_single z₂]
      · by_cases hz : z₁ = z₂
        · subst hz
          rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro k _ hkx; simp [Ne.symm hkx]
          · simp
          · intro k _ hky; simp [hky]
          · simp
        · simp [hz]
      · intro z' _ hz'; refine Finset.sum_eq_zero fun k _ => by simp [hz']
      · simp
      · intro z' _ hz'; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hz']
      · simp
    rw [Matrix.mul_assoc, ← hUZ, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  -- `Z_i ⊗ 1` and `Y_i ⊗ 1` satisfy the covariance relation on `ψ`
  have hrel : ∀ i : Fin M,
      (probeZ M i ⊗ₖ I_d) *ᵥ ψ.ofLp = Complex.I • ((probeY M i ⊗ₖ I_d) *ᵥ ψ.ofLp) := by
    intro i
    ext ⟨z, x⟩
    have hvec : ∀ a' : QubitVec M, ∀ b' : d,
        ψ.ofLp (a', b') = (ketPlusAll M).vec a' * φ.vec b' := fun _ _ => rfl
    simp only [I_d, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul, hvec]
    have hinner : ∀ (P : Matrix (QubitVec M) (QubitVec M) ℂ) (a' : QubitVec M),
        ∑ b' : d, (P z a' * (if x = b' then 1 else 0)) * ((ketPlusAll M).vec a' * φ.vec b') =
          P z a' * (ketPlusAll M).vec a' * φ.vec x := by
      intro P a'
      rw [Finset.sum_eq_single x]
      · simp [mul_assoc]
      · intro b' _ hbx; simp [Ne.symm hbx]
      · simp
    simp_rw [hinner, ← Finset.sum_mul, ← mul_assoc]
    have hZ := congrFun (probeZ_mulVec_ketPlusAll M i) z
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hZ
    rw [hZ]
  -- Apply `cov_identity_conserve` for each `i` at both `0` and `t`
  have hcov : ∀ (i : Fin M) (r : ℝ),
      (vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H r (I_M ⊗ₖ (A i).mat))).re =
      -2 * u * ∫ s in (0 : ℝ)..r,
        (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H r (I_M ⊗ₖ (A i).mat))).im := by
    intro i r
    have hZH : (probeZ M i ⊗ₖ I_d).IsHermitian := by
      show (probeZ M i ⊗ₖ I_d)ᴴ = probeZ M i ⊗ₖ I_d
      rw [Matrix.conjTranspose_kronecker, show I_dᴴ = I_d from Matrix.conjTranspose_one]
      exact congrArg (fun X => X ⊗ₖ I_d) (pauliMat_hermitian _)
    have hYH : (probeY M i ⊗ₖ I_d).IsHermitian := by
      show (probeY M i ⊗ₖ I_d)ᴴ = probeY M i ⊗ₖ I_d
      rw [Matrix.conjTranspose_kronecker, show I_dᴴ = I_d from Matrix.conjTranspose_one]
      exact congrArg (fun X => X ⊗ₖ I_d) (pauliMat_hermitian _)
    have hAH : (I_M ⊗ₖ (A i).mat).IsHermitian := by
      show (I_M ⊗ₖ (A i).mat)ᴴ = I_M ⊗ₖ (A i).mat
      rw [Matrix.conjTranspose_kronecker, show I_Mᴴ = I_M from Matrix.conjTranspose_one, (A i).H]
    have hcommYA : (probeY M i ⊗ₖ I_d) * (I_M ⊗ₖ (A i).mat) =
        (I_M ⊗ₖ (A i).mat) * (probeY M i ⊗ₖ I_d) := by
      simp [I_M, I_d, ← Matrix.mul_kronecker_mul]
    have hc := cov_identity_conserve H ψ hZH hYH hAH (hrel i) hcommYA r
    rw [hc.1, hc.2]
    have hpull : ∀ s : ℝ,
        Complex.I • (H.mat * heis H s (probeY M i ⊗ₖ I_d) -
          heis H s (probeY M i ⊗ₖ I_d) * H.mat) =
        ((2 * u : ℝ) : ℂ) • heis H s (probeX M i ⊗ₖ (A i).mat) := by
      intro s
      rw [heis_comm_H, weakMeasH_comm_probeY]
      unfold heis
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hcongr : ∀ s : ℝ,
        (vecExpVal ψ ((Complex.I • (H.mat * heis H s (probeY M i ⊗ₖ I_d) -
          heis H s (probeY M i ⊗ₖ I_d) * H.mat)) *
          heis H r (I_M ⊗ₖ (A i).mat))).im =
        (2 * u) * (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) *
          heis H r (I_M ⊗ₖ (A i).mat))).im := by
      intro s
      rw [hpull s, Matrix.smul_mul, vecExpVal_smul, Complex.im_ofReal_mul]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul]
    ring
  -- Express `(ω_t).exp_val F - ω.exp_val F` via energy conservation
  have hF_diff :
      (reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F =
      -u * ∑ i : Fin M,
        (vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat))).re := by
    have hFt : (reducedDataState F A u (MState.pure φ) t).exp_val F =
        (vecExpVal ψ (heis H t (I_M ⊗ₖ F.mat))).re := by
      rw [← weakMeasState_exp_val_data]
      unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]
      rfl
    have hF0 : (MState.pure φ).exp_val F = (vecExpVal ψ (I_M ⊗ₖ F.mat)).re := by
      have h0 := (weakMeasState_exp_val_data F A u (MState.pure φ) 0 F).symm
      have hred0 : reducedDataState F A u (MState.pure φ) 0 = MState.pure φ := by
        apply MState.ext_m
        rw [reducedDataState_eq_avg]
        simp only [unitaryEvol_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Fintype.card_fin]
        have h2 : (((1 : ℝ) / (2 ^ M : ℝ) : ℂ) * ((2 : ℂ) ^ M)) = 1 := by
          have h2pos : (2 : ℝ) ^ M ≠ 0 := by positivity
          exact_mod_cast (one_div_mul_cancel h2pos)
        ext x y
        rw [Matrix.smul_apply, Matrix.smul_apply]
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← mul_assoc, h2, one_mul]
      rw [← hred0, h0]
      unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]
      simp [ψ, I_M]
    have hE := congrArg (fun M => (vecExpVal ψ M).re) hH_const
    have hH_split : H.mat = I_M ⊗ₖ F.mat +
        ∑ i : Fin M, (u : ℂ) • (probeZ M i ⊗ₖ (A i).mat) := weakMeasH_eq_sum F A u
    have hheis_H : heis H t H.mat = heis H t (I_M ⊗ₖ F.mat) +
        ∑ i : Fin M, (u : ℂ) • ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat)) := by
      rw [hH_split]
      unfold heis
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Finset.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hprod : probeZ M i ⊗ₖ (A i).mat = (probeZ M i ⊗ₖ I_d) * (I_M ⊗ₖ (A i).mat) := by
        simp [I_M, I_d, ← Matrix.mul_kronecker_mul]
      rw [hprod]
      have hu : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H t)
      calc (unitaryEvol H t)ᴴ * ((probeZ M i ⊗ₖ I_d) * (I_M ⊗ₖ (A i).mat)) * unitaryEvol H t
          = ((unitaryEvol H t)ᴴ * (probeZ M i ⊗ₖ I_d) * unitaryEvol H t) *
            ((unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i).mat) * unitaryEvol H t) := by
            symm
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (unitaryEvol H t) (unitaryEvol H t)ᴴ, hu, Matrix.one_mul]
        _ = (probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat) := by
            change heis H t (probeZ M i ⊗ₖ I_d) * _ = _
            rw [hZ_heis i]; rfl
    have hE_lhs : (vecExpVal ψ (heis H t H.mat)).re =
        (vecExpVal ψ (heis H t (I_M ⊗ₖ F.mat))).re +
        u * ∑ i : Fin M, (vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat))).re := by
      rw [hheis_H, vecExpVal_add, Complex.add_re]
      congr 1
      have hsum_v : vecExpVal ψ (∑ i : Fin M, (u : ℂ) • ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat))) =
          ∑ i : Fin M, (u : ℂ) * vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat)) := by
        simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul]
      rw [hsum_v, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.re_ofReal_mul u _
    have hE_rhs : (vecExpVal ψ H.mat).re = (vecExpVal ψ (I_M ⊗ₖ F.mat)).re := by
      rw [hH_split, vecExpVal_add, Complex.add_re]
      have hsum0 : (vecExpVal ψ (∑ i : Fin M, (u : ℂ) • (probeZ M i ⊗ₖ (A i).mat))).re = 0 := by
        have hsum_v : vecExpVal ψ (∑ i : Fin M, (u : ℂ) • (probeZ M i ⊗ₖ (A i).mat)) =
            ∑ i : Fin M, (u : ℂ) * vecExpVal ψ (probeZ M i ⊗ₖ (A i).mat) := by
          simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
            smul_eq_mul]
        rw [hsum_v, Complex.re_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Complex.re_ofReal_mul]
        have hprod : probeZ M i ⊗ₖ (A i).mat =
            (probeZ M i ⊗ₖ I_d) * heis H 0 (I_M ⊗ₖ (A i).mat) := by
          simp [I_M, I_d, heis_zero, ← Matrix.mul_kronecker_mul]
        rw [hprod, hcov i 0]
        simp
      rw [hsum0, add_zero]
    rw [hFt, hF0]
    linarith [hE, hE_lhs, hE_rhs]
  have hcont_im : ∀ i : Fin M, Continuous (fun s : ℝ =>
      (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im) :=
    fun i => continuous_heis_im_inner H ψ (probeX M i ⊗ₖ (A i).mat) (heis H t (I_M ⊗ₖ (A i).mat))
  rw [hF_diff]
  simp_rw [hcov _ t, ← Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont_im i).intervalIntegrable 0 t)]
  ring

private lemma lem_conservation_field_pure_pt {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (A : Fin M → HermitianMat d ℂ) (u : ℝ) (φ : Ket d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F| ≤
      2 * u ^ 2 *
        (Real.sqrt (∑ i : Fin M, (reducedDataState F A u (MState.pure φ) t).exp_val (A i ^ 2)) *
          ∫ s in (0 : ℝ)..t,
            Real.sqrt (∑ i : Fin M, (reducedDataState F A u (MState.pure φ) s).exp_val (A i ^ 2))) := by
  let H := weakMeasH F A u
  let ψ : EuclideanSpace ℂ (QubitVec M × d) := WithLp.toLp 2 (ketPlusAll M ⊗ᵠ φ).vec
  let I_M : Matrix (QubitVec M) (QubitVec M) ℂ := 1
  let a : ℝ → ℝ := fun r =>
    Real.sqrt (∑ i : Fin M, (reducedDataState F A u (MState.pure φ) r).exp_val (A i ^ 2))
  have ha_cont : Continuous a := by
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
    change Continuous (fun r => Complex.re (((reducedDataState F A u (MState.pure φ) r).m * (A i ^ 2).mat).trace))
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      (continuous_reducedDataState_entry F A u (MState.pure φ) x y).mul continuous_const
  have hcont_im : ∀ i : Fin M, Continuous (fun s : ℝ =>
      (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im) :=
    fun i => continuous_heis_im_inner H ψ (probeX M i ⊗ₖ (A i).mat) (heis H t (I_M ⊗ₖ (A i).mat))
  have hF_int := lem_conservation_field_pure_int F A u φ t
  -- Pointwise Cauchy-Schwarz bound on the integrand `≤ a s * a t`
  have hintegrand : ∀ s : ℝ,
      |∑ i : Fin M,
        (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| ≤
      a s * a t := by
    intro s
    let uvec : Fin M → EuclideanSpace ℂ (QubitVec M × d) := fun i =>
      WithLp.toLp 2 (heis H s (probeX M i ⊗ₖ (A i).mat) *ᵥ ψ.ofLp)
    let vvec : Fin M → EuclideanSpace ℂ (QubitVec M × d) := fun i =>
      WithLp.toLp 2 (heis H t (I_M ⊗ₖ (A i).mat) *ᵥ ψ.ofLp)
    have hu_sq : ∀ i : Fin M, ‖uvec i‖ ^ 2 =
        (reducedDataState F A u (MState.pure φ) s).exp_val (A i ^ 2) := by
      intro i
      have hv := vecExpVal_conjTranspose_mul_self ψ (heis H s (probeX M i ⊗ₖ (A i).mat))
      have hX2 : probeX M i * probeX M i = 1 := pauliMat_sq_one _
      have hXH : (probeX M i)ᴴ = probeX M i := pauliMat_hermitian _
      have hsq : (heis H s (probeX M i ⊗ₖ (A i).mat))ᴴ * heis H s (probeX M i ⊗ₖ (A i).mat) =
          heis H s (I_M ⊗ₖ (A i ^ 2).mat) := by
        unfold heis
        have hu1 : unitaryEvol H s * (unitaryEvol H s)ᴴ = 1 :=
          (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H s)
        calc ((unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (A i).mat) * unitaryEvol H s)ᴴ *
              ((unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (A i).mat) * unitaryEvol H s)
            = (unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (A i).mat)ᴴ *
              (unitaryEvol H s * (unitaryEvol H s)ᴴ) *
              (probeX M i ⊗ₖ (A i).mat) * unitaryEvol H s := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = (unitaryEvol H s)ᴴ * ((probeX M i ⊗ₖ (A i).mat)ᴴ * (probeX M i ⊗ₖ (A i).mat)) *
                unitaryEvol H s := by
              rw [hu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (unitaryEvol H s)ᴴ * (I_M ⊗ₖ (A i ^ 2).mat) * unitaryEvol H s := by
              rw [Matrix.conjTranspose_kronecker, hXH, (A i).H, ← Matrix.mul_kronecker_mul,
                hX2, HermitianMat.mat_pow, sq]
      rw [hsq] at hv
      have hre := congrArg Complex.re hv
      simp only [Complex.ofReal_re] at hre
      rw [← hre, ← weakMeasState_exp_val_data]
      unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]
      rfl
    have hv_sq : ∀ i : Fin M, ‖vvec i‖ ^ 2 =
        (reducedDataState F A u (MState.pure φ) t).exp_val (A i ^ 2) := by
      intro i
      have hv := vecExpVal_conjTranspose_mul_self ψ (heis H t (I_M ⊗ₖ (A i).mat))
      have hsq : (heis H t (I_M ⊗ₖ (A i).mat))ᴴ * heis H t (I_M ⊗ₖ (A i).mat) =
          heis H t (I_M ⊗ₖ (A i ^ 2).mat) := by
        unfold heis
        have hu1 : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 :=
          (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H t)
        calc ((unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i).mat) * unitaryEvol H t)ᴴ *
              ((unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i).mat) * unitaryEvol H t)
            = (unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i).mat)ᴴ *
              (unitaryEvol H t * (unitaryEvol H t)ᴴ) *
              (I_M ⊗ₖ (A i).mat) * unitaryEvol H t := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = (unitaryEvol H t)ᴴ * ((I_M ⊗ₖ (A i).mat)ᴴ * (I_M ⊗ₖ (A i).mat)) *
                unitaryEvol H t := by
              rw [hu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i ^ 2).mat) * unitaryEvol H t := by
              rw [Matrix.conjTranspose_kronecker, show I_Mᴴ = I_M from Matrix.conjTranspose_one, (A i).H,
                ← Matrix.mul_kronecker_mul, Matrix.one_mul, HermitianMat.mat_pow, sq]
      rw [hsq] at hv
      have hre := congrArg Complex.re hv
      simp only [Complex.ofReal_re] at hre
      rw [← hre, ← weakMeasState_exp_val_data]
      unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]
      rfl
    have hterm : ∀ i : Fin M,
        |(vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| ≤
        ‖uvec i‖ * ‖vvec i‖ := by
      intro i
      have hH_u : (heis H s (probeX M i ⊗ₖ (A i).mat))ᴴ = heis H s (probeX M i ⊗ₖ (A i).mat) := by
        have hXH : (probeX M i)ᴴ = probeX M i := pauliMat_hermitian _
        unfold heis
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_kronecker, hXH, (A i).H, Matrix.mul_assoc]
      have hinner : vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) *
          heis H t (I_M ⊗ₖ (A i).mat)) = inner ℂ (uvec i) (vvec i) := by
        rw [vecExpVal_mul, hH_u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hinner]
      calc |(inner ℂ (uvec i) (vvec i)).im| ≤ ‖inner ℂ (uvec i) (vvec i)‖ :=
            Complex.abs_im_le_norm _
        _ ≤ ‖uvec i‖ * ‖vvec i‖ := norm_inner_le_norm _ _
    calc |∑ i : Fin M,
          (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im|
        ≤ ∑ i : Fin M,
          |(vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin M, ‖uvec i‖ * ‖vvec i‖ := Finset.sum_le_sum fun i _ => hterm i
      _ ≤ Real.sqrt (∑ i : Fin M, ‖uvec i‖ ^ 2) * Real.sqrt (∑ i : Fin M, ‖vvec i‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = a s * a t := by simp_rw [hu_sq, hv_sq]; rfl
  rw [hF_int, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * u ^ 2)]
  have habs_int :
      |∫ s in (0 : ℝ)..t, ∑ i : Fin M,
        (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| ≤
      ∫ s in (0 : ℝ)..t, |∑ i : Fin M,
        (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := t) ht.1
        (f := fun s => ∑ i : Fin M,
          (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (((continuous_finsetSum _ fun i _ => hcont_im i).abs).intervalIntegrable 0 t)
    ((ha_cont.mul continuous_const).intervalIntegrable 0 t)
    (fun s _ => hintegrand s)
  simp only [Pi.mul_apply] at hmono
  have hmul_out : ∫ s in (0 : ℝ)..t, a s * a t = a t * ∫ s in (0 : ℝ)..t, a s := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
  rw [hmul_out] at hmono
  have h2u_nn : 0 ≤ 2 * u ^ 2 := by positivity
  nlinarith [habs_int, hmono]

/-- **Lemma A.2 (Part 2 — Field conservation):**
    `|Tr((σ - ω) F)| ≤ u^2 * ∑_i Var_σ(R_i)`. -/
theorem lem_conservation_field {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) (ω : MState d) :
    |(replayState F R u ω).exp_val F - ω.exp_val F| ≤
      u ^ 2 * ∑ i : Fin M,
        ((replayState F R u ω).exp_val (R i ^ 2) -
          ((replayState F R u ω).exp_val (R i)) ^ 2) := by
  -- First prove the uncentered version `|Tr((σ - ω) F)| ≤ u^2 ∑_i Tr(σ A_i^2)` for any `A`.
  have huncentered : ∀ (A : Fin M → HermitianMat d ℂ),
      |(replayState F A u ω).exp_val F - ω.exp_val F| ≤
        u ^ 2 * ∑ i : Fin M, (replayState F A u ω).exp_val (A i ^ 2) := by
    intro A
    -- Pure-state case
    have hpure : ∀ (φ : Ket d),
        |(replayState F A u (MState.pure φ)).exp_val F - (MState.pure φ).exp_val F| ≤
          u ^ 2 * ∑ i : Fin M, (replayState F A u (MState.pure φ)).exp_val (A i ^ 2) := by
      intro φ
      let a : ℝ → ℝ := fun r =>
        Real.sqrt (∑ i : Fin M, (reducedDataState F A u (MState.pure φ) r).exp_val (A i ^ 2))
      have ha_sq_nn : ∀ r : ℝ,
          0 ≤ ∑ i : Fin M, (reducedDataState F A u (MState.pure φ) r).exp_val (A i ^ 2) := by
        intro r
        refine Finset.sum_nonneg fun i _ => MState.exp_val_nonneg _ ?_
        rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
        nth_rw 1 [← (A i).H]
        exact Matrix.posSemidef_conjTranspose_mul_self _
      have ha_cont : Continuous a := by
        refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
        change Continuous (fun r => Complex.re (((reducedDataState F A u (MState.pure φ) r).m * (A i ^ 2).mat).trace))
        refine Complex.continuous_re.comp ?_
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
          (continuous_reducedDataState_entry F A u (MState.pure φ) x y).mul continuous_const
      have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
          |(reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F| ≤
            2 * u ^ 2 * (a t * ∫ s in (0 : ℝ)..t, a s) :=
        fun _ ht => lem_conservation_field_pure_pt F A u φ ht
      -- Integrate `t ∈ [0, 1]` and apply `nonincreasing_stop_work_unif`
      have hcont_F0 : Continuous (fun t : ℝ =>
          (reducedDataState F A u (MState.pure φ) t).exp_val F) := by
        change Continuous (fun t => Complex.re (((reducedDataState F A u (MState.pure φ) t).m * F.mat).trace))
        refine Complex.continuous_re.comp ?_
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
          (continuous_reducedDataState_entry F A u (MState.pure φ) x y).mul continuous_const
      have hcont_F : Continuous (fun t : ℝ =>
          (reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F) :=
        hcont_F0.sub continuous_const
      have hdiff_rep :
          (replayState F A u (MState.pure φ)).exp_val F - (MState.pure φ).exp_val F =
          ∫ t in (0 : ℝ)..1,
            ((reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F) := by
        rw [replayState_exp_val, intervalIntegral.integral_sub
          (hcont_F0.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)]
        simp
      have hA_cont : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, a s) :=
        intervalIntegral.continuous_primitive (fun a' b' => ha_cont.intervalIntegrable a' b') 0
      rw [hdiff_rep]
      have habs_int :
          |∫ t in (0 : ℝ)..1,
            ((reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F)| ≤
          ∫ t in (0 : ℝ)..1,
            |(reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1) zero_le_one
            (f := fun t => (reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (hcont_F.abs.intervalIntegrable 0 1)
        (((continuous_const (y := 2 * u ^ 2)).mul (ha_cont.mul hA_cont)).intervalIntegrable 0 1)
        hpt
      simp only [Pi.mul_apply] at hmono
      rw [intervalIntegral.integral_const_mul] at hmono
      have hstop := nonincreasing_stop_work_unif ha_cont.continuousOn (fun t _ => Real.sqrt_nonneg _)
      have ha_sq_int : ∫ t in (0 : ℝ)..1, a t ^ 2 =
          ∑ i : Fin M, (replayState F A u (MState.pure φ)).exp_val (A i ^ 2) := by
        simp_rw [replayState_exp_val]
        have hint_i : ∀ i : Fin M, IntervalIntegrable
            (fun t => (reducedDataState F A u (MState.pure φ) t).exp_val (A i ^ 2)) volume 0 1 := by
          intro i
          refine Continuous.intervalIntegrable ?_ 0 1
          change Continuous (fun t => Complex.re (((reducedDataState F A u (MState.pure φ) t).m * (A i ^ 2).mat).trace))
          refine Complex.continuous_re.comp ?_
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
            (continuous_reducedDataState_entry F A u (MState.pure φ) x y).mul continuous_const
        rw [← intervalIntegral.integral_finsetSum (fun i _ => hint_i i)]
        refine intervalIntegral.integral_congr fun t _ => Real.sq_sqrt (ha_sq_nn t)
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      have hbound : 2 * u ^ 2 * ∫ t in (0 : ℝ)..1, a t * ∫ s in (0 : ℝ)..t, a s ≤
          u ^ 2 * ∫ t in (0 : ℝ)..1, a t ^ 2 := by
        nlinarith [hstop, hu2]
      rw [ha_sq_int] at hbound
      linarith [habs_int, hmono, hbound]
    -- Extend to mixed `ω` via spectral decomposition
    obtain ⟨p, φ, hp_nn, _, hω_decomp⟩ := mstate_spectral_decomp ω
    have hlin_exp : ∀ (B : HermitianMat d ℂ),
        (replayState F A u ω).exp_val B =
          ∑ k : d, p k * (replayState F A u (MState.pure (φ k))).exp_val B :=
      fun B => replayState_exp_val_spectral F A u ω hω_decomp B
    have hω_lin : ω.exp_val F = ∑ k : d, p k * (MState.pure (φ k)).exp_val F := by
      change Complex.re (ω.m * F.mat).trace = _
      rw [hω_decomp, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rfl
    rw [hlin_exp F, hω_lin, ← Finset.sum_sub_distrib]
    calc |∑ k : d, (p k * (replayState F A u (MState.pure (φ k))).exp_val F -
            p k * (MState.pure (φ k)).exp_val F)|
        ≤ ∑ k : d, |p k * ((replayState F A u (MState.pure (φ k))).exp_val F -
            (MState.pure (φ k)).exp_val F)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun k _ => by ring_nf
      _ = ∑ k : d, p k * |(replayState F A u (MState.pure (φ k))).exp_val F -
            (MState.pure (φ k)).exp_val F| := by
          refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (hp_nn k)]
      _ ≤ ∑ k : d, p k * (u ^ 2 * ∑ i : Fin M,
            (replayState F A u (MState.pure (φ k))).exp_val (A i ^ 2)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpure (φ k)) (hp_nn k)
      _ = u ^ 2 * ∑ i : Fin M, ∑ k : d,
            p k * (replayState F A u (MState.pure (φ k))).exp_val (A i ^ 2) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      _ = u ^ 2 * ∑ i : Fin M, (replayState F A u ω).exp_val (A i ^ 2) := by
          congr 1; refine Finset.sum_congr rfl fun i _ => (hlin_exp (A i ^ 2)).symm
  -- Specialize `A i = R i - m_i • 1` and use `replayState_shift_eq`!
  let m : Fin M → ℝ := fun i => (replayState F R u ω).exp_val (R i)
  have hspec := huncentered (fun i => R i - m i • (1 : HermitianMat d ℂ))
  rw [replayState_shift_eq] at hspec
  refine hspec.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsq : (R i - m i • (1 : HermitianMat d ℂ)) ^ 2 =
      R i ^ 2 - (2 * m i) • R i + (m i ^ 2) • (1 : HermitianMat d ℂ) := by
    ext x y
    simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_add,
      HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hsq]
  change ⟪(replayState F R u ω).M, R i ^ 2 - (2 * m i) • R i + (m i ^ 2) • 1⟫ = _
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have h1 : ⟪(replayState F R u ω).M, (1 : HermitianMat d ℂ)⟫ = 1 := by
    simp
  rw [h1]
  change (replayState F R u ω).exp_val (R i ^ 2) - 2 * m i * m i + m i ^ 2 * 1 =
    (replayState F R u ω).exp_val (R i ^ 2) - m i ^ 2
  ring

/-- Single-qubit `Z`-rotation `exp(-i θ Z) = diag(e^{-i θ}, e^{i θ})`. -/
def rotZ1 (θ : ℝ) : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal ![Complex.exp (-Complex.I * (θ : ℂ)), Complex.exp (Complex.I * (θ : ℂ))]

lemma rotZ1_conj_Y (θ : ℝ) :
    (rotZ1 θ)ᴴ * (Qubit.Y : Matrix Qubit Qubit ℂ) * rotZ1 θ =
      (Real.cos (2 * θ) : ℂ) • (Qubit.Y : Matrix Qubit Qubit ℂ) +
      (Real.sin (2 * θ) : ℂ) • (Qubit.X : Matrix Qubit Qubit ℂ) := by
  ext a b
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) ^ 2 =
      Complex.cos (2 * (θ : ℂ)) + Complex.I * Complex.sin (2 * (θ : ℂ)) := by
    rw [sq, ← Complex.exp_add]
    have harg : Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = (2 * (θ : ℂ)) * Complex.I := by ring
    rw [harg, Complex.exp_mul_I]
    ring
  have hexp_neg : Complex.exp (-(Complex.I * (θ : ℂ))) ^ 2 =
      Complex.cos (2 * (θ : ℂ)) - Complex.I * Complex.sin (2 * (θ : ℂ)) := by
    rw [sq, ← Complex.exp_add]
    have harg : -(Complex.I * (θ : ℂ)) + -(Complex.I * (θ : ℂ)) = (-(2 * (θ : ℂ))) * Complex.I := by ring
    rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have hconj1 : starRingEnd ℂ (Complex.exp (-(Complex.I * (θ : ℂ)))) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hconj2 : starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [← Complex.exp_conj]; simp
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  fin_cases a <;> fin_cases b <;>
    simp [rotZ1, Qubit.X, Qubit.Y, Matrix.mul_apply,
      Fin.sum_univ_two, hconj1, hconj2, ← sq]
  · linear_combination -Complex.I * hexp_pos - Complex.sin (2 * (θ : ℂ)) * hI2
  · linear_combination Complex.I * hexp_neg - Complex.sin (2 * (θ : ℂ)) * hI2

lemma rotZ1_conj_one (θ : ℝ) :
    (rotZ1 θ)ᴴ * (1 : Matrix Qubit Qubit ℂ) * rotZ1 θ = 1 := by
  ext a b
  have h1 : starRingEnd ℂ (Complex.exp (-(Complex.I * (θ : ℂ)))) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
    rw [← Complex.exp_conj]; simp [← Complex.exp_add]
  have h2 : starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_conj]; simp [← Complex.exp_add]
  fin_cases a <;> fin_cases b <;>
    simp [rotZ1, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

/-- **Lemma A.2 (Part 3 — Conditional spin prediction):**
    For `0 ≤ u` and any center `c : Fin M → ℝ`,
    `E[(E[Y_i | Y_{-i}] - sin(2 u c_i))^2] ≤ 4 u^2 Tr(σ (R_i - c_i I)^2)`. -/
theorem lem_conservation_cond_spin {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) {u : ℝ} (hu : 0 ≤ u)
    (ω : MState d) (c : Fin M → ℝ) (i : Fin M) :
    ∑ y_rest : {j : Fin M // j ≠ i} → Qubit,
      probeYOtherProb F R u ω i y_rest *
        (probeYCondMean F R u ω i y_rest - Real.sin (2 * u * c i)) ^ 2 ≤
      4 * u ^ 2 * (replayState F R u ω).exp_val ((R i - c i • (1 : HermitianMat d ℂ)) ^ 2) := by
  let c' : Fin M → ℝ := fun j => if j = i then c i else 0
  let R' : Fin M → HermitianMat d ℂ := fun j => R j - c' j • (1 : HermitianMat d ℂ)
  let θ : ℝ := u * c i
  -- Single-probe diagonal phase unitary `W = diag(exp(-i θ z_i))` linking `weakMeasState F R u`
  -- to the shifted-frame state `weakMeasState F R' u` at `t = 1`.
  let W : Matrix (QubitVec M) (QubitVec M) ℂ :=
    Matrix.diagonal fun z => Complex.exp (-Complex.I * ((θ * qubitSign (z i) : ℝ) : ℂ))
  have hW_entry : ∀ z : QubitVec M,
      W z z = rotZ1 θ (z i) (z i) := by
    intro z
    simp only [W, rotZ1, Matrix.diagonal_apply_eq, qubitSign]
    generalize hb : z i = b; fin_cases b <;> simp
  have hU_rel : unitaryEvol (weakMeasH F R u) 1 =
      (W ⊗ₖ (1 : Matrix d d ℂ)) * unitaryEvol (weakMeasH F R' u) 1 := by
    rw [show unitaryEvol (weakMeasH F R u) 1 = blockDiag (fun z => unitaryEvol (branchH F R u z) 1) from
        unitaryEvol_blockDiag (branchH F R u) 1,
      show unitaryEvol (weakMeasH F R' u) 1 = blockDiag (fun z => unitaryEvol (branchH F R' u z) 1) from
        unitaryEvol_blockDiag (branchH F R' u) 1]
    have hW_blk : W ⊗ₖ (1 : Matrix d d ℂ) =
        blockDiag (fun z => (W z z) • (1 : Matrix d d ℂ)) := by
      ext ⟨z₁, x⟩ ⟨z₂, y⟩
      by_cases hz : z₁ = z₂
      · subst hz; simp [blockDiag, W, Matrix.one_apply]
      · simp [blockDiag, W, hz]
    rw [hW_blk, blockDiag_mul]
    congr 1; funext z
    have hbr : branchH F R u z =
        branchH F R' u z + (θ * qubitSign (z i)) • (1 : HermitianMat d ℂ) := by
      unfold branchH
      ext x y
      simp only [R', c', HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_finset_sum,
        HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.add_apply, Matrix.sub_apply,
        Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, θ, Complex.ofReal_mul]
      have hsub : (∑ j : Fin M, ((u : ℂ) * (qubitSign (z j) : ℂ)) *
          ((R j).mat x y - ((if j = i then c i else 0 : ℝ) : ℂ) * (1 : Matrix d d ℂ) x y)) =
          (∑ j : Fin M, ((u : ℂ) * (qubitSign (z j) : ℂ)) * (R j).mat x y) -
          ((u : ℂ) * (qubitSign (z i) : ℂ)) * (c i : ℂ) * (1 : Matrix d d ℂ) x y := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [mul_assoc]
        · intro j _ hji; simp [hji]
        · simp
      rw [hsub]
      ring
    have hcomm : (branchH F R' u z).mat * ((θ * qubitSign (z i)) • (1 : HermitianMat d ℂ)).mat =
        ((θ * qubitSign (z i)) • (1 : HermitianMat d ℂ)).mat * (branchH F R' u z).mat := by
      simp [HermitianMat.mat_smul]
    rw [hbr, unitaryEvol_add_of_commute _ _ hcomm, unitaryEvol_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    simp [W]
  -- Reduced probe state in the shifted frame at `t = 1`
  let ρ' : MState (QubitVec M) := (weakMeasState F R' u ω 1).traceRight
  have hprobe_exp : ∀ (O : Matrix (QubitVec M) (QubitVec M) ℂ),
      ((weakMeasState F R u ω 1).m * (O ⊗ₖ (1 : Matrix d d ℂ))).trace =
      (ρ'.m * (Wᴴ * O * W)).trace := by
    intro O
    have hstate : (weakMeasState F R u ω 1).m =
        (W ⊗ₖ (1 : Matrix d d ℂ)) * (weakMeasState F R' u ω 1).m * (Wᴴ ⊗ₖ (1 : Matrix d d ℂ)) := by
      simp only [weakMeasState, mstateConj_m, hU_rel, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
    have hcyc : (((W ⊗ₖ (1 : Matrix d d ℂ)) * (weakMeasState F R' u ω 1).m * (Wᴴ ⊗ₖ (1 : Matrix d d ℂ))) *
        (O ⊗ₖ (1 : Matrix d d ℂ))).trace =
        ((weakMeasState F R' u ω 1).m * ((Wᴴ * O * W) ⊗ₖ (1 : Matrix d d ℂ))).trace := by
      have hprod : (Wᴴ ⊗ₖ (1 : Matrix d d ℂ)) * (O ⊗ₖ (1 : Matrix d d ℂ)) * (W ⊗ₖ (1 : Matrix d d ℂ)) =
          (Wᴴ * O * W) ⊗ₖ (1 : Matrix d d ℂ) := by
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      calc (((W ⊗ₖ (1 : Matrix d d ℂ)) * (weakMeasState F R' u ω 1).m * (Wᴴ ⊗ₖ (1 : Matrix d d ℂ))) *
            (O ⊗ₖ (1 : Matrix d d ℂ))).trace
          = (((W ⊗ₖ (1 : Matrix d d ℂ)) * (weakMeasState F R' u ω 1).m) *
            ((Wᴴ ⊗ₖ (1 : Matrix d d ℂ)) * (O ⊗ₖ (1 : Matrix d d ℂ)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (((Wᴴ ⊗ₖ (1 : Matrix d d ℂ)) * (O ⊗ₖ (1 : Matrix d d ℂ))) *
            ((W ⊗ₖ (1 : Matrix d d ℂ)) * (weakMeasState F R' u ω 1).m)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (((Wᴴ ⊗ₖ (1 : Matrix d d ℂ)) * (O ⊗ₖ (1 : Matrix d d ℂ)) * (W ⊗ₖ (1 : Matrix d d ℂ))) *
            (weakMeasState F R' u ω 1).m).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((weakMeasState F R' u ω 1).m * ((Wᴴ * O * W) ⊗ₖ (1 : Matrix d d ℂ))).trace := by
            rw [hprod, Matrix.trace_mul_comm]
    rw [hstate, hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    have htrR : ∀ z₁ z₂ : QubitVec M, ρ'.m z₁ z₂ = ∑ x : d, (weakMeasState F R' u ω 1).m (z₁, x) (z₂, x) :=
      fun _ _ => rfl
    simp_rw [htrR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · simp
  -- Kraus-slice matrices `K y_rest : Matrix Qubit (QubitVec M) ℂ` for each `y_rest`
  let K : ({j : Fin M // j ≠ i} → Qubit) → Matrix Qubit (QubitVec M) ℂ :=
    fun y_rest => Matrix.of fun a z =>
      if z i = a then ∏ j : {j : Fin M // j ≠ i}, star (ketY1 (y_rest j) (z j.1)) else 0
  let B : ({j : Fin M // j ≠ i} → Qubit) → Matrix Qubit Qubit ℂ :=
    fun y_rest => K y_rest * ρ'.m * (K y_rest)ᴴ
  have hK_conj : ∀ (y_rest : {j : Fin M // j ≠ i} → Qubit) (M1 : Matrix Qubit Qubit ℂ)
      (z₁ z₂ : QubitVec M),
      ((K y_rest)ᴴ * M1 * K y_rest) z₁ z₂ =
        M1 (z₁ i) (z₂ i) * ∏ j : {j : Fin M // j ≠ i}, projY1 (y_rest j) (z₁ j.1) (z₂ j.1) := by
    intro y_rest M1 z₁ z₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply]
    have hinner : ∀ b : Qubit,
        (∑ a : Qubit, star (if z₁ i = a then ∏ j : {j : Fin M // j ≠ i}, star (ketY1 (y_rest j) (z₁ j.1)) else 0) * M1 a b) =
        (∏ j : {j : Fin M // j ≠ i}, ketY1 (y_rest j) (z₁ j.1)) * M1 (z₁ i) b := by
      intro b
      rw [Finset.sum_eq_single (z₁ i)]
      · simp [star_prod]
      · intro a _ ha; simp [Ne.symm ha]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single (z₂ i)]
    · simp only [↓reduceIte, projY1, Matrix.of_apply, Finset.prod_mul_distrib]
      ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have hW_projY : ∀ (y_rest : {j : Fin M // j ≠ i} → Qubit) (M1 : Matrix Qubit Qubit ℂ),
      Wᴴ * (Matrix.of fun z₁ z₂ =>
        M1 (z₁ i) (z₂ i) * ∏ j : {j : Fin M // j ≠ i}, projY1 (y_rest j) (z₁ j.1) (z₂ j.1)) * W =
      (K y_rest)ᴴ * ((rotZ1 θ)ᴴ * M1 * rotZ1 θ) * K y_rest := by
    intro y_rest M1
    ext z₁ z₂
    rw [hK_conj]
    have hrot : ((rotZ1 θ)ᴴ * M1 * rotZ1 θ) (z₁ i) (z₂ i) =
        star (rotZ1 θ (z₁ i) (z₁ i)) * M1 (z₁ i) (z₂ i) * rotZ1 θ (z₂ i) (z₂ i) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rotZ1, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (z₂ i)]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single (z₁ i)]
        · simp
        · intro a _ ha; simp [ha]
        · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [hrot]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single z₂]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single z₁]
      · simp only [↓reduceIte]
        rw [← hW_entry z₁, ← hW_entry z₂]
        simp only [W, Matrix.diagonal_apply_eq]
        ring
      · intro a _ ha; simp [ha]
      · simp
    · intro b _ hb; simp [hb]
    · simp
  have hB_trace_id : ∀ (y_rest : {j : Fin M // j ≠ i} → Qubit),
      (B y_rest).trace.re = probeYOtherProb F R u ω i y_rest := by
    intro y_rest
    have hsplit : projYAll M (insertBit i 0 y_rest) + projYAll M (insertBit i 1 y_rest) =
        Matrix.of fun z₁ z₂ =>
          (1 : Matrix Qubit Qubit ℂ) (z₁ i) (z₂ i) *
            ∏ j : {j : Fin M // j ≠ i}, projY1 (y_rest j) (z₁ j.1) (z₂ j.1) := by
      ext z₁ z₂
      simp only [Matrix.add_apply, projYAll, Matrix.of_apply]
      have hfactor : ∀ b : Qubit,
          (∏ j : Fin M, projY1 (insertBit i b y_rest j) (z₁ j) (z₂ j)) =
          projY1 b (z₁ i) (z₂ i) * ∏ j : {j : Fin M // j ≠ i}, projY1 (y_rest j) (z₁ j.1) (z₂ j.1) := by
        intro b
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp [insertBit]
        · refine (Finset.prod_subtype (F := inferInstance) (Finset.univ.erase i) (p := fun j : Fin M => j ≠ i)
            (fun x => by simp)
            (fun j => projY1 (insertBit i b y_rest j) (z₁ j) (z₂ j))).trans ?_
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [insertBit, j.2]
      rw [hfactor 0, hfactor 1, ← add_mul, ← Matrix.add_apply, projY1_sum]
    unfold probeYOtherProb probeYProb
    change (B y_rest).trace.re =
      Complex.re ((weakMeasState F R u ω 1).m * (projYAll M (insertBit i 0 y_rest) ⊗ₖ (1 : Matrix d d ℂ))).trace +
      Complex.re ((weakMeasState F R u ω 1).m * (projYAll M (insertBit i 1 y_rest) ⊗ₖ (1 : Matrix d d ℂ))).trace
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.add_kronecker,
      hsplit, hprobe_exp, hW_projY, rotZ1_conj_one]
    have htr : (B y_rest).trace = (ρ'.m * ((K y_rest)ᴴ * (1 : Matrix Qubit Qubit ℂ) * K y_rest)).trace := by
      unfold B
      rw [Matrix.mul_one, Matrix.trace_mul_cycle, Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm]
    rw [htr]
  have hB_diff : ∀ (y_rest : {j : Fin M // j ≠ i} → Qubit),
      Real.cos (2 * θ) * (B y_rest * (Qubit.Y : Matrix Qubit Qubit ℂ)).trace.re +
        Real.sin (2 * θ) * (B y_rest * (Qubit.X : Matrix Qubit Qubit ℂ)).trace.re =
      probeYProb F R u ω (insertBit i 0 y_rest) - probeYProb F R u ω (insertBit i 1 y_rest) := by
    intro y_rest
    have hsplit : projYAll M (insertBit i 0 y_rest) - projYAll M (insertBit i 1 y_rest) =
        Matrix.of fun z₁ z₂ =>
          (Qubit.Y : Matrix Qubit Qubit ℂ) (z₁ i) (z₂ i) *
            ∏ j : {j : Fin M // j ≠ i}, projY1 (y_rest j) (z₁ j.1) (z₂ j.1) := by
      ext z₁ z₂
      simp only [Matrix.sub_apply, projYAll, Matrix.of_apply]
      have hfactor : ∀ b : Qubit,
          (∏ j : Fin M, projY1 (insertBit i b y_rest j) (z₁ j) (z₂ j)) =
          projY1 b (z₁ i) (z₂ i) * ∏ j : {j : Fin M // j ≠ i}, projY1 (y_rest j) (z₁ j.1) (z₂ j.1) := by
        intro b
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp [insertBit]
        · refine (Finset.prod_subtype (F := inferInstance) (Finset.univ.erase i) (p := fun j : Fin M => j ≠ i)
            (fun x => by simp)
            (fun j => projY1 (insertBit i b y_rest j) (z₁ j) (z₂ j))).trans ?_
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [insertBit, j.2]
      rw [hfactor 0, hfactor 1, ← sub_mul, ← Matrix.sub_apply, projY1_sub]
    have hsub_kron : (projYAll M (insertBit i 0 y_rest) ⊗ₖ (1 : Matrix d d ℂ)) -
        (projYAll M (insertBit i 1 y_rest) ⊗ₖ (1 : Matrix d d ℂ)) =
        (projYAll M (insertBit i 0 y_rest) - projYAll M (insertBit i 1 y_rest)) ⊗ₖ (1 : Matrix d d ℂ) := by
      ext ⟨z₁, x⟩ ⟨z₂, y⟩; simp [Matrix.sub_apply, Matrix.kroneckerMap_apply]; ring
    unfold probeYProb
    change _ =
      Complex.re ((weakMeasState F R u ω 1).m * (projYAll M (insertBit i 0 y_rest) ⊗ₖ (1 : Matrix d d ℂ))).trace -
      Complex.re ((weakMeasState F R u ω 1).m * (projYAll M (insertBit i 1 y_rest) ⊗ₖ (1 : Matrix d d ℂ))).trace
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, hsub_kron,
      hsplit, hprobe_exp, hW_projY, rotZ1_conj_Y]
    have htr : (ρ'.m * ((K y_rest)ᴴ * ((Real.cos (2 * θ) : ℂ) • (Qubit.Y : Matrix Qubit Qubit ℂ) +
        (Real.sin (2 * θ) : ℂ) • (Qubit.X : Matrix Qubit Qubit ℂ)) * K y_rest)).trace =
        (B y_rest * ((Real.cos (2 * θ) : ℂ) • (Qubit.Y : Matrix Qubit Qubit ℂ) +
        (Real.sin (2 * θ) : ℂ) • (Qubit.X : Matrix Qubit Qubit ℂ))).trace := by
      unfold B
      set M2 : Matrix Qubit Qubit ℂ := (Real.cos (2 * θ) : ℂ) • (Qubit.Y : Matrix Qubit Qubit ℂ) +
        (Real.sin (2 * θ) : ℂ) • (Qubit.X : Matrix Qubit Qubit ℂ)
      calc (ρ'.m * ((K y_rest)ᴴ * M2 * K y_rest)).trace
          = (((K y_rest)ᴴ * M2 * K y_rest) * ρ'.m).trace := Matrix.trace_mul_comm _ _
        _ = (((K y_rest)ᴴ * M2) * (K y_rest * ρ'.m)).trace := by simp only [Matrix.mul_assoc]
        _ = ((K y_rest * ρ'.m) * ((K y_rest)ᴴ * M2)).trace := Matrix.trace_mul_comm _ _
        _ = (K y_rest * ρ'.m * (K y_rest)ᴴ * M2).trace := by simp only [Matrix.mul_assoc]
    rw [htr, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  -- Apply `qubit_psd_bloch_bound` to each `B y_rest` and sum over `y_rest`
  have hsum_le :
      ∑ y_rest : {j : Fin M // j ≠ i} → Qubit,
        probeYOtherProb F R u ω i y_rest *
          (probeYCondMean F R u ω i y_rest - Real.sin (2 * u * c i)) ^ 2 ≤
      ∑ y_rest : {j : Fin M // j ≠ i} → Qubit,
        2 * ((B y_rest).trace.re - (B y_rest * (Qubit.X : Matrix Qubit Qubit ℂ)).trace.re) := by
    refine Finset.sum_le_sum fun y_rest _ => ?_
    have hB_psd : (B y_rest).PosSemidef :=
      (HermitianMat.zero_le_iff.mp ρ'.nonneg).mul_mul_conjTranspose_same (K y_rest)
    have hbloch := (qubit_psd_bloch_bound hB_psd (2 * θ)).2
    have h2θ : 2 * θ = 2 * u * c i := by dsimp [θ]; ring
    rw [h2θ] at hbloch
    have hcond : probeYCondMean F R u ω i y_rest =
        if (B y_rest).trace.re = 0 then 0
        else (Real.cos (2 * u * c i) * (B y_rest * (Qubit.Y : Matrix Qubit Qubit ℂ)).trace.re +
              Real.sin (2 * u * c i) * (B y_rest * (Qubit.X : Matrix Qubit Qubit ℂ)).trace.re) /
              (B y_rest).trace.re := by
      unfold probeYCondMean
      rw [← hB_trace_id y_rest, ← h2θ, hB_diff y_rest]
    rw [← hB_trace_id y_rest, hcond]
    exact hbloch
  -- Evaluate the summed RHS = `4 * flipProb F R' u ω i 1`
  have hrhs_eq :
      ∑ y_rest : {j : Fin M // j ≠ i} → Qubit,
        2 * ((B y_rest).trace.re - (B y_rest * (Qubit.X : Matrix Qubit Qubit ℂ)).trace.re) =
      4 * flipProb F R' u ω i 1 := by
    have hsum_K : ∀ (M1 : Matrix Qubit Qubit ℂ),
        ∑ y_rest : {j : Fin M // j ≠ i} → Qubit, (K y_rest)ᴴ * M1 * K y_rest =
        Matrix.of fun z₁ z₂ =>
          M1 (z₁ i) (z₂ i) * ∏ j : {j : Fin M // j ≠ i}, (1 : Matrix Qubit Qubit ℂ) (z₁ j.1) (z₂ j.1) := by
      intro M1
      ext z₁ z₂
      simp only [Matrix.sum_apply, hK_conj, Matrix.of_apply, ← Finset.mul_sum]
      congr 1
      have hprod : (∑ y_rest : {j : Fin M // j ≠ i} → Qubit,
          ∏ j : {j : Fin M // j ≠ i}, projY1 (y_rest j) (z₁ j.1) (z₂ j.1)) =
          ∏ j : {j : Fin M // j ≠ i}, ∑ b : Qubit, projY1 b (z₁ j.1) (z₂ j.1) := by
        simpa [Fintype.piFinset_univ] using
          (Fintype.prod_sum (fun (j : {j : Fin M // j ≠ i}) (b : Qubit) =>
            projY1 b (z₁ j.1) (z₂ j.1))).symm
      rw [hprod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_two, ← Matrix.add_apply, projY1_sum]
    have hsum_1X :
        ∑ y_rest : {j : Fin M // j ≠ i} → Qubit,
          (K y_rest)ᴴ * ((1 : Matrix Qubit Qubit ℂ) - (Qubit.X : Matrix Qubit Qubit ℂ)) * K y_rest =
        (2 : ℂ) • (probeProjMinus M i).mat := by
      rw [hsum_K]
      ext z₁ z₂
      change ((1 : Matrix Qubit Qubit ℂ) (z₁ i) (z₂ i) - (Qubit.X : Matrix Qubit Qubit ℂ) (z₁ i) (z₂ i)) *
          ∏ j : {j : Fin M // j ≠ i}, (1 : Matrix Qubit Qubit ℂ) (z₁ j.1) (z₂ j.1) =
        (2 : ℂ) * (((1 / 2 : ℝ) : ℂ) * ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) z₁ z₂ -
          pauliMat (probePauli M i .X) z₁ z₂))
      have hfactor : ∀ (p : Pauli1),
          (∏ j : Fin M, pauli1Mat (probePauli M i p j) (z₁ j) (z₂ j)) =
          pauli1Mat p (z₁ i) (z₂ i) *
            ∏ j : {j : Fin M // j ≠ i}, (1 : Matrix Qubit Qubit ℂ) (z₁ j.1) (z₂ j.1) := by
        intro p
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp [probePauli]
        · refine (Finset.prod_subtype (F := inferInstance) (Finset.univ.erase i) (p := fun j : Fin M => j ≠ i)
            (fun x => by simp)
            (fun j => pauli1Mat (probePauli M i p j) (z₁ j) (z₂ j))).trans ?_
          refine Finset.prod_congr rfl fun j _ => by simp [probePauli, j.2, pauli1Mat]
      have hI : (1 : Matrix (QubitVec M) (QubitVec M) ℂ) z₁ z₂ =
          (1 : Matrix Qubit Qubit ℂ) (z₁ i) (z₂ i) *
            ∏ j : {j : Fin M // j ≠ i}, (1 : Matrix Qubit Qubit ℂ) (z₁ j.1) (z₂ j.1) := by
        have hI' := hfactor .I
        have hpauliI : ∀ a b, (∏ j : Fin M, pauli1Mat (probePauli M i .I j) (a j) (b j)) =
            (1 : Matrix (QubitVec M) (QubitVec M) ℂ) a b := by
          intro a b
          by_cases hab : a = b
          · subst hab; simp [probePauli, pauli1Mat]
          · simp only [Matrix.one_apply, hab, ↓reduceIte]
            have hex : ∃ j, a j ≠ b j := by by_contra h; push Not at h; exact hab (funext h)
            rcases hex with ⟨j, hj⟩
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [probePauli, pauli1Mat, hj])
        rw [← hpauliI, hI']; rfl
      rw [hI, pauliMat_apply, hfactor .X]
      simp only [pauli1Mat]
      push_cast; ring
    have htr_term : ∀ y_rest : {j : Fin M // j ≠ i} → Qubit,
        (B y_rest).trace.re - (B y_rest * (Qubit.X : Matrix Qubit Qubit ℂ)).trace.re =
        (ρ'.m * ((K y_rest)ᴴ * ((1 : Matrix Qubit Qubit ℂ) - (Qubit.X : Matrix Qubit Qubit ℂ)) * K y_rest)).trace.re := by
      intro y_rest
      rw [← Complex.sub_re, ← Matrix.trace_sub]
      congr 1
      have h1 : B y_rest - B y_rest * (Qubit.X : Matrix Qubit Qubit ℂ) =
          B y_rest * ((1 : Matrix Qubit Qubit ℂ) - (Qubit.X : Matrix Qubit Qubit ℂ)) := by
        rw [Matrix.mul_sub, Matrix.mul_one]
      rw [h1]
      unfold B
      calc (K y_rest * ρ'.m * (K y_rest)ᴴ * ((1 : Matrix Qubit Qubit ℂ) - (Qubit.X : Matrix Qubit Qubit ℂ))).trace
          = ((K y_rest * ρ'.m) * ((K y_rest)ᴴ * ((1 : Matrix Qubit Qubit ℂ) - (Qubit.X : Matrix Qubit Qubit ℂ)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (((K y_rest)ᴴ * ((1 : Matrix Qubit Qubit ℂ) - (Qubit.X : Matrix Qubit Qubit ℂ))) * (K y_rest * ρ'.m)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (((K y_rest)ᴴ * ((1 : Matrix Qubit Qubit ℂ) - (Qubit.X : Matrix Qubit Qubit ℂ)) * K y_rest) * ρ'.m).trace := by
            simp only [Matrix.mul_assoc]
        _ = (ρ'.m * ((K y_rest)ᴴ * ((1 : Matrix Qubit Qubit ℂ) - (Qubit.X : Matrix Qubit Qubit ℂ)) * K y_rest)).trace :=
            Matrix.trace_mul_comm _ _
    simp_rw [htr_term, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
      hsum_1X, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, Complex.re_ofReal_mul]
    have hflip_eq : (ρ'.m * (probeProjMinus M i).mat).trace.re = flipProb F R' u ω i 1 := by
      unfold flipProb
      change (ρ'.m * (probeProjMinus M i).mat).trace.re =
        RCLike.re ((weakMeasState F R' u ω 1).m * ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ))).trace
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      have htrR : ∀ z₁ z₂ : QubitVec M, ρ'.m z₁ z₂ = ∑ x : d, (weakMeasState F R' u ω 1).m (z₁, x) (z₂, x) :=
        fun _ _ => rfl
      simp_rw [htrR, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx]
      · simp
    rw [hflip_eq]; ring
  have hflip := frame_flip_bound F R' hu ω i zero_le_one le_rfl
  rw [replayState_shift_eq] at hflip
  have hR'i : R' i = R i - c i • (1 : HermitianMat d ℂ) := by simp [R', c']
  rw [hR'i] at hflip
  linarith [hsum_le, hrhs_eq, hflip]

open scoped Matrix.Norms.L2Operator in
/-- **Lemma A.2 (`lem:conservation` / `lem:unread` — Readout and replay):**
    Combines all four clauses of Lemma A.2 for `H = I ⊗ F + u ∑_i Z_i ⊗ R_i` with `‖R_i‖ ≤ 1/2`:
    1. Readout bias `|h_i - m_i| ≤ (u^2 / 2) Tr(σ R_i^2)`,
    2. Field conservation `|Tr((σ - ω) F)| ≤ u^2 ∑_i Var_σ(R_i)`,
    3. Conditional spin prediction `E[(E[Y_i | Y_{-i}] - sin(2 u c_i))^2] ≤ 4 u^2 Tr(σ (R_i - c_i I)^2)`,
    4. Classical randomized replay identity for `σ = ∫_0^1 ω_t dt`. -/
theorem lem_conservation {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) {u : ℝ} (hu : 0 < u)
    (hR_norm : ∀ i, ‖(R i).mat‖ ≤ 1 / 2)
    (ω : MState d) (c : Fin M → ℝ) :
    (∀ i : Fin M,
      |probeYMean F R u ω i / (2 * u) - (replayState F R u ω).exp_val (R i)| ≤
        (u ^ 2 / 2) * (replayState F R u ω).exp_val (R i ^ 2)) ∧
    (|(replayState F R u ω).exp_val F - ω.exp_val F| ≤
      u ^ 2 * ∑ i : Fin M,
        ((replayState F R u ω).exp_val (R i ^ 2) -
          ((replayState F R u ω).exp_val (R i)) ^ 2)) ∧
    (∀ i : Fin M,
      ∑ y_rest : {j : Fin M // j ≠ i} → Qubit,
        probeYOtherProb F R u ω i y_rest *
          (probeYCondMean F R u ω i y_rest - Real.sin (2 * u * c i)) ^ 2 ≤
        4 * u ^ 2 * (replayState F R u ω).exp_val ((R i - c i • (1 : HermitianMat d ℂ)) ^ 2)) ∧
    (∀ x y : d,
      (replayState F R u ω).m x y =
        ∫ t in (0 : ℝ)..1,
          (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) *
            ∑ z : QubitVec M,
              (unitaryEvol (branchH F R u z) t * ω.m *
                (unitaryEvol (branchH F R u z) t)ᴴ) x y) :=
  ⟨fun i => lem_conservation_readout_bias F R hu ω i (hR_norm i),
   lem_conservation_field F R u ω,
   fun i => lem_conservation_cond_spin F R hu.le ω c i,
   fun x y => replayState_classical_identity F R u ω x y⟩

/-! ## 4. Loss Conserved by Both Pulses & Lemma A.3 (`lem_update`) -/

/-- State-weighted real inner product on operator lists:
    `(U, V) = ∑_i Re Tr(ρ U_i† V_i)`. -/
def opInner {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U V : Fin M → Matrix d d ℂ) : ℝ :=
  ∑ i : Fin M, (ρ.m * (U i)ᴴ * V i).trace.re

/-- Squared operator norm `‖U‖^2 = (U, U) = ∑_i Re Tr(ρ U_i† U_i)`. -/
def opNormSq {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U : Fin M → Matrix d d ℂ) : ℝ :=
  opInner ρ U U

lemma opInner_symm {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U V : Fin M → Matrix d d ℂ) :
    opInner ρ U V = opInner ρ V U := by
  unfold opInner
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconj : (ρ.m * (U i)ᴴ * V i).trace = star ((ρ.m * (V i)ᴴ * U i).trace) := by
    have hρH : ρ.mᴴ = ρ.m := ρ.M.H
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρH]
    calc (ρ.m * (U i)ᴴ * V i).trace = (V i * (ρ.m * (U i)ᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = ((V i * ρ.m) * (U i)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((U i)ᴴ * (V i * ρ.m)).trace := Matrix.trace_mul_comm _ _
  rw [hconj, Complex.star_def, Complex.conj_re]

lemma opInner_add_left {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U₁ U₂ V : Fin M → Matrix d d ℂ) :
    opInner ρ (fun i => U₁ i + U₂ i) V = opInner ρ U₁ V + opInner ρ U₂ V := by
  unfold opInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
    Complex.add_re]

lemma opInner_add_right {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U V₁ V₂ : Fin M → Matrix d d ℂ) :
    opInner ρ U (fun i => V₁ i + V₂ i) = opInner ρ U V₁ + opInner ρ U V₂ := by
  rw [opInner_symm, opInner_add_left, opInner_symm ρ V₁, opInner_symm ρ V₂]

lemma opInner_sub_left {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U₁ U₂ V : Fin M → Matrix d d ℂ) :
    opInner ρ (fun i => U₁ i - U₂ i) V = opInner ρ U₁ V - opInner ρ U₂ V := by
  unfold opInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
    Complex.sub_re]

lemma opInner_sub_right {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U V₁ V₂ : Fin M → Matrix d d ℂ) :
    opInner ρ U (fun i => V₁ i - V₂ i) = opInner ρ U V₁ - opInner ρ U V₂ := by
  rw [opInner_symm, opInner_sub_left, opInner_symm ρ V₁, opInner_symm ρ V₂]

lemma opInner_zero_left {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (V : Fin M → Matrix d d ℂ) :
    opInner ρ (fun _ => 0) V = 0 := by
  simp [opInner]

lemma opNormSq_add {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U V : Fin M → Matrix d d ℂ) :
    opNormSq ρ (fun i => U i + V i) =
      opNormSq ρ U + 2 * opInner ρ U V + opNormSq ρ V := by
  unfold opNormSq
  rw [opInner_add_left, opInner_add_right, opInner_add_right, opInner_symm ρ V U]
  ring

lemma opNormSq_sub {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U V : Fin M → Matrix d d ℂ) :
    opNormSq ρ (fun i => U i - V i) =
      opNormSq ρ U - 2 * opInner ρ U V + opNormSq ρ V := by
  unfold opNormSq
  rw [opInner_sub_left, opInner_sub_right, opInner_sub_right, opInner_symm ρ V U]
  ring

lemma opNormSq_nonneg {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U : Fin M → Matrix d d ℂ) :
    0 ≤ opNormSq ρ U := by
  unfold opNormSq opInner
  refine Finset.sum_nonneg fun i _ => ?_
  let B : HermitianMat d ℂ := ⟨(U i)ᴴ * U i, by
    show ((U i)ᴴ * U i)ᴴ = (U i)ᴴ * U i
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]⟩
  have hB : 0 ≤ B := by
    rw [HermitianMat.zero_le_iff]
    exact Matrix.posSemidef_conjTranspose_mul_self (U i)
  have hexp := MState.exp_val_nonneg ρ hB
  change 0 ≤ (ρ.m * ((U i)ᴴ * U i)).trace.re at hexp
  rwa [← Matrix.mul_assoc] at hexp

/-- Register intrinsic variance `J(t) = ∑_i ⟨D_i(t) - A_i(t)^2⟩` (`eq:register-loss`). -/
def registerJ {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (A D : Fin M → HermitianMat d ℂ)
    (ρ : MState d) (t : ℝ) : ℝ :=
  ∑ i : Fin M,
    (ρ.m * (heis H t (D i).mat - heis H t (A i).mat * heis H t (A i).mat)).trace.re

/-- Register prediction loss `L(t, c) = J(t) + ‖A(t) - c‖^2` (`eq:register-loss`). -/
def registerLoss {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (A D : Fin M → HermitianMat d ℂ)
    (ρ : MState d) (t : ℝ) (c : Fin M → Matrix d d ℂ) : ℝ :=
  registerJ H A D ρ t + opNormSq ρ (fun i => heis H t (A i).mat - c i)

/-- **Control-work identity (`eq:control-work`):**
    If `H = κ ∑_i (C_i A_i + A_i C_i - D_i) + α I` (`κ ≠ 0`) with Hermitian controls `C_i`
    commuting with `H`, then for every time `t` and every fixed operator or scalar prediction `c`:
    `L(t, c) - L(0, c) = 2 (C - c, A(t) - A(0))`. -/
theorem control_work_identity {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (A D C : Fin M → HermitianMat d ℂ)
    {κ α : ℝ} (hκ : κ ≠ 0)
    (hH_form : H.mat = (κ : ℂ) • (∑ i : Fin M, ((C i).mat * (A i).mat + (A i).mat * (C i).mat - (D i).mat)) +
      (α : ℂ) • (1 : Matrix d d ℂ))
    (hC_comm : ∀ i : Fin M, (C i).mat * H.mat = H.mat * (C i).mat)
    (ρ : MState d) (c : Fin M → Matrix d d ℂ) (t : ℝ) :
    registerLoss H A D ρ t c - registerLoss H A D ρ 0 c =
      2 * opInner ρ (fun i => (C i).mat - c i) (fun i => heis H t (A i).mat - (A i).mat) := by
  -- First show `heis H t (C i).mat = (C i).mat` since `C i` commutes with `H`
  have hC_heis : ∀ i : Fin M, heis H t (C i).mat = (C i).mat := by
    intro i
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
    let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
    have hderiv : ∀ s : ℝ, HasDerivAt (fun r => heis H r (C i).mat) 0 s := by
      intro s
      have hd := heis_deriv H s (C i).mat
      refine hd.congr_deriv ?_
      have hcomm_H : unitaryEvol H s * H.mat = H.mat * unitaryEvol H s := unitaryEvol_comm_H H s
      have hcomm_H' : (unitaryEvol H s)ᴴ * H.mat = H.mat * (unitaryEvol H s)ᴴ := by
        rw [unitaryEvol_conjTranspose]; exact unitaryEvol_comm_H H (-s)
      unfold heis
      have h1 : H.mat * ((unitaryEvol H s)ᴴ * (C i).mat * unitaryEvol H s) =
          (unitaryEvol H s)ᴴ * (H.mat * (C i).mat) * unitaryEvol H s := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc H.mat (unitaryEvol H s)ᴴ, ← hcomm_H', Matrix.mul_assoc]
      have h2 : ((unitaryEvol H s)ᴴ * (C i).mat * unitaryEvol H s) * H.mat =
          (unitaryEvol H s)ᴴ * ((C i).mat * H.mat) * unitaryEvol H s := by
        simp only [Matrix.mul_assoc, hcomm_H]
      rw [h1, h2, hC_comm i, sub_self, smul_zero]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv s) (continuous_const.intervalIntegrable 0 t)
    simp only [intervalIntegral.integral_zero, heis_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  -- Show `registerLoss H A D ρ t (fun i => (C i).mat) = registerLoss H A D ρ 0 (fun i => (C i).mat)`
  have hLC_const :
      registerLoss H A D ρ t (fun i => (C i).mat) =
        registerLoss H A D ρ 0 (fun i => (C i).mat) := by
    have hexpand : ∀ r : ℝ,
        registerLoss H A D ρ r (fun i => (C i).mat) =
          opNormSq ρ (fun i => (C i).mat) -
          (ρ.m * (∑ i : Fin M,
            ((C i).mat * heis H r (A i).mat + heis H r (A i).mat * (C i).mat -
              heis H r (D i).mat))).trace.re := by
      intro r
      unfold registerLoss registerJ opNormSq opInner
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hArH : (heis H r (A i).mat)ᴴ = heis H r (A i).mat := by
        unfold heis
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, (A i).H, Matrix.mul_assoc]
      rw [Matrix.conjTranspose_sub, hArH, (C i).H]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re, Matrix.mul_assoc]
      ring
    have hsum_heis :
        ∑ i : Fin M, ((C i).mat * heis H t (A i).mat + heis H t (A i).mat * (C i).mat - heis H t (D i).mat) =
        heis H t (∑ i : Fin M, ((C i).mat * (A i).mat + (A i).mat * (C i).mat - (D i).mat)) := by
      have hu : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H t)
      have hmul : ∀ X Y : Matrix d d ℂ, heis H t (X * Y) = heis H t X * heis H t Y := by
        intro X Y
        unfold heis
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (unitaryEvol H t) (unitaryEvol H t)ᴴ, hu, Matrix.one_mul]
      unfold heis
      simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_add, Matrix.add_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (unitaryEvol H t)ᴴ * ((C i).mat * (A i).mat) * unitaryEvol H t =
          (C i).mat * heis H t (A i).mat := by
        change heis H t ((C i).mat * (A i).mat) = _
        rw [hmul, hC_heis i]
      have h2 : (unitaryEvol H t)ᴴ * ((A i).mat * (C i).mat) * unitaryEvol H t =
          heis H t (A i).mat * (C i).mat := by
        change heis H t ((A i).mat * (C i).mat) = _
        rw [hmul, hC_heis i]
      rw [h1, h2]
      rfl
    have hsum_const :
        heis H t (∑ i : Fin M, ((C i).mat * (A i).mat + (A i).mat * (C i).mat - (D i).mat)) =
        ∑ i : Fin M, ((C i).mat * (A i).mat + (A i).mat * (C i).mat - (D i).mat) := by
      have hu' : (unitaryEvol H t)ᴴ * unitaryEvol H t = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary H t)
      have hH_const : heis H t H.mat = H.mat := by
        unfold heis
        rw [Matrix.mul_assoc, ← unitaryEvol_comm_H H t, ← Matrix.mul_assoc, hu', Matrix.one_mul]
      have h1_const : heis H t (1 : Matrix d d ℂ) = 1 := by
        unfold heis
        rw [Matrix.mul_one, hu']
      have hsolve : ∑ i : Fin M, ((C i).mat * (A i).mat + (A i).mat * (C i).mat - (D i).mat) =
          ((κ⁻¹ : ℝ) : ℂ) • (H.mat - (α : ℂ) • (1 : Matrix d d ℂ)) := by
        rw [hH_form, add_sub_cancel_right, smul_smul]
        have hκc : ((κ⁻¹ : ℝ) : ℂ) * (κ : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hκ
        rw [hκc, one_smul]
      rw [hsolve]
      unfold heis
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
      change ((κ⁻¹ : ℝ) : ℂ) • (heis H t H.mat - (α : ℂ) • heis H t 1) = _
      rw [hH_const, h1_const]
    have hM_eq :
        ∑ i : Fin M, ((C i).mat * heis H t (A i).mat + heis H t (A i).mat * (C i).mat - heis H t (D i).mat) =
        ∑ i : Fin M, ((C i).mat * heis H 0 (A i).mat + heis H 0 (A i).mat * (C i).mat - heis H 0 (D i).mat) := by
      rw [hsum_heis, hsum_const]
      simp only [heis_zero]
    rw [hexpand t, hexpand 0]
    exact congrArg (fun M => opNormSq ρ (fun i => (C i).mat) - (ρ.m * M).trace.re) hM_eq
  -- Expand `L(r, c) - L(r, C)` at `r = t` and `r = 0`
  have hdiff : ∀ r : ℝ,
      registerLoss H A D ρ r c - registerLoss H A D ρ r (fun i => (C i).mat) =
        opNormSq ρ (fun i => (C i).mat - c i) +
        2 * opInner ρ (fun i => (C i).mat - c i) (fun i => heis H r (A i).mat - (C i).mat) := by
    intro r
    unfold registerLoss
    have hsplit : (fun i => heis H r (A i).mat - c i) =
        fun i => (heis H r (A i).mat - (C i).mat) + ((C i).mat - c i) := by
      funext i; abel
    rw [hsplit, opNormSq_add, opInner_symm ρ (fun i => heis H r (A i).mat - (C i).mat)]
    ring
  have hsub_inner :
      opInner ρ (fun i => (C i).mat - c i) (fun i => heis H t (A i).mat - (C i).mat) -
      opInner ρ (fun i => (C i).mat - c i) (fun i => heis H 0 (A i).mat - (C i).mat) =
      opInner ρ (fun i => (C i).mat - c i) (fun i => heis H t (A i).mat - (A i).mat) := by
    rw [← opInner_sub_right]
    congr 1; funext i; simp only [heis_zero]; abel
  calc registerLoss H A D ρ t c - registerLoss H A D ρ 0 c
      = (registerLoss H A D ρ t c - registerLoss H A D ρ t (fun i => (C i).mat)) -
        (registerLoss H A D ρ 0 c - registerLoss H A D ρ 0 (fun i => (C i).mat)) := by
        rw [hLC_const]; ring
    _ = 2 * opInner ρ (fun i => (C i).mat - c i) (fun i => heis H t (A i).mat - (A i).mat) := by
        rw [hdiff t, hdiff 0]
        linear_combination 2 * hsub_inner

/-- Scalar running average `t⁻¹ ∫_0^t f(s) ds` extended continuously to `t = 0` by `f 0`. -/
def avgScalar (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t = 0 then f 0 else ((t⁻¹ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t, f s

lemma continuous_avgScalar {f : ℝ → ℂ} (hf : Continuous f) : Continuous (avgScalar f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : t₀ = 0
  · subst ht₀
    have hderiv0 : HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..s, f r) (f 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 0)
        (hf.stronglyMeasurableAtFilter volume (nhds 0)) hf.continuousAt
    have htend := hasDerivAt_iff_tendsto_slope_zero.mp hderiv0
    rw [Metric.continuousAt_iff]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ, hδ, hball⟩ := htend ε hε
    refine ⟨δ, hδ, fun t ht => ?_⟩
    by_cases ht0 : t = 0
    · subst ht0; simpa [avgScalar] using hε
    · have hmem : t ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := ht0
      have h1 := hball hmem ht
      have heq : t⁻¹ • ((∫ r in (0 : ℝ)..(0 + t), f r) - ∫ r in (0 : ℝ)..0, f r) = avgScalar f t := by
        simp [avgScalar, ht0, Complex.real_smul]
      simpa [avgScalar, ht0, heq] using h1
  · have hprim : Continuous (fun s : ℝ => ∫ r in (0 : ℝ)..s, f r) :=
      intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
    have hcont : ContinuousAt (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ) * ∫ r in (0 : ℝ)..s, f r) t₀ :=
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_inv₀ ht₀)).mul hprim.continuousAt
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds ht₀] with s hs
    simp [avgScalar, hs]

lemma hasDerivAt_avgScalar {f : ℝ → ℂ} (hf : Continuous f) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (avgScalar f) (((t⁻¹ : ℝ) : ℂ) * (f t - avgScalar f t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ)) (((-(t ^ 2)⁻¹ : ℝ) : ℂ)) t := by
    have hinv := hasDerivAt_inv ht
    change HasDerivAt (Complex.ofRealCLM ∘ fun s : ℝ => s⁻¹) _ t
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hinv
  have h2 : HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..s, f r) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter volume (nhds t)) hf.continuousAt
  have hprod := h1.mul h2
  have heq : (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ) * ∫ r in (0 : ℝ)..s, f r) =ᶠ[nhds t] avgScalar f := by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    simp [avgScalar, hs]
  refine (hprod.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  simp only [avgScalar, ht, ↓reduceIte]
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  push_cast
  field_simp [htc]
  ring

/-- Operator-list running average `m_t = t^{-1} ∫_0^t x(s) ds` (continuous at `t = 0` with `m_0 = x(0)`). -/
def runningAvg {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (x : ℝ → Fin M → Matrix d d ℂ) (t : ℝ) : Fin M → Matrix d d ℂ :=
  fun i => Matrix.of fun a b => avgScalar (fun s => x s i a b) t

lemma hasDerivAt_opNormSq {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) {U U' : ℝ → Fin M → Matrix d d ℂ} {t : ℝ}
    (hU : ∀ i a b, HasDerivAt (fun s => U s i a b) (U' t i a b) t) :
    HasDerivAt (fun s => opNormSq ρ (U s)) (2 * opInner ρ (U' t) (U t)) t := by
  have hfun : (fun s => opNormSq ρ (U s)) =
      fun s => ∑ i : Fin M, ∑ a : d, ∑ b : d, ∑ k : d,
        (ρ.m a k * star (U s i b k) * U s i b a).re := by
    funext s
    unfold opNormSq opInner
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Finset.sum_mul]
  rw [hfun]
  have hterm : ∀ i a b k,
      HasDerivAt (fun s => (ρ.m a k * star (U s i b k) * U s i b a).re)
        ((ρ.m a k * star (U' t i b k) * U t i b a).re +
          (ρ.m a k * star (U t i b k) * U' t i b a).re) t := by
    intro i a b k
    have hc : HasDerivAt (fun s => star (U s i b k)) (star (U' t i b k)) t := by
      change HasDerivAt ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ fun s => U s i b k) _ t
      simpa [Complex.star_def] using (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hU i b k)
    have hmul := (hc.const_mul (ρ.m a k)).mul (hU i b a)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmul
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.add_re]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm i a b k
  refine hsum.congr_deriv ?_
  have hexp : ∀ V W : Fin M → Matrix d d ℂ,
      opInner ρ V W = ∑ i : Fin M, ∑ a : d, ∑ b : d, ∑ k : d,
        (ρ.m a k * star (V i b k) * W i b a).re := by
    intro V W
    unfold opInner
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Finset.sum_mul]
  have hsym := opInner_symm ρ (U' t) (U t)
  simp only [Finset.sum_add_distrib]
  rw [← hexp (U' t) (U t), ← hexp (U t) (U' t), ← hsym]
  ring

/-- **Loss-saving derivative identity (`app_measurement.tex` L199–200):**
    Under the projection condition `(A(t) - x(t), m_t - c) = 0`, for every `t > 0`:
    `d/dt (t ‖m_t - c‖^2) = L(t, c) - L(t, m_t)`. -/
theorem loss_saving_identity {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (A D : Fin M → HermitianMat d ℂ)
    (ρ : MState d) (x : ℝ → Fin M → Matrix d d ℂ)
    (hx_cont : ∀ i a b, Continuous (fun s => x s i a b))
    (c : Fin M → Matrix d d ℂ) {t : ℝ} (ht : t ≠ 0)
    (hproj : opInner ρ (fun i => heis H t (A i).mat - x t i) (fun i => runningAvg x t i - c i) = 0) :
    HasDerivAt (fun s => s * opNormSq ρ (fun i => runningAvg x s i - c i))
      (registerLoss H A D ρ t c - registerLoss H A D ρ t (runningAvg x t)) t := by
  let U : ℝ → Fin M → Matrix d d ℂ := fun s i => runningAvg x s i - c i
  let U' : ℝ → Fin M → Matrix d d ℂ := fun s i =>
    ((s⁻¹ : ℝ) : ℂ) • (x s i - runningAvg x s i)
  have hU_deriv : ∀ i a b, HasDerivAt (fun s => U s i a b) (U' t i a b) t := by
    intro i a b
    have havg := hasDerivAt_avgScalar (hx_cont i a b) ht
    have hsub := havg.sub_const (c i a b)
    simpa [U, U', runningAvg] using hsub
  have hN_deriv := hasDerivAt_opNormSq ρ hU_deriv
  have hprod := (hasDerivAt_id t).mul hN_deriv
  refine hprod.congr_deriv ?_
  have hscale : t * (2 * opInner ρ (U' t) (U t)) =
      2 * opInner ρ (fun i => x t i - runningAvg x t i) (U t) := by
    have hpull : opInner ρ (U' t) (U t) =
        t⁻¹ * opInner ρ (fun i => x t i - runningAvg x t i) (U t) := by
      unfold opInner U'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hpull]
    have : t * (2 * (t⁻¹ * opInner ρ (fun i => x t i - runningAvg x t i) (U t))) =
        (t * t⁻¹) * (2 * opInner ρ (fun i => x t i - runningAvg x t i) (U t)) := by ring
    rw [this, mul_inv_cancel₀ ht, one_mul]
  have hsaving : registerLoss H A D ρ t c - registerLoss H A D ρ t (runningAvg x t) =
      opNormSq ρ (U t) + 2 * opInner ρ (fun i => x t i - runningAvg x t i) (U t) := by
    unfold registerLoss
    have hsplit : (fun i => heis H t (A i).mat - c i) =
        fun i => (heis H t (A i).mat - runningAvg x t i) + U t i := by
      funext i; dsimp [U]; abel
    rw [hsplit, opNormSq_add]
    have hsplit2 : (fun i => heis H t (A i).mat - runningAvg x t i) =
        fun i => (heis H t (A i).mat - x t i) + (x t i - runningAvg x t i) := by
      funext i; abel
    rw [hsplit2, opInner_add_left, hproj, zero_add]
    ring
  simp only [id_eq, one_mul]
  linarith [hscale, hsaving]

/-- **Lemma A.3 (`lem:update` — Loss after a pulse, singularity-free `u ∈ [0, 1]` parameterization):**
    For `0 < λ ≤ 1`, `t(u) = u ^ (1 / λ)` (`u` uniform on `[0, 1]`), and any continuous `x`
    satisfying `(A(t) - x(t), m_t - c) = 0`:
    `E_u[L(t(u), m_{t(u)})] + λ ‖m_1 - c‖^2 + (1 - λ) E_u[‖m_{t(u)} - c‖^2]`
    `= L(0, c) + 2 E_u[(C - c, A(t(u)) - A(0))]`. -/
theorem lem_update {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (A D C : Fin M → HermitianMat d ℂ)
    {κ α lam : ℝ} (hκ : κ ≠ 0) (hlam_pos : 0 < lam)
    (hH_form : H.mat = (κ : ℂ) • (∑ i : Fin M, ((C i).mat * (A i).mat + (A i).mat * (C i).mat - (D i).mat)) +
      (α : ℂ) • (1 : Matrix d d ℂ))
    (hC_comm : ∀ i : Fin M, (C i).mat * H.mat = H.mat * (C i).mat)
    (ρ : MState d) (x : ℝ → Fin M → Matrix d d ℂ)
    (hx_cont : ∀ i a b, Continuous (fun s => x s i a b))
    (c : Fin M → Matrix d d ℂ)
    (hproj : ∀ t ∈ Icc (0 : ℝ) 1,
      opInner ρ (fun i => heis H t (A i).mat - x t i) (fun i => runningAvg x t i - c i) = 0) :
    (∫ u in (0 : ℝ)..1, registerLoss H A D ρ (u ^ (1 / lam)) (runningAvg x (u ^ (1 / lam)))) +
      lam * opNormSq ρ (fun i => runningAvg x 1 i - c i) +
      (1 - lam) * (∫ u in (0 : ℝ)..1, opNormSq ρ (fun i => runningAvg x (u ^ (1 / lam)) i - c i)) =
    registerLoss H A D ρ 0 c +
      2 * ∫ u in (0 : ℝ)..1,
        opInner ρ (fun i => (C i).mat - c i) (fun i => heis H (u ^ (1 / lam)) (A i).mat - (A i).mat) := by
  let tpow : ℝ → ℝ := fun u => u ^ (1 / lam)
  let N : ℝ → ℝ := fun t => opNormSq ρ (fun i => runningAvg x t i - c i)
  have h1lam_pos : 0 < 1 / lam := div_pos zero_lt_one hlam_pos
  have htpow_cont : ContinuousOn tpow (Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ => Or.inr h1lam_pos.le
  have htpow_mem : ∀ u ∈ Icc (0 : ℝ) 1, tpow u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨Real.rpow_nonneg hu.1 _, Real.rpow_le_one hu.1 hu.2 h1lam_pos.le⟩
  have havg_cont : ∀ i a b, Continuous (fun t : ℝ => runningAvg x t i a b) := fun i a b =>
    continuous_avgScalar (hx_cont i a b)
  have hN_cont : Continuous N := by
    have hfun : N = fun t => ∑ i : Fin M, ∑ a : d, ∑ b : d, ∑ k : d,
        (ρ.m a k * star (runningAvg x t i b k - c i b k) * (runningAvg x t i b a - c i b a)).re := by
      funext t; unfold N opNormSq opInner
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.sub_apply, Complex.re_sum, Finset.sum_mul]
    rw [hfun]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun k _ => ?_
    refine Complex.continuous_re.comp ?_
    exact (continuous_const.mul (continuous_star.comp ((havg_cont i b k).sub continuous_const))).mul
      ((havg_cont i b a).sub continuous_const)
  have hheis_cont : ∀ (B : Matrix d d ℂ) (a b : d), Continuous (fun t : ℝ => heis H t B a b) :=
    fun B a b => (continuous_apply b).comp ((continuous_apply a).comp (continuous_heis H B))
  have hL_cont : Continuous (fun t : ℝ => registerLoss H A D ρ t (runningAvg x t)) := by
    unfold registerLoss registerJ opNormSq opInner
    refine Continuous.add ?_ ?_
    · refine continuous_finsetSum _ fun i _ => Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        continuous_const.mul ((hheis_cont (D i).mat b a).sub
          (continuous_finsetSum _ fun k _ => (hheis_cont (A i).mat b k).mul (hheis_cont (A i).mat k a)))
    · refine continuous_finsetSum _ fun i _ => Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.sub_apply]
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_star.comp
          ((hheis_cont (A i).mat b k).sub (havg_cont i b k)))).mul
          ((hheis_cont (A i).mat b a).sub (havg_cont i b a))
  have hLc_cont : Continuous (fun t : ℝ => registerLoss H A D ρ t c) := by
    unfold registerLoss registerJ opNormSq opInner
    refine Continuous.add ?_ ?_
    · refine continuous_finsetSum _ fun i _ => Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        continuous_const.mul ((hheis_cont (D i).mat b a).sub
          (continuous_finsetSum _ fun k _ => (hheis_cont (A i).mat b k).mul (hheis_cont (A i).mat k a)))
    · refine continuous_finsetSum _ fun i _ => Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.sub_apply]
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_star.comp
          ((hheis_cont (A i).mat b k).sub continuous_const))).mul
          ((hheis_cont (A i).mat b a).sub continuous_const)
  -- Define `g(u) = lam * u * N (u ^ (1 / lam))` on `[0, 1]`; its derivative on `(0, 1)` is
  -- `(lam - 1) * N(tpow u) + (L(tpow u, c) - L(tpow u, m_{tpow u}))`!
  let g : ℝ → ℝ := fun u => lam * (u * N (tpow u))
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_id.mul (hN_cont.comp_continuousOn htpow_cont))
  have hg_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g ((lam - 1) * N (tpow u) +
        (registerLoss H A D ρ (tpow u) c - registerLoss H A D ρ (tpow u) (runningAvg x (tpow u)))) u := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    have ht_pos : 0 < tpow u := Real.rpow_pos_of_pos hu_pos _
    have ht_mem : tpow u ∈ Icc (0 : ℝ) 1 := htpow_mem u ⟨hu.1.le, hu.2.le⟩
    -- Derivative of `N` at `t = tpow u > 0`
    let U : ℝ → Fin M → Matrix d d ℂ := fun s i => runningAvg x s i - c i
    let U' : ℝ → Fin M → Matrix d d ℂ := fun s i =>
      ((s⁻¹ : ℝ) : ℂ) • (x s i - runningAvg x s i)
    have hN_d : HasDerivAt N (2 * opInner ρ (U' (tpow u)) (U (tpow u))) (tpow u) :=
      hasDerivAt_opNormSq ρ fun i a b => by
        simpa [U, U', runningAvg] using (hasDerivAt_avgScalar (hx_cont i a b) ht_pos.ne').sub_const (c i a b)
    have hsav := loss_saving_identity H A D ρ x hx_cont c ht_pos.ne' (hproj (tpow u) ht_mem)
    -- Extract `tpow u * N'(tpow u) = (L(tpow u, c) - L(tpow u, m_{tpow u})) - N(tpow u)`
    have hprod_t := (hasDerivAt_id (tpow u)).mul hN_d
    have hderiv_eq := hsav.unique hprod_t
    simp only [id_eq, one_mul] at hderiv_eq
    have htpow_d : HasDerivAt tpow ((1 / lam) * u ^ (1 / lam - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
    have hcomp := (hN_d.comp u htpow_d)
    have hgu := ((hasDerivAt_id u).mul hcomp).const_mul lam
    refine hgu.congr_deriv ?_
    have hpow_mul : u * u ^ (1 / lam - 1) = tpow u := by
      dsimp [tpow]
      rw [Real.rpow_sub hu_pos, Real.rpow_one]
      field_simp [hu_pos.ne']
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    have hmul_alg :
        lam * (1 * N (tpow u) + u * (2 * opInner ρ (U' (tpow u)) (U (tpow u)) * ((1 / lam) * u ^ (1 / lam - 1)))) =
        lam * N (tpow u) + (u * u ^ (1 / lam - 1)) * (2 * opInner ρ (U' (tpow u)) (U (tpow u))) := by
      field_simp [hlam_ne]
    simp only [Function.comp_apply, id_eq]
    rw [hmul_alg, hpow_mul]
    linarith [hderiv_eq]
  have hint_N : IntervalIntegrable (fun u => N (tpow u)) volume 0 1 :=
    (hN_cont.comp_continuousOn htpow_cont).intervalIntegrable_of_Icc zero_le_one
  have hint_Lc : IntervalIntegrable (fun u => registerLoss H A D ρ (tpow u) c) volume 0 1 :=
    (hLc_cont.comp_continuousOn htpow_cont).intervalIntegrable_of_Icc zero_le_one
  have hint_Lm : IntervalIntegrable (fun u => registerLoss H A D ρ (tpow u) (runningAvg x (tpow u))) volume 0 1 :=
    (hL_cont.comp_continuousOn htpow_cont).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hg_cont hg_deriv ((hint_N.const_mul (lam - 1)).add (hint_Lc.sub hint_Lm))
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = lam * N 1 := by simp [g, tpow, Real.one_rpow]
  rw [hg0, hg1, sub_zero,
    intervalIntegral.integral_add (hint_N.const_mul (lam - 1)) (hint_Lc.sub hint_Lm),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint_Lc hint_Lm] at hftc
  -- Substitute `control_work_identity` into `∫ L(tpow u, c)`
  have hwork_int :
      ∫ u in (0 : ℝ)..1, registerLoss H A D ρ (tpow u) c =
        registerLoss H A D ρ 0 c +
        2 * ∫ u in (0 : ℝ)..1,
          opInner ρ (fun i => (C i).mat - c i) (fun i => heis H (tpow u) (A i).mat - (A i).mat) := by
    have hpt : ∀ u : ℝ,
        registerLoss H A D ρ (tpow u) c =
          registerLoss H A D ρ 0 c +
          2 * opInner ρ (fun i => (C i).mat - c i) (fun i => heis H (tpow u) (A i).mat - (A i).mat) := by
      intro u
      have hw := control_work_identity H A D C hκ hH_form hC_comm ρ c (tpow u)
      linarith
    have hint_w : IntervalIntegrable
        (fun u => opInner ρ (fun i => (C i).mat - c i) (fun i => heis H (tpow u) (A i).mat - (A i).mat))
        volume 0 1 := by
      have hcw : Continuous (fun t : ℝ =>
          opInner ρ (fun i => (C i).mat - c i) (fun i => heis H t (A i).mat - (A i).mat)) := by
        unfold opInner
        refine continuous_finsetSum _ fun i _ => Complex.continuous_re.comp ?_
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          continuous_const.mul ((hheis_cont (A i).mat b a).sub continuous_const)
      exact (hcw.comp_continuousOn htpow_cont).intervalIntegrable_of_Icc zero_le_one
    calc ∫ u in (0 : ℝ)..1, registerLoss H A D ρ (tpow u) c
        = ∫ u in (0 : ℝ)..1,
            (registerLoss H A D ρ 0 c +
              2 * opInner ρ (fun i => (C i).mat - c i) (fun i => heis H (tpow u) (A i).mat - (A i).mat)) :=
          intervalIntegral.integral_congr fun u _ => hpt u
      _ = (∫ _ in (0 : ℝ)..1, registerLoss H A D ρ 0 c) +
            ∫ u in (0 : ℝ)..1, 2 * opInner ρ (fun i => (C i).mat - c i)
              (fun i => heis H (tpow u) (A i).mat - (A i).mat) :=
          intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1) (hint_w.const_mul 2)
      _ = registerLoss H A D ρ 0 c +
            2 * ∫ u in (0 : ℝ)..1, opInner ρ (fun i => (C i).mat - c i)
              (fun i => heis H (tpow u) (A i).mat - (A i).mat) := by
          rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
          simp
  dsimp only [tpow, N] at hftc hwork_int
  linarith

/-- **Lemma A.3 — Operator-prediction specialization (`x(t) = A(t)`):** -/
theorem lem_update_operator {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (A D C : Fin M → HermitianMat d ℂ)
    {κ α lam : ℝ} (hκ : κ ≠ 0) (hlam_pos : 0 < lam)
    (hH_form : H.mat = (κ : ℂ) • (∑ i : Fin M, ((C i).mat * (A i).mat + (A i).mat * (C i).mat - (D i).mat)) +
      (α : ℂ) • (1 : Matrix d d ℂ))
    (hC_comm : ∀ i : Fin M, (C i).mat * H.mat = H.mat * (C i).mat)
    (ρ : MState d) (c : Fin M → Matrix d d ℂ) :
    let x : ℝ → Fin M → Matrix d d ℂ := fun t i => heis H t (A i).mat
    (∫ u in (0 : ℝ)..1, registerLoss H A D ρ (u ^ (1 / lam)) (runningAvg x (u ^ (1 / lam)))) +
      lam * opNormSq ρ (fun i => runningAvg x 1 i - c i) +
      (1 - lam) * (∫ u in (0 : ℝ)..1, opNormSq ρ (fun i => runningAvg x (u ^ (1 / lam)) i - c i)) =
    registerLoss H A D ρ 0 c +
      2 * ∫ u in (0 : ℝ)..1,
        opInner ρ (fun i => (C i).mat - c i) (fun i => heis H (u ^ (1 / lam)) (A i).mat - (A i).mat) := by
  intro x
  refine lem_update H A D C hκ hlam_pos hH_form hC_comm ρ x ?_ c ?_
  · intro i a b
    exact (continuous_apply b).comp ((continuous_apply a).comp (continuous_heis H (A i).mat))
  · intro t _
    have h0 : (fun i => heis H t (A i).mat - x t i) = fun _ => 0 := by funext i; simp [x]
    rw [h0, opInner_zero_left]

/-- **Lemma A.3 — Scalar-prediction specialization (`x(t) = ⟨A(t)⟩ I`, `c_i = c_scal_i I`):** -/
theorem lem_update_scalar {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (A D C : Fin M → HermitianMat d ℂ)
    {κ α lam : ℝ} (hκ : κ ≠ 0) (hlam_pos : 0 < lam)
    (hH_form : H.mat = (κ : ℂ) • (∑ i : Fin M, ((C i).mat * (A i).mat + (A i).mat * (C i).mat - (D i).mat)) +
      (α : ℂ) • (1 : Matrix d d ℂ))
    (hC_comm : ∀ i : Fin M, (C i).mat * H.mat = H.mat * (C i).mat)
    (ρ : MState d) (c_scal : Fin M → ℝ) :
    let x : ℝ → Fin M → Matrix d d ℂ := fun t i =>
      ((ρ.m * heis H t (A i).mat).trace.re : ℂ) • (1 : Matrix d d ℂ)
    let c : Fin M → Matrix d d ℂ := fun i => (c_scal i : ℂ) • (1 : Matrix d d ℂ)
    (∫ u in (0 : ℝ)..1, registerLoss H A D ρ (u ^ (1 / lam)) (runningAvg x (u ^ (1 / lam)))) +
      lam * opNormSq ρ (fun i => runningAvg x 1 i - c i) +
      (1 - lam) * (∫ u in (0 : ℝ)..1, opNormSq ρ (fun i => runningAvg x (u ^ (1 / lam)) i - c i)) =
    registerLoss H A D ρ 0 c +
      2 * ∫ u in (0 : ℝ)..1,
        opInner ρ (fun i => (C i).mat - c i) (fun i => heis H (u ^ (1 / lam)) (A i).mat - (A i).mat) := by
  intro x c
  refine lem_update H A D C hκ hlam_pos hH_form hC_comm ρ x ?_ c ?_
  · intro i a b
    have hc : Continuous (fun s => heis H s (A i).mat) := continuous_heis H (A i).mat
    have htr : Continuous (fun s => (ρ.m * heis H s (A i).mat).trace.re) := by
      refine Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
        continuous_const.mul ((continuous_apply p).comp ((continuous_apply q).comp hc))
    exact (Complex.continuous_ofReal.comp htr).mul continuous_const
  · intro t _
    -- Each `runningAvg x t i - c i` is a real scalar multiple of `1`, orthogonal to `A_t - ⟨A_t⟩ 1`!
    unfold opInner
    refine Finset.sum_eq_zero fun i _ => ?_
    let μ : ℝ → ℝ := fun s => (ρ.m * heis H s (A i).mat).trace.re
    let m_val : ℝ := if t = 0 then μ 0 else t⁻¹ * ∫ s in (0 : ℝ)..t, μ s
    have havg_eq : runningAvg x t i - c i = ((m_val - c_scal i : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
      ext a b
      simp only [runningAvg, avgScalar, x, c, Matrix.sub_apply, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub]
      by_cases ht0 : t = 0
      · simp [m_val, ht0, μ]; ring
      · simp only [m_val, ht0, ↓reduceIte]
        have hcont_μ : Continuous μ := by
          have hc : Continuous (fun s => heis H s (A i).mat) := continuous_heis H (A i).mat
          refine Complex.continuous_re.comp ?_
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
            continuous_const.mul ((continuous_apply p).comp ((continuous_apply q).comp hc))
        have hint : ∫ s in (0 : ℝ)..t, (μ s : ℂ) * (1 : Matrix d d ℂ) a b =
            ((∫ s in (0 : ℝ)..t, μ s : ℝ) : ℂ) * (1 : Matrix d d ℂ) a b := by
          rw [intervalIntegral.integral_mul_const]
          congr 1
          exact (Complex.ofRealCLM.intervalIntegral_comp_comm (hcont_μ.intervalIntegrable 0 t))
        change ((t⁻¹ : ℝ) : ℂ) * (∫ s in (0 : ℝ)..t, (μ s : ℂ) * (1 : Matrix d d ℂ) a b) -
          (c_scal i : ℂ) * (1 : Matrix d d ℂ) a b = _
        rw [hint]
        push_cast; ring
    dsimp only
    rw [havg_eq]
    have hAH : (heis H t (A i).mat)ᴴ = heis H t (A i).mat := by
      unfold heis
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (A i).H, Matrix.mul_assoc]
    have htr_ρ : ρ.m.trace = 1 := by
      have heq : (ρ.M.trace : ℂ) = ρ.m.trace := by simp
      rw [← heq, ρ.tr]; simp
    simp only [x, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hAH, Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, Complex.re_ofReal_mul,
      htr_ρ, mul_one, Complex.sub_re, Complex.ofReal_re, sub_self, mul_zero]

/-- **Binary field simplification (`eq:binary-overview`):**
    For binary outcomes `a_i ± d_i` (where `D_i = 2 a_i R_i + (d_i^2 - a_i^2) I`), taking
    `F = (-16 u^2 / γ) Q(c_hat)` yields
    `H = u ∑_i (Z_i + (32 u (c_hat_i - a_i) / γ) I) ⊗ R_i + α I` for an explicit scalar `α`. -/
theorem binary_field_simplification {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (T : Fin M → QuantumTest d) (a rad c_hat : Fin M → ℝ) (u γ : ℝ)
    (hbin : ∀ i : Fin M, (T i).D = (2 * a i) • (T i).R + (rad i ^ 2 - a i ^ 2) • (1 : HermitianMat d ℂ)) :
    let F : HermitianMat d ℂ := (-16 * u ^ 2 / γ) • lossOp T c_hat
    let α : ℝ := (-16 * u ^ 2 / γ) * ∑ i : Fin M, (rad i ^ 2 - a i ^ 2 + c_hat i ^ 2)
    (weakMeasH F (fun i => (T i).R) u).mat =
      (∑ i : Fin M,
        (u : ℂ) • ((probeZ M i + ((32 * u * (c_hat i - a i) / γ : ℝ) : ℂ) •
          (1 : Matrix (QubitVec M) (QubitVec M) ℂ)) ⊗ₖ (T i).R.mat)) +
      (α : ℂ) • (1 : Matrix (QubitVec M × d) (QubitVec M × d) ℂ) := by
  intro F α
  rw [weakMeasH_eq_sum]
  have hF_mat : F.mat =
      (∑ i : Fin M, ((32 * u ^ 2 * (c_hat i - a i) / γ : ℝ) : ℂ) • (T i).R.mat) +
      (α : ℂ) • (1 : Matrix d d ℂ) := by
    ext x y
    simp only [F, α, lossOp, hbin, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
      HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_one,
      Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hkron_sum : (1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ
      (∑ i : Fin M, ((32 * u ^ 2 * (c_hat i - a i) / γ : ℝ) : ℂ) • (T i).R.mat) =
      ∑ i : Fin M, ((32 * u ^ 2 * (c_hat i - a i) / γ : ℝ) : ℂ) •
        ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ (T i).R.mat) := by
    ext ⟨z₁, x⟩ ⟨z₂, y⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hF_mat, Matrix.kronecker_add, hkron_sum, Matrix.kronecker_smul]
  have h1kron1 : (1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ (1 : Matrix d d ℂ) = 1 := by
    ext ⟨z₁, x⟩ ⟨z₂, y⟩
    by_cases hz : z₁ = z₂ <;> by_cases hxy : x = y <;> simp [hz, hxy, Matrix.one_apply]
  rw [h1kron1]
  have hsum_combine :
      (∑ i : Fin M, ((32 * u ^ 2 * (c_hat i - a i) / γ : ℝ) : ℂ) •
        ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ (T i).R.mat)) +
      (∑ i : Fin M, (u : ℂ) • (probeZ M i ⊗ₖ (T i).R.mat)) =
      ∑ i : Fin M, (u : ℂ) • ((probeZ M i + ((32 * u * (c_hat i - a i) / γ : ℝ) : ℂ) •
        (1 : Matrix (QubitVec M) (QubitVec M) ℂ)) ⊗ₖ (T i).R.mat) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext ⟨z₁, x⟩ ⟨z₂, y⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    push_cast; ring
  have h1 := congrArg (· + (α : ℂ) • (1 : Matrix (QubitVec M × d) (QubitVec M × d) ℂ)) hsum_combine
  simpa [add_assoc, add_comm, add_left_comm, Matrix.kronecker_smul] using h1

/-- **Fresh-input move identity (`eq:fresh-move`) and loss-drift bound (`app_measurement.tex` L217–222):**
    For tests `T`, replay state `σ = replayState F R u ω` with `F = (-16 u^2 / γ) Q(c_hat)`,
    `m_i = Tr(σ R_i)`, `b_i = Tr(ω R_i)`, `Δ(c_hat) = ℓ_σ(c_hat) - ℓ_ω(c_hat)`:
    1. `V_σ + ∑_i (m_i - c_i)^2 = V_ω + ∑_i (b_i - c_i)^2 + Δ(c_hat) + 2 ∑_i (c_hat_i - c_i) (m_i - b_i)`,
    2. `|Δ(c_hat)| ≤ (γ / 16) * V_σ` whenever `0 < u` and `0 < γ`. -/
theorem fresh_move_identity {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (T : Fin M → QuantumTest d) (c c_hat : Fin M → ℝ) {u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ)
    (ω : MState d) :
    let F : HermitianMat d ℂ := (-16 * u ^ 2 / γ) • lossOp T c_hat
    let σ : MState d := replayState F (fun i => (T i).R) u ω
    let m : Fin M → ℝ := fun i => (T i).testMean σ
    let b : Fin M → ℝ := fun i => (T i).testMean ω
    let Δ : ℝ := lossVal T σ c_hat - lossVal T ω c_hat
    (totalVar T σ + ∑ i : Fin M, (m i - c i) ^ 2 =
      totalVar T ω + ∑ i : Fin M, (b i - c i) ^ 2 + Δ +
      2 * ∑ i : Fin M, (c_hat i - c i) * (m i - b i)) ∧
    |Δ| ≤ (γ / 16) * totalVar T σ := by
  intro F σ m b Δ
  constructor
  · have hσ := loss_bias_variance T σ c_hat
    have hω := loss_bias_variance T ω c_hat
    have hdiff :
        (∑ i : Fin M, (m i - c i) ^ 2) - (∑ i : Fin M, (b i - c i) ^ 2) =
        (∑ i : Fin M, (m i - c_hat i) ^ 2) - (∑ i : Fin M, (b i - c_hat i) ^ 2) +
        2 * ∑ i : Fin M, (c_hat i - c i) * (m i - b i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [Δ, m, b] at hσ hω hdiff ⊢
    linarith
  · have hfield := lem_conservation_field F (fun i => (T i).R) u ω
    have hF_exp : σ.exp_val F - ω.exp_val F = (-16 * u ^ 2 / γ) * Δ := by
      simp only [F, Δ, lossVal, MState.exp_val_smul]
      ring
    rw [hF_exp, abs_mul] at hfield
    have hcoef_abs : |-16 * u ^ 2 / γ| = 16 * u ^ 2 / γ := by
      rw [show -16 * u ^ 2 / γ = -(16 * u ^ 2 / γ) by ring, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 16 * u ^ 2 / γ)]
    rw [hcoef_abs] at hfield
    have hvar_le :
        ∑ i : Fin M, (σ.exp_val ((T i).R ^ 2) - (σ.exp_val (T i).R) ^ 2) ≤ totalVar T σ := by
      unfold totalVar QuantumTest.testVar QuantumTest.testMean
      refine Finset.sum_le_sum fun i _ => ?_
      have hDR := σ.exp_val_le_exp_val ((T i).test_D_ge_R_sq)
      linarith
    have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
    have h1 : (16 * u ^ 2 / γ) * |Δ| ≤ u ^ 2 * totalVar T σ :=
      hfield.trans (mul_le_mul_of_nonneg_left hvar_le hu2.le)
    have hpos : 0 < 16 * u ^ 2 / γ := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ γ / (16 * u ^ 2) by positivity)
    have hcancel_l : (γ / (16 * u ^ 2)) * ((16 * u ^ 2 / γ) * |Δ|) = |Δ| := by
      field_simp [hu.ne', hγ.ne']
    have hcancel_r : (γ / (16 * u ^ 2)) * (u ^ 2 * totalVar T σ) = (γ / 16) * totalVar T σ := by
      field_simp [hu.ne', hγ.ne']
    linarith

/-! ## 5. Short Pulses Without Prediction — Lemma A.4 (`lem_start_pulse`) -/

lemma unitaryEvol_neg {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) :
    unitaryEvol (-H) t = (unitaryEvol H t)ᴴ := by
  rw [unitaryEvol_conjTranspose]
  unfold unitaryEvol
  congr 1
  change (-Complex.I * (t : ℂ)) • (-H.mat) = (-Complex.I * ((-t : ℝ) : ℂ)) • H.mat
  rw [smul_neg, ← neg_smul]
  congr 1
  push_cast; ring

/-- Spectral Loewner bound `(e^{-i t H} - I)† (e^{-i t H} - I) ≤ H^2` for any Hermitian `H`
    and `0 ≤ t ≤ 1`. -/
lemma unitaryEvol_sub_one_sq_le {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((H ^ 2).mat - (unitaryEvol H t - 1)ᴴ * (unitaryEvol H t - 1)).PosSemidef := by
  have hspec := H.H.spectral_theorem
  set U := (H.H.eigenvectorUnitary : Matrix d d ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup d ℂ := H.H.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU_mem
  have hU'U : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU_mem
  set ev : d → ℝ := H.H.eigenvalues
  let D : HermitianMat d ℂ := ⟨Matrix.diagonal (fun k => (ev k : ℂ)), by
    show (Matrix.diagonal (fun k => (ev k : ℂ)))ᴴ = Matrix.diagonal (fun k => (ev k : ℂ))
    ext a b
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]⟩
  have hH_eq : H = ⟨U * D.mat * Uᴴ, by
      show (U * D.mat * Uᴴ)ᴴ = U * D.mat * Uᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, D.H, Matrix.mul_assoc]⟩ := by
    apply Subtype.ext
    have h1 : H.mat = U * Matrix.diagonal (fun k => (ev k : ℂ)) * star U := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec
    exact h1
  have hU_evol : unitaryEvol H t =
      U * Matrix.diagonal (fun k => Complex.exp (-Complex.I * ((t * ev k : ℝ) : ℂ))) * Uᴴ := by
    conv_lhs => rw [hH_eq]
    rw [unitaryEvol_conj_unitary D U hU_mem t]
    congr 2
    exact unitaryEvol_diagonal ev t
  have hL_eq : unitaryEvol H t - 1 =
      U * Matrix.diagonal (fun k => Complex.exp (-Complex.I * ((t * ev k : ℝ) : ℂ)) - 1) * Uᴴ := by
    rw [hU_evol]
    have h1 : (1 : Matrix d d ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    conv_lhs => rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    by_cases h : a = b <;> simp [h]
  have hL_sq : (unitaryEvol H t - 1)ᴴ * (unitaryEvol H t - 1) =
      U * Matrix.diagonal (fun k =>
        star (Complex.exp (-Complex.I * ((t * ev k : ℝ) : ℂ)) - 1) *
          (Complex.exp (-Complex.I * ((t * ev k : ℝ) : ℂ)) - 1)) * Uᴴ := by
    rw [hL_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hdiagH : (Matrix.diagonal (fun k => Complex.exp (-Complex.I * ((t * ev k : ℝ) : ℂ)) - 1))ᴴ =
        Matrix.diagonal (fun k => star (Complex.exp (-Complex.I * ((t * ev k : ℝ) : ℂ)) - 1)) := by
      ext a b; by_cases h : a = b
      · subst h; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
    rw [hdiagH]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
  have hH_sq : (H ^ 2).mat = U * Matrix.diagonal (fun k => ((ev k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [HermitianMat.mat_pow, sq]
    have hHmat : H.mat = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := congrArg Subtype.val hH_eq
    rw [hHmat]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    congr 2; ext a b; by_cases h : a = b <;> simp [h, sq]
  have hdiff : (H ^ 2).mat - (unitaryEvol H t - 1)ᴴ * (unitaryEvol H t - 1) =
      U * Matrix.diagonal (fun k =>
        (((ev k) ^ 2 - ((Real.cos (t * ev k) - 1) ^ 2 + (Real.sin (t * ev k)) ^ 2) : ℝ) : ℂ)) * Uᴴ := by
    rw [hH_sq, hL_sq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    by_cases h : a = b
    · subst h
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
      set θ : ℝ := t * ev a
      have hexp : Complex.exp (-Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
        have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm, sub_eq_add_neg]
      have hprod : star (Complex.exp (-Complex.I * (θ : ℂ)) - 1) *
          (Complex.exp (-Complex.I * (θ : ℂ)) - 1) =
          (((Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 : ℝ) : ℂ) := by
        rw [hexp]
        simp only [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_one,
          Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (-(Real.sin θ : ℂ) ^ 2) * hI2
      rw [hprod]
      simp only [Complex.ofReal_sub, Complex.ofReal_pow]
    · simp [h]
  rw [hdiff]
  have hdiag : (Matrix.diagonal (fun k =>
      (((ev k) ^ 2 - ((Real.cos (t * ev k) - 1) ^ 2 + (Real.sin (t * ev k)) ^ 2) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    set θ : ℝ := t * ev k
    have htrig : (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 ≤ θ ^ 2 := by
      have h1 : (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 = 2 - 2 * Real.cos θ := by
        have hs := Real.cos_sq_add_sin_sq θ
        nlinarith
      have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have hdouble : Real.cos (2 * (θ / 2)) = 2 * Real.cos (θ / 2) ^ 2 - 1 := Real.cos_two_mul (θ / 2)
        have hcs := Real.cos_sq_add_sin_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at hdouble
        linarith
      have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs (x := θ / 2)
      have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        have hsq : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_abs, abs_abs])
        simpa [sq_abs] using hsq
      nlinarith
    have hθ_sq : θ ^ 2 ≤ (ev k) ^ 2 := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have : θ ^ 2 = t ^ 2 * (ev k) ^ 2 := by dsimp [θ]; ring
      nlinarith [sq_nonneg (ev k)]
    exact_mod_cast (show 0 ≤ (ev k) ^ 2 - ((Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2) by linarith)
  exact hdiag.mul_mul_conjTranspose_same U

open scoped Matrix.Norms.L2Operator in
/-- **Lemma A.4 (`lem:start-pulse` — Starting without a prediction):**
    For a symmetric finite random Hermitian matrix `G` (`G =_d -G`, witnessed by a weight-preserving
    sign-flipping permutation `σ`), Hermitian `F, A`, `κ : ℝ`, and `0 ≤ t ≤ 1`:
    `‖E[U† A U] - A‖ ≤ 2 κ^2 (‖E[G^2]‖ + ‖F‖) ‖A‖`
    where `U = exp(-i t (κ G + κ^2 F))`. -/
theorem lem_start_pulse {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]
    (p : ι → ℝ) (G : ι → HermitianMat d ℂ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hsym : ∃ σ : Equiv.Perm ι, (∀ i, p (σ i) = p i) ∧ (∀ i, G (σ i) = -G i))
    (F A : HermitianMat d ℂ) (κ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(∑ i : ι, (p i : ℂ) • heis (κ • G i + (κ ^ 2) • F) t A.mat) - A.mat‖ ≤
      2 * κ ^ 2 * (‖∑ i : ι, (p i : ℂ) • (G i ^ 2).mat‖ + ‖F.mat‖) * ‖A.mat‖ := by
  obtain ⟨σ, hσ_p, hσ_G⟩ := hsym
  let V : ι → Matrix d d ℂ := fun i => unitaryEvol (κ • G i) t
  let L : ι → Matrix d d ℂ := fun i => V i - 1
  -- Step 1: Drop the `κ^2 F` field term via `duhamel_heis_bound`.
  have hdrop :
      ‖(∑ i : ι, (p i : ℂ) • heis (κ • G i + (κ ^ 2) • F) t A.mat) -
        (∑ i : ι, (p i : ℂ) • heis (κ • G i) t A.mat)‖ ≤
      2 * κ ^ 2 * ‖F.mat‖ * ‖A.mat‖ := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ i : ι, ((p i : ℂ) • heis (κ • G i + (κ ^ 2) • F) t A.mat -
            (p i : ℂ) • heis (κ • G i) t A.mat)‖
        ≤ ∑ i : ι, ‖(p i : ℂ) • heis (κ • G i + (κ ^ 2) • F) t A.mat -
            (p i : ℂ) • heis (κ • G i) t A.mat‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, p i * (2 * κ ^ 2 * ‖F.mat‖ * ‖A.mat‖) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn i)]
          refine mul_le_mul_of_nonneg_left ?_ (hp_nn i)
          have hdu := duhamel_heis_bound (κ • G i + (κ ^ 2) • F) (κ • G i) t A.mat
          have hsub : (κ • G i + (κ ^ 2) • F).mat - (κ • G i).mat = ((κ ^ 2 : ℝ) : ℂ) • F.mat := by
            ext x y; simp [Complex.real_smul]
          rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg κ),
            abs_of_nonneg ht0] at hdu
          have h1 : 2 * t * (κ ^ 2 * ‖F.mat‖) * ‖A.mat‖ ≤ 2 * 1 * (κ ^ 2 * ‖F.mat‖) * ‖A.mat‖ := by
            gcongr
          linarith
      _ = (∑ i : ι, p i) * (2 * κ ^ 2 * ‖F.mat‖ * ‖A.mat‖) := (Finset.sum_mul ..).symm
      _ = 2 * κ ^ 2 * ‖F.mat‖ * ‖A.mat‖ := by rw [hp_sum, one_mul]
  -- Step 2: Symmetry `L (σ i) = (L i)ᴴ` gives `E[Lᴴ] = E[L]` and `E[L] = (-1/2) E[Lᴴ L]`.
  let EL : Matrix d d ℂ := ∑ i : ι, (p i : ℂ) • L i
  let EL2 : HermitianMat d ℂ :=
    ⟨∑ i : ι, (p i : ℂ) • ((L i)ᴴ * L i), by
      show (∑ i : ι, (p i : ℂ) • ((L i)ᴴ * L i))ᴴ = ∑ i : ι, (p i : ℂ) • ((L i)ᴴ * L i)
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]⟩
  have hL_sym : ∀ i : ι, L (σ i) = (L i)ᴴ := by
    intro i
    have hV_sym : V (σ i) = (V i)ᴴ := by
      dsimp [V]
      rw [hσ_G i, smul_neg, unitaryEvol_neg]
    simp [L, hV_sym, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  have hEL_herm : ELᴴ = EL := by
    have h1 : ELᴴ = ∑ i : ι, (p i : ℂ) • (L i)ᴴ := by
      dsimp [EL]
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp [Matrix.conjTranspose_smul]
    rw [h1]
    calc ∑ i : ι, (p i : ℂ) • (L i)ᴴ
        = ∑ i : ι, (p (σ i) : ℂ) • L (σ i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hσ_p i, hL_sym i]
      _ = ∑ i : ι, (p i : ℂ) • L i := Equiv.sum_comp σ (fun i => (p i : ℂ) • L i)
  have hEL_eq : EL = ((-1 / 2 : ℝ) : ℂ) • EL2.mat := by
    have hpt : ∀ i : ι, (L i)ᴴ * L i = -(L i)ᴴ - L i := by
      intro i
      have hu : (V i)ᴴ * V i = 1 := (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary _ t)
      dsimp [L]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, mul_sub,
        Matrix.one_mul, Matrix.mul_one, hu]
      ext x y; simp
    have hsum : EL2.mat = -ELᴴ - EL := by
      change ∑ i : ι, (p i : ℂ) • ((L i)ᴴ * L i) = _
      simp_rw [hpt, smul_sub, smul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have hELH : ∑ i : ι, (p i : ℂ) • (L i)ᴴ = ELᴴ := by
        dsimp [EL]
        rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun i _ => by
          simp [Matrix.conjTranspose_smul]
      rw [hELH]
    rw [hEL_herm] at hsum
    rw [hsum]
    ext x y; simp; ring
  -- Step 3: Loewner bound `0 ≤ E[Lᴴ L] ≤ κ^2 E[G^2]`, hence `‖E[Lᴴ L]‖ ≤ κ^2 ‖E[G^2]‖`.
  let EG2 : HermitianMat d ℂ := ∑ i : ι, p i • (G i ^ 2)
  have hEG2_mat : EG2.mat = ∑ i : ι, (p i : ℂ) • (G i ^ 2).mat := by
    simp only [EG2, HermitianMat.mat_finset_sum, HermitianMat.mat_smul]
    refine Finset.sum_congr rfl fun i _ => by ext x y; simp [Complex.real_smul]
  have hEL2_nn : 0 ≤ EL2 := by
    rw [HermitianMat.zero_le_iff]
    refine Finset.sum_induction _ (fun M : Matrix d d ℂ => M.PosSemidef) (fun _ _ ha hb => ha.add hb)
      Matrix.PosSemidef.zero fun i _ => ?_
    exact (Matrix.posSemidef_conjTranspose_mul_self (L i)).smul (by exact_mod_cast hp_nn i)
  have hEL2_le : EL2 ≤ (κ ^ 2) • EG2 := by
    rw [HermitianMat.le_iff]
    have hmat : ((κ ^ 2) • EG2 - EL2).mat =
        ∑ i : ι, (p i : ℂ) • (((κ • G i) ^ 2).mat - (L i)ᴴ * L i) := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_smul, hEG2_mat]
      change (((κ ^ 2 : ℝ) : ℂ) • ∑ i : ι, (p i : ℂ) • (G i ^ 2).mat) -
        ∑ i : ι, (p i : ℂ) • ((L i)ᴴ * L i) = _
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : ((κ • G i) ^ 2).mat = ((κ ^ 2 : ℝ) : ℂ) • (G i ^ 2).mat := by
        ext x y
        simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_smul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring
      rw [hsq, smul_sub, smul_comm]
    rw [hmat]
    refine Finset.sum_induction _ (fun M : Matrix d d ℂ => M.PosSemidef) (fun _ _ ha hb => ha.add hb)
      Matrix.PosSemidef.zero fun i _ => ?_
    have hpt := unitaryEvol_sub_one_sq_le (κ • G i) ht0 ht1
    exact hpt.smul (by exact_mod_cast hp_nn i)
  have hEL2_norm : ‖EL2.mat‖ ≤ κ ^ 2 * ‖EG2.mat‖ := by
    have hhi : EL2 ≤ (κ ^ 2 * ‖EG2.mat‖) • (1 : HermitianMat d ℂ) := by
      refine hEL2_le.trans ?_
      have hEG := (hermitian_bounds_of_l2_opNorm EG2).2
      rw [HermitianMat.le_iff] at hEG ⊢
      have hmat : ((κ ^ 2 * ‖EG2.mat‖) • (1 : HermitianMat d ℂ) - (κ ^ 2) • EG2).mat =
          ((κ ^ 2 : ℝ) : ℂ) • (‖EG2.mat‖ • (1 : HermitianMat d ℂ) - EG2).mat := by
        ext x y
        simp only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring
      rw [hmat]
      exact hEG.smul (by exact_mod_cast sq_nonneg κ)
    have hlo : (-(κ ^ 2 * ‖EG2.mat‖)) • (1 : HermitianMat d ℂ) ≤ EL2 := by
      refine le_trans ?_ hEL2_nn
      rw [HermitianMat.le_iff]
      have hmat : ((0 : HermitianMat d ℂ) - (-(κ ^ 2 * ‖EG2.mat‖)) • (1 : HermitianMat d ℂ)).mat =
          ((κ ^ 2 * ‖EG2.mat‖ : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
        ext x y; simp [Complex.real_smul]
      rw [hmat]
      exact Matrix.PosSemidef.one.smul (by exact_mod_cast mul_nonneg (sq_nonneg κ) (norm_nonneg _))
    exact hermitian_l2_opNorm_le_of_bounds EL2 (mul_nonneg (sq_nonneg κ) (norm_nonneg _)) hlo hhi
  -- Step 4: Bound `‖E[Lᴴ A L]‖ ≤ ‖A‖ * ‖E[Lᴴ L]‖`.
  let ELAL : HermitianMat d ℂ :=
    ⟨∑ i : ι, (p i : ℂ) • ((L i)ᴴ * A.mat * L i), by
      show (∑ i : ι, (p i : ℂ) • ((L i)ᴴ * A.mat * L i))ᴴ = ∑ i : ι, (p i : ℂ) • ((L i)ᴴ * A.mat * L i)
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        A.H, Matrix.mul_assoc]⟩
  have hELAL_norm : ‖ELAL.mat‖ ≤ ‖A.mat‖ * ‖EL2.mat‖ := by
    have hAbds := hermitian_bounds_of_l2_opNorm A
    have hhi1 : ELAL ≤ ‖A.mat‖ • EL2 := by
      rw [HermitianMat.le_iff]
      have hmat : (‖A.mat‖ • EL2 - ELAL).mat =
          ∑ i : ι, (p i : ℂ) • ((L i)ᴴ * (‖A.mat‖ • (1 : HermitianMat d ℂ) - A).mat * L i) := by
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul]
        change ((‖A.mat‖ : ℂ) • ∑ i : ι, (p i : ℂ) • ((L i)ᴴ * L i)) -
          ∑ i : ι, (p i : ℂ) • ((L i)ᴴ * A.mat * L i) = _
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner : (L i)ᴴ * (‖A.mat‖ • (1 : HermitianMat d ℂ) - A).mat * L i =
            (‖A.mat‖ : ℂ) • ((L i)ᴴ * L i) - (L i)ᴴ * A.mat * L i := by
          rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
          have h1 : (‖A.mat‖ : ℝ) • (1 : Matrix d d ℂ) = (‖A.mat‖ : ℂ) • (1 : Matrix d d ℂ) := by
            ext x y; simp [Complex.real_smul]
          rw [h1, Matrix.mul_sub (L i)ᴴ, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        rw [hinner, smul_sub, smul_comm]
      rw [hmat]
      refine Finset.sum_induction _ (fun M : Matrix d d ℂ => M.PosSemidef) (fun _ _ ha hb => ha.add hb)
        Matrix.PosSemidef.zero fun i _ => ?_
      exact ((HermitianMat.le_iff.mp hAbds.2).conjTranspose_mul_mul_same (L i)).smul (by exact_mod_cast hp_nn i)
    have hlo1 : (-‖A.mat‖) • EL2 ≤ ELAL := by
      rw [HermitianMat.le_iff]
      have hmat : (ELAL - (-‖A.mat‖) • EL2).mat =
          ∑ i : ι, (p i : ℂ) • ((L i)ᴴ * (A - (-‖A.mat‖) • (1 : HermitianMat d ℂ)).mat * L i) := by
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul]
        change (∑ i : ι, (p i : ℂ) • ((L i)ᴴ * A.mat * L i)) -
          ((-‖A.mat‖ : ℝ) : ℂ) • (∑ i : ι, (p i : ℂ) • ((L i)ᴴ * L i)) = _
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner : (L i)ᴴ * (A - (-‖A.mat‖) • (1 : HermitianMat d ℂ)).mat * L i =
            (L i)ᴴ * A.mat * L i - ((-‖A.mat‖ : ℝ) : ℂ) • ((L i)ᴴ * L i) := by
          rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
          have h1 : (-‖A.mat‖ : ℝ) • (1 : Matrix d d ℂ) = ((-‖A.mat‖ : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
            ext x y; simp [Complex.real_smul]
          rw [h1, Matrix.mul_sub (L i)ᴴ, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        rw [hinner, smul_sub, smul_comm]
      rw [hmat]
      refine Finset.sum_induction _ (fun M : Matrix d d ℂ => M.PosSemidef) (fun _ _ ha hb => ha.add hb)
        Matrix.PosSemidef.zero fun i _ => ?_
      exact ((HermitianMat.le_iff.mp hAbds.1).conjTranspose_mul_mul_same (L i)).smul (by exact_mod_cast hp_nn i)
    have hEL2_hi := (hermitian_bounds_of_l2_opNorm EL2).2
    have hhi : ELAL ≤ (‖A.mat‖ * ‖EL2.mat‖) • (1 : HermitianMat d ℂ) := by
      refine hhi1.trans ?_
      rw [HermitianMat.le_iff]
      have hmat : ((‖A.mat‖ * ‖EL2.mat‖) • (1 : HermitianMat d ℂ) - ‖A.mat‖ • EL2).mat =
          (‖A.mat‖ : ℂ) • (‖EL2.mat‖ • (1 : HermitianMat d ℂ) - EL2).mat := by
        ext x y
        simp only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring
      rw [hmat]
      exact (HermitianMat.le_iff.mp hEL2_hi).smul (by exact_mod_cast norm_nonneg A.mat)
    have hlo : (-(‖A.mat‖ * ‖EL2.mat‖)) • (1 : HermitianMat d ℂ) ≤ ELAL := by
      refine le_trans ?_ hlo1
      rw [HermitianMat.le_iff]
      have hmat : ((-‖A.mat‖) • EL2 - (-(‖A.mat‖ * ‖EL2.mat‖)) • (1 : HermitianMat d ℂ)).mat =
          (‖A.mat‖ : ℂ) • (‖EL2.mat‖ • (1 : HermitianMat d ℂ) - EL2).mat := by
        ext x y
        simp only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring
      rw [hmat]
      exact (HermitianMat.le_iff.mp hEL2_hi).smul (by exact_mod_cast norm_nonneg A.mat)
    exact hermitian_l2_opNorm_le_of_bounds ELAL (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hlo hhi
  -- Step 5: Expand `E[V† A V] - A = E[L] A + A E[L] + E[L† A L]` and combine.
  have hV_diff :
      (∑ i : ι, (p i : ℂ) • heis (κ • G i) t A.mat) - A.mat =
        EL * A.mat + A.mat * EL + ELAL.mat := by
    have hA_sum : A.mat = ∑ i : ι, (p i : ℂ) • A.mat := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hp_sum]
      simp
    have hpt : ∀ i : ι, heis (κ • G i) t A.mat - A.mat =
        (L i)ᴴ * A.mat + A.mat * L i + (L i)ᴴ * A.mat * L i := by
      intro i
      have hV1 : V i = 1 + L i := by simp [L]
      change (V i)ᴴ * A.mat * V i - A.mat = _
      rw [hV1, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one]
      abel
    nth_rw 2 [hA_sum]
    rw [← Finset.sum_sub_distrib]
    have hsub : ∀ i : ι, (p i : ℂ) • heis (κ • G i) t A.mat - (p i : ℂ) • A.mat =
        (p i : ℂ) • ((L i)ᴴ * A.mat) + (p i : ℂ) • (A.mat * L i) + (p i : ℂ) • ((L i)ᴴ * A.mat * L i) := by
      intro i; rw [← smul_sub, hpt i, smul_add, smul_add]
    simp_rw [hsub, Finset.sum_add_distrib]
    congr 1
    congr 1
    · rw [← hEL_herm]
      dsimp [EL]
      rw [Matrix.conjTranspose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by
        simp [Matrix.conjTranspose_smul]
    · dsimp [EL]
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul]
  have hV_bound : ‖(∑ i : ι, (p i : ℂ) • heis (κ • G i) t A.mat) - A.mat‖ ≤
      2 * κ ^ 2 * ‖EG2.mat‖ * ‖A.mat‖ := by
    rw [hV_diff]
    have hEL_norm : ‖EL‖ ≤ (1 / 2 : ℝ) * ‖EL2.mat‖ := by
      rw [hEL_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    calc ‖EL * A.mat + A.mat * EL + ELAL.mat‖
        ≤ ‖EL * A.mat + A.mat * EL‖ + ‖ELAL.mat‖ := norm_add_le _ _
      _ ≤ ‖EL * A.mat‖ + ‖A.mat * EL‖ + ‖ELAL.mat‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖EL‖ * ‖A.mat‖ + ‖A.mat‖ * ‖EL‖ + ‖A.mat‖ * ‖EL2.mat‖ := by
          gcongr
          · exact norm_mul_le _ _
          · exact norm_mul_le _ _
      _ ≤ ((1 / 2 : ℝ) * ‖EL2.mat‖) * ‖A.mat‖ + ‖A.mat‖ * ((1 / 2 : ℝ) * ‖EL2.mat‖) +
            ‖A.mat‖ * ‖EL2.mat‖ := by gcongr
      _ = 2 * ‖EL2.mat‖ * ‖A.mat‖ := by ring
      _ ≤ 2 * (κ ^ 2 * ‖EG2.mat‖) * ‖A.mat‖ := by gcongr
      _ = 2 * κ ^ 2 * ‖EG2.mat‖ * ‖A.mat‖ := by ring
  have htri :
      ‖(∑ i : ι, (p i : ℂ) • heis (κ • G i + (κ ^ 2) • F) t A.mat) - A.mat‖ ≤
      ‖(∑ i : ι, (p i : ℂ) • heis (κ • G i + (κ ^ 2) • F) t A.mat) -
        (∑ i : ι, (p i : ℂ) • heis (κ • G i) t A.mat)‖ +
      ‖(∑ i : ι, (p i : ℂ) • heis (κ • G i) t A.mat) - A.mat‖ := by
    have hsplit :
        (∑ i : ι, (p i : ℂ) • heis (κ • G i + (κ ^ 2) • F) t A.mat) - A.mat =
        ((∑ i : ι, (p i : ℂ) • heis (κ • G i + (κ ^ 2) • F) t A.mat) -
          (∑ i : ι, (p i : ℂ) • heis (κ • G i) t A.mat)) +
        ((∑ i : ι, (p i : ℂ) • heis (κ • G i) t A.mat) - A.mat) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  rw [← hEG2_mat]
  linarith [htri, hdrop, hV_bound]

/-! ## 6. Graded-Space Occupation Bound — Lemma A.5 (`lem_occupation`) -/

/-- Orthogonal projection onto levels `≥ m` in a graded finite-dimensional space. -/
def projGe {d : Type} [DecidableEq d] (level : d → ℕ) (m : ℕ) : Matrix d d ℂ :=
  Matrix.diagonal fun x => if m ≤ level x then 1 else 0

/-- Orthogonal projection onto exact level `m` in a graded finite-dimensional space. -/
def projEq {d : Type} [DecidableEq d] (level : d → ℕ) (m : ℕ) : Matrix d d ℂ :=
  Matrix.diagonal fun x => if level x = m then 1 else 0

/-- Occupation norm `D_m(v) = ‖P_{≥ m} v‖` on levels at least `m`. -/
def occNorm {d : Type} [Fintype d] [DecidableEq d]
    (level : d → ℕ) (m : ℕ) (v : EuclideanSpace ℂ d) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level m) v‖

lemma projGe_zero {d : Type} [DecidableEq d] (level : d → ℕ) :
    projGe level 0 = 1 := by
  ext x y
  by_cases h : x = y
  · subst h; simp [projGe]
  · simp [projGe, h]

lemma projGe_hermitian {d : Type} [DecidableEq d] (level : d → ℕ) (m : ℕ) :
    (projGe level m)ᴴ = projGe level m := by
  ext x y
  by_cases h : x = y
  · subst h; simp only [projGe, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [projGe, Matrix.conjTranspose_apply, h, Ne.symm h]

lemma toEuclideanCLM_mul {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (v : EuclideanSpace ℂ d) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) v =
      Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) := by
  ext x
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]

lemma norm_toEuclideanCLM_unitary {d : Type} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) (v : EuclideanSpace ℂ d) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ = ‖v‖ := by
  have hu : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hsq1 : (‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ ^ 2 : ℝ) = (vecExpVal v (Uᴴ * U)).re := by
    have hv := congrArg Complex.re (vecExpVal_conjTranspose_mul_self v U)
    rw [Complex.ofReal_re] at hv
    have hUeq : Matrix.toEuclideanCLM (𝕜 := ℂ) U v = WithLp.toLp 2 (U *ᵥ v.ofLp) := by
      ext x; simp [Matrix.ofLp_toEuclideanCLM]
    rw [hUeq, ← hv]
  have hsq2 : (‖v‖ ^ 2 : ℝ) = (vecExpVal v 1).re := by
    have hv := congrArg Complex.re (vecExpVal_conjTranspose_mul_self v 1)
    have h1 : (WithLp.toLp 2 ((1 : Matrix d d ℂ) *ᵥ v.ofLp)) = v := by ext x; simp
    rw [Complex.ofReal_re, Matrix.conjTranspose_one, Matrix.one_mul, h1] at hv
    exact hv.symm
  rw [hu, ← hsq2] at hsq1
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) U v), norm_nonneg v]

private lemma toEuclideanCLM_eq_toLp {d : Type} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (v : EuclideanSpace ℂ d) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := by
  ext x; simp [Matrix.ofLp_toEuclideanCLM]

private lemma continuous_toLp_mulVec {d : Type} [Fintype d]
    {f : ℝ → Matrix d d ℂ} (hf : Continuous f) (ψ : EuclideanSpace ℂ d) :
    Continuous (fun s : ℝ => WithLp.toLp 2 (f s *ᵥ ψ.ofLp)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : d => ℂ)).comp (continuous_pi fun x => ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun y _ =>
    ((continuous_apply y).comp ((continuous_apply x).comp hf)).mul continuous_const

private lemma continuous_interaction_deriv {d : Type} [Fintype d] [DecidableEq d]
    (Hge H : HermitianMat d ℂ) (S : Matrix d d ℂ) (ψ : EuclideanSpace ℂ d) :
    Continuous (fun s : ℝ =>
      WithLp.toLp 2 (((-Complex.I) • ((unitaryEvol Hge s)ᴴ * S * unitaryEvol H s)) *ᵥ ψ.ofLp)) := by
  have hc1 : Continuous (fun s : ℝ => (unitaryEvol Hge s)ᴴ) := by
    simp_rw [unitaryEvol_conjTranspose]
    exact (continuous_unitaryEvol Hge).comp continuous_neg
  have hc2 : Continuous (fun s : ℝ => unitaryEvol H s) := continuous_unitaryEvol H
  have hM : Continuous (fun s : ℝ => (-Complex.I) • ((unitaryEvol Hge s)ᴴ * S * unitaryEvol H s)) :=
    (continuous_const_smul (-Complex.I)).comp ((hc1.mul continuous_const).mul hc2)
  exact continuous_toLp_mulVec hM ψ

private lemma continuous_occNorm_evol {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (level : d → ℕ) (m : ℕ) (ψ : EuclideanSpace ℂ d) :
    Continuous (fun s : ℝ =>
      occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ)) := by
  have hfun : (fun s : ℝ => occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ)) =
      fun s => ‖WithLp.toLp 2 ((projGe level m * unitaryEvol H s) *ᵥ ψ.ofLp)‖ := by
    funext s
    unfold occNorm
    rw [← toEuclideanCLM_mul, toEuclideanCLM_eq_toLp]
  rw [hfun]
  exact (continuous_toLp_mulVec (continuous_const.mul (continuous_unitaryEvol H)) ψ).norm

private lemma hasDerivAt_interaction_vec {d : Type} [Fintype d] [DecidableEq d]
    (Hge H : HermitianMat d ℂ) (P S : Matrix d d ℂ)
    (hsrc : P * H.mat - Hge.mat * P = S) (ψ : EuclideanSpace ℂ d) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ => WithLp.toLp 2 (((unitaryEvol Hge r)ᴴ * P * unitaryEvol H r) *ᵥ ψ.ofLp))
      (WithLp.toLp 2 (((-Complex.I) • ((unitaryEvol Hge s)ᴴ * S * unitaryEvol H s)) *ᵥ ψ.ofLp)) s := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  let applyΨ_lin : Matrix d d ℂ →ₗ[ℝ] EuclideanSpace ℂ d :=
    { toFun := fun M => WithLp.toLp 2 (M *ᵥ ψ.ofLp)
      map_add' := fun M₁ M₂ => by ext x; simp [Matrix.add_mulVec]
      map_smul' := fun r M => by ext x; simp [Matrix.smul_mulVec, Complex.real_smul] }
  let applyΨ : Matrix d d ℂ →L[ℝ] EuclideanSpace ℂ d := applyΨ_lin.toContinuousLinearMap
  have h1 := (hasDerivAt_unitaryEvol_conjTranspose Hge s).mul_const P
  have h2 := hasDerivAt_unitaryEvol H s
  have hM : HasDerivAt (fun r => (unitaryEvol Hge r)ᴴ * P * unitaryEvol H r) _ s := h1.mul h2
  have hM' : HasDerivAt (fun r => (unitaryEvol Hge r)ᴴ * P * unitaryEvol H r)
      ((-Complex.I) • ((unitaryEvol Hge s)ᴴ * S * unitaryEvol H s)) s := by
    refine hM.congr_deriv ?_
    have halg : (unitaryEvol Hge s)ᴴ * (Complex.I • Hge.mat) * P * unitaryEvol H s +
        (unitaryEvol Hge s)ᴴ * P * (((-Complex.I) • H.mat) * unitaryEvol H s) =
        (-Complex.I) • ((unitaryEvol Hge s)ᴴ * (P * H.mat - Hge.mat * P) * unitaryEvol H s) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        neg_smul, Matrix.neg_mul, Matrix.mul_neg, smul_sub, Matrix.mul_assoc]
      abel
    rw [halg, hsrc]
  exact applyΨ.hasFDerivAt.comp_hasDerivAt s hM'

open scoped Matrix.Norms.L2Operator in
/-- **Duhamel step for Lemma A.5:**
    For a tridiagonal Hamiltonian (`|level x - level y| ≤ 1`) with `(m - 1) → m` block norm
    `≤ a √m`, any state starting at level `0` satisfies
    `D_m(t) ≤ a √m ∫_0^t D_{m-1}(s) ds` for `m ≥ 1` and `t ≥ 0`. -/
theorem occupation_duhamel_step {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (level : d → ℕ) (ψ : EuclideanSpace ℂ d)
    (hψ_zero : ∀ x : d, level x ≠ 0 → ψ.ofLp x = 0)
    (hH_tridiag : ∀ x y : d, level x + 1 < level y ∨ level y + 1 < level x → H.mat x y = 0)
    {m : ℕ} (hm : 1 ≤ m) {a t : ℝ} (_ha : 0 ≤ a) (ht : 0 ≤ t)
    (hblock : ‖projEq level m * H.mat * projEq level (m - 1)‖ ≤ a * Real.sqrt m) :
    occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ) ≤
      a * Real.sqrt m *
        ∫ s in (0 : ℝ)..t, occNorm level (m - 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ) := by
  let P : Matrix d d ℂ := projGe level m
  let Q : Matrix d d ℂ := projEq level m
  let R : Matrix d d ℂ := projEq level (m - 1)
  let Pprev : Matrix d d ℂ := projGe level (m - 1)
  let Hge : HermitianMat d ℂ := ⟨P * H.mat * P, by
    show (P * H.mat * P)ᴴ = P * H.mat * P
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      projGe_hermitian, H.H, Matrix.mul_assoc]⟩
  -- Key tridiagonal source identity: `P * H - H_ge * P = (Q * H * R) * Pprev`.
  have hsource : P * H.mat - Hge.mat * P = (Q * H.mat * R) * Pprev := by
    ext x y
    simp only [P, Q, R, Pprev, Hge, projGe, projEq, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    by_cases hx : m ≤ level x
    · by_cases hy : m ≤ level y
      · have hne : ¬ (level y = m - 1) := by omega
        simp [hx, hy, hne]
      · simp only [hx, hy, ↓reduceIte, one_mul, mul_zero, sub_zero]
        by_cases hxm : level x = m
        · by_cases hym : level y = m - 1
          · simp [hxm, hym]
          · have hfar : level y + 1 < level x := by omega
            have h0 : H.mat x y = 0 := hH_tridiag x y (Or.inr hfar)
            simp only [hxm, hym, ↓reduceIte, mul_zero, zero_mul]
            exact h0
        · have hfar : level y + 1 < level x := by omega
          have h0 : H.mat x y = 0 := hH_tridiag x y (Or.inr hfar)
          simp only [hxm, ↓reduceIte, zero_mul]
          exact h0
    · have hxm : ¬ (level x = m) := by omega
      simp [hx, hxm]
  -- Interaction-picture curve `φ(s) = U_ge(-s) * P * U(s) * ψ`
  let φ : ℝ → EuclideanSpace ℂ d := fun s =>
    WithLp.toLp 2 (((unitaryEvol Hge s)ᴴ * P * unitaryEvol H s) *ᵥ ψ.ofLp)
  let φ' : ℝ → EuclideanSpace ℂ d := fun s =>
    WithLp.toLp 2 (((-Complex.I) • ((unitaryEvol Hge s)ᴴ * ((Q * H.mat * R) * Pprev) * unitaryEvol H s)) *ᵥ ψ.ofLp)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s =>
    hasDerivAt_interaction_vec Hge H P ((Q * H.mat * R) * Pprev) hsource ψ s
  have hφ'_cont : Continuous φ' :=
    continuous_interaction_deriv Hge H ((Q * H.mat * R) * Pprev) ψ
  have hφ0 : φ 0 = 0 := by
    ext x
    simp only [φ, unitaryEvol_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      P, projGe, Matrix.mulVec_diagonal]
    by_cases hx : m ≤ level x
    · have hne : level x ≠ 0 := by omega
      simp [hx, hψ_zero x hne]
    · simp [hx]
  have hφt_norm : ‖φ t‖ = occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ) := by
    rw [show φ t = Matrix.toEuclideanCLM (𝕜 := ℂ) ((unitaryEvol Hge t)ᴴ * P * unitaryEvol H t) ψ from
      (toEuclideanCLM_eq_toLp _ _).symm]
    dsimp [occNorm]
    rw [Matrix.mul_assoc, toEuclideanCLM_mul, toEuclideanCLM_mul]
    have hU : (unitaryEvol Hge t)ᴴ ∈ Matrix.unitaryGroup d ℂ := by
      rw [unitaryEvol_conjTranspose]
      exact unitaryEvol_unitary Hge (-t)
    exact norm_toEuclideanCLM_unitary hU _
  have hφ'_bound : ∀ s : ℝ,
      ‖φ' s‖ ≤ a * Real.sqrt m *
        occNorm level (m - 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ) := by
    intro s
    have hrew : φ' s = (-Complex.I) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol Hge s)ᴴ
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * R)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) Pprev (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ))) := by
      rw [← toEuclideanCLM_mul, ← toEuclideanCLM_mul, ← toEuclideanCLM_mul, toEuclideanCLM_eq_toLp]
      ext x
      simp only [φ', WithLp.ofLp_smul, Pi.smul_apply, Matrix.smul_mulVec, Matrix.mul_assoc]
    rw [hrew, norm_smul, norm_neg, Complex.norm_I, one_mul]
    have hU : (unitaryEvol Hge s)ᴴ ∈ Matrix.unitaryGroup d ℂ := by
      rw [unitaryEvol_conjTranspose]
      exact unitaryEvol_unitary Hge (-s)
    rw [norm_toEuclideanCLM_unitary hU]
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * H.mat * R))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) Pprev (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ))
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hblock (norm_nonneg _))
  have hocc_cont : Continuous (fun s : ℝ =>
      occNorm level (m - 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ)) :=
    continuous_occNorm_evol H level (m - 1) ψ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hφ_deriv s) (hφ'_cont.intervalIntegrable 0 t)
  rw [hφ0, sub_zero] at hftc
  calc occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ)
      = ‖φ t‖ := hφt_norm.symm
    _ = ‖∫ s in (0 : ℝ)..t, φ' s‖ := by rw [hftc]
    _ ≤ ∫ s in (0 : ℝ)..t, ‖φ' s‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0 : ℝ)..t, a * Real.sqrt m *
          occNorm level (m - 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ) :=
        intervalIntegral.integral_mono_on ht (hφ'_cont.norm.intervalIntegrable 0 t)
          ((continuous_const.mul hocc_cont).intervalIntegrable 0 t)
          (fun s _ => hφ'_bound s)
    _ = a * Real.sqrt m *
          ∫ s in (0 : ℝ)..t, occNorm level (m - 1) (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ) :=
        intervalIntegral.integral_const_mul _ _

open scoped Matrix.Norms.L2Operator in
/-- **Lemma A.5 (`lem:occupation` — Occupation bound):**
    A state `ψ` (`‖ψ‖ ≤ 1`) starts at level `0` under a tridiagonal Hamiltonian whose
    `(m - 1) → m` transition block has L2 operator norm at most `a √m`. Then at any time
    `t ≥ 0`, the norm on levels `≥ m` is at most `(a t)^m / √(m!)`. -/
theorem lem_occupation {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (level : d → ℕ) (ψ : EuclideanSpace ℂ d)
    (hψ_norm : ‖ψ‖ ≤ 1)
    (hψ_zero : ∀ x : d, level x ≠ 0 → ψ.ofLp x = 0)
    (hH_tridiag : ∀ x y : d, level x + 1 < level y ∨ level y + 1 < level x → H.mat x y = 0)
    {a : ℝ} (ha : 0 ≤ a)
    (hH_block : ∀ m : ℕ, 1 ≤ m → ‖projEq level m * H.mat * projEq level (m - 1)‖ ≤ a * Real.sqrt m)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ) ≤
      (a * t) ^ m / Real.sqrt (Nat.factorial m) := by
  induction m generalizing t with
  | zero =>
    unfold occNorm
    rw [projGe_zero]
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix d d ℂ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H t) ψ := by
      ext x; simp [Matrix.ofLp_toEuclideanCLM]
    rw [h1, norm_toEuclideanCLM_unitary (unitaryEvol_unitary H t)]
    simpa using hψ_norm
  | succ k ih =>
    have hstep := occupation_duhamel_step H level ψ hψ_zero hH_tridiag (Nat.succ_pos k) ha ht
      (hH_block (k + 1) (Nat.succ_pos k))
    have hocc_cont : Continuous (fun s : ℝ =>
        occNorm level k (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol H s) ψ)) :=
      continuous_occNorm_evol H level k ψ
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht
      (hocc_cont.intervalIntegrable 0 t)
      ((((continuous_const.mul continuous_id).pow k).div_const _).intervalIntegrable 0 t)
      (fun s hs => ih hs.1)
    simp only [Pi.pow_apply, Pi.mul_apply, id_eq] at hmono
    have hint_pow : ∫ s in (0 : ℝ)..t, (a * s) ^ k / Real.sqrt (Nat.factorial k) =
        (a ^ k / Real.sqrt (Nat.factorial k)) * (t ^ (k + 1) / (k + 1 : ℝ)) := by
      have hrew : (fun s : ℝ => (a * s) ^ k / Real.sqrt (Nat.factorial k)) =
          fun s => (a ^ k / Real.sqrt (Nat.factorial k)) * s ^ k := by
        funext s; rw [mul_pow]; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      congr 1
      simp
    have hconst_nn : 0 ≤ a * Real.sqrt (k + 1 : ℕ) := mul_nonneg ha (Real.sqrt_nonneg _)
    have hcomb := hstep.trans (mul_le_mul_of_nonneg_left hmono hconst_nn)
    rw [hint_pow] at hcomb
    refine hcomb.trans (le_of_eq ?_)
    have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hsqrt_k1 : Real.sqrt (k + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk1_pos).ne'
    have hsqrt_fact : Real.sqrt (Nat.factorial k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfact_pos).ne'
    have hfact_succ : Real.sqrt (Nat.factorial (k + 1) : ℝ) =
        Real.sqrt (k + 1 : ℝ) * Real.sqrt (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul hk1_pos.le]
    rw [hfact_succ, mul_pow, pow_succ, pow_succ]
    push_cast
    field_simp [hk1_pos.ne', hsqrt_k1, hsqrt_fact]
    linear_combination (a ^ k * a * (t ^ k * t)) * Real.sq_sqrt hk1_pos.le

end WUP.WeakMeasurement
