import WUP.GeneralTomography.CompiledRetained

noncomputable section
open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace Matrix.Norms.L2Operator
open WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding
namespace WUP.WeakMeasurement
variable {d : Type} [Fintype d] [DecidableEq d]

set_option maxHeartbeats 1000000 in
/-- Generalize the one-qubit dilation in CompileSpace to arbitrary register types. -/
lemma gridDilation : ∀ (A : HermitianMat d ℂ), 0 ≤ A → A ≤ 1 →
      ∃ U : Matrix (QubitVec 1 × d) (QubitVec 1 × d) ℂ,
        U ∈ Matrix.unitaryGroup (QubitVec 1 × d) ℂ ∧ zeroBlock U = A.mat := by
    intro A hA0 hA1
    let U_eig : Matrix d d ℂ := A.H.eigenvectorUnitary
    have hUU : U_eig * U_eigᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp A.H.eigenvectorUnitary.2
    have hU'U : U_eigᴴ * U_eig = 1 := (Matrix.mem_unitaryGroup_iff').mp A.H.eigenvectorUnitary.2
    have hA_eq : A.mat = U_eig * Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ)) * U_eigᴴ := by
      have h1 := A.H.spectral_theorem
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h1
      simpa [U_eig, Function.comp_def] using h1
    let c_e : d → ℝ := fun e => A.H.eigenvalues e
    let s_e : d → ℝ := fun e => Real.sqrt (1 - (c_e e) ^ 2)
    have hcs : ∀ e, (c_e e) ^ 2 + (s_e e) ^ 2 = 1 := by
      intro e
      have h0 : 0 ≤ c_e e := (HermitianMat.zero_le_iff.mp hA0).eigenvalues_nonneg e
      have h1 : c_e e ≤ 1 := HermitianMat.le_smul_one_imp_eigenvalues_le A 1 (by simpa using hA1) e
      have hsub : 0 ≤ 1 - (c_e e) ^ 2 := by nlinarith
      dsimp only [s_e]; rw [Real.sq_sqrt hsub]; ring
    let B_mat : Matrix d d ℂ :=
      U_eig * Matrix.diagonal (fun e => (s_e e : ℂ)) * U_eigᴴ
    have hB_herm : B_matᴴ = B_mat := by
      dsimp only [B_mat]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      exact congrArg (fun M => U_eig * (M * U_eigᴴ)) (congrArg Matrix.diagonal (funext fun e => by simp))
    have hAB_comm : A.mat * B_mat = B_mat * A.mat := by
      have hL : A.mat * B_mat =
          U_eig * Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ) * (s_e e : ℂ)) * U_eigᴴ := by
        calc A.mat * B_mat
            = (U_eig * Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ)) * U_eigᴴ) *
              (U_eig * Matrix.diagonal (fun e => (s_e e : ℂ)) * U_eigᴴ) := congrArg₂ (· * ·) hA_eq rfl
          _ = U_eig * (Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ)) * (U_eigᴴ * U_eig) *
              Matrix.diagonal (fun e => (s_e e : ℂ))) * U_eigᴴ := by simp only [Matrix.mul_assoc]
          _ = U_eig * Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ) * (s_e e : ℂ)) * U_eigᴴ := by
              rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      have hR : B_mat * A.mat =
          U_eig * Matrix.diagonal (fun e => (s_e e : ℂ) * (A.H.eigenvalues e : ℂ)) * U_eigᴴ := by
        calc B_mat * A.mat
            = (U_eig * Matrix.diagonal (fun e => (s_e e : ℂ)) * U_eigᴴ) *
              (U_eig * Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ)) * U_eigᴴ) := congrArg₂ (· * ·) rfl hA_eq
          _ = U_eig * (Matrix.diagonal (fun e => (s_e e : ℂ)) * (U_eigᴴ * U_eig) *
              Matrix.diagonal (fun e => (A.H.eigenvalues e : ℂ))) * U_eigᴴ := by simp only [Matrix.mul_assoc]
          _ = U_eig * Matrix.diagonal (fun e => (s_e e : ℂ) * (A.H.eigenvalues e : ℂ)) * U_eigᴴ := by
              rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      rw [hL, hR]
      exact congrArg (fun M => U_eig * M * U_eigᴴ) (congrArg Matrix.diagonal (funext fun e => mul_comm _ _))
    have hA2B2 : A.mat * A.mat + B_mat * B_mat = 1 := by
      dsimp only [B_mat]
      have hA2 : A.mat * A.mat = U_eig * Matrix.diagonal (fun e => ((c_e e ^ 2 : ℝ) : ℂ)) * U_eigᴴ := by
        calc A.mat * A.mat
            = (U_eig * Matrix.diagonal (fun e => (c_e e : ℂ)) * U_eigᴴ) *
              (U_eig * Matrix.diagonal (fun e => (c_e e : ℂ)) * U_eigᴴ) := congrArg₂ (· * ·) hA_eq hA_eq
          _ = U_eig * (Matrix.diagonal (fun e => (c_e e : ℂ)) * (U_eigᴴ * U_eig) *
              Matrix.diagonal (fun e => (c_e e : ℂ))) * U_eigᴴ := by simp only [Matrix.mul_assoc]
          _ = U_eig * Matrix.diagonal (fun e => ((c_e e ^ 2 : ℝ) : ℂ)) * U_eigᴴ := by
              rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              exact congrArg (fun M => U_eig * M * U_eigᴴ)
                (congrArg Matrix.diagonal (funext fun e => by push_cast; ring))
      have hB2 : B_mat * B_mat = U_eig * Matrix.diagonal (fun e => ((s_e e ^ 2 : ℝ) : ℂ)) * U_eigᴴ := by
        dsimp only [B_mat]
        calc _ = U_eig * (Matrix.diagonal (fun e => (s_e e : ℂ)) * (U_eigᴴ * U_eig) *
              Matrix.diagonal (fun e => (s_e e : ℂ))) * U_eigᴴ := by simp only [Matrix.mul_assoc]
          _ = U_eig * Matrix.diagonal (fun e => ((s_e e ^ 2 : ℝ) : ℂ)) * U_eigᴴ := by
              rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              exact congrArg (fun M => U_eig * M * U_eigᴴ)
                (congrArg Matrix.diagonal (funext fun e => by push_cast; ring))
      rw [hA2, hB2, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      have h1 : Matrix.diagonal (fun e => ((c_e e ^ 2 : ℝ) : ℂ) + ((s_e e ^ 2 : ℝ) : ℂ)) = 1 := by
        rw [← Matrix.diagonal_one]; congr 1; ext e; norm_cast; exact hcs e
      rw [h1, Matrix.mul_one, hUU]
    let U_dil : Matrix (QubitVec 1 × d) (QubitVec 1 × d) ℂ :=
      Matrix.of fun p q =>
        if p.1 0 = 0 then (if q.1 0 = 0 then A.mat p.2 q.2 else B_mat p.2 q.2)
        else (if q.1 0 = 0 then B_mat p.2 q.2 else -A.mat p.2 q.2)
    refine ⟨U_dil, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.one_apply, Prod.mk.injEq]
      have hq1_sum : ∀ f : QubitVec 1 → ℂ, ∑ b : QubitVec 1, f b = f (fun _ => 0) + f (fun _ => 1) := by
        intro f
        let e1 : Qubit ≃ QubitVec 1 :=
          { toFun := fun c _ => c
            invFun := fun v => v 0
            left_inv := fun _ => rfl
            right_inv := fun v => funext fun i => by fin_cases i; rfl }
        rw [← Equiv.sum_comp e1, Fin.sum_univ_two]; rfl
      rw [hq1_sum]
      have hA_h : ∀ y z, star (A.mat y z) = A.mat z y := fun y z => by
        simpa [Matrix.conjTranspose_apply] using congrFun₂ A.H.eq z y
      have hB_h : ∀ y z, star (B_mat y z) = B_mat z y := fun y z => by
        simpa [Matrix.conjTranspose_apply] using congrFun₂ hB_herm z y
      have h1_ext : ∀ b₁ b₂ : QubitVec 1, b₁ = b₂ ↔ b₁ 0 = b₂ 0 := fun b₁ b₂ =>
        ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
      simp only [h1_ext]
      have hb1 : b₁ 0 = 0 ∨ b₁ 0 = 1 := by generalize b₁ 0 = c; fin_cases c <;> simp
      have hb2 : b₂ 0 = 0 ∨ b₂ 0 = 1 := by generalize b₂ 0 = c; fin_cases c <;> simp
      rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
      · simp only [U_dil, Matrix.of_apply, h1, h2, ↓reduceIte, one_ne_zero, true_and]
        simp_rw [hA_h, hB_h]
        have hmul := congrFun₂ hA2B2 x₁ x₂
        simp only [Matrix.add_apply, Matrix.mul_apply] at hmul
        exact hmul
      · simp only [U_dil, Matrix.of_apply, h1, h2, ↓reduceIte, zero_ne_one, one_ne_zero, false_and]
        simp_rw [star_neg, hA_h, hB_h, mul_neg, Finset.sum_neg_distrib]
        have hcm := congrFun₂ hAB_comm x₁ x₂
        simp only [Matrix.mul_apply] at hcm
        rw [hcm]; ring
      · simp only [U_dil, Matrix.of_apply, h1, h2, ↓reduceIte, one_ne_zero, false_and]
        simp_rw [hA_h, hB_h, neg_mul, Finset.sum_neg_distrib]
        have hcm := congrFun₂ hAB_comm x₁ x₂
        simp only [Matrix.mul_apply] at hcm
        rw [hcm]; ring
      · simp only [U_dil, Matrix.of_apply, h1, h2, ↓reduceIte, one_ne_zero, true_and]
        simp_rw [star_neg, hA_h, hB_h, neg_mul_neg]
        have hmul := congrFun₂ hA2B2 x₁ x₂
        simp only [Matrix.add_apply, Matrix.mul_apply] at hmul
        rw [add_comm]; exact hmul
    · ext x y
      change U_dil (0, x) (0, y) = A.mat x y
      simp [U_dil]
end WUP.WeakMeasurement
