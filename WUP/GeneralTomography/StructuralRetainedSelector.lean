import WUP.GeneralTomography.StructuralRetainedHead

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix
set_option maxHeartbeats 1200000

variable {d : ℕ}

abbrev retainedTop (d : ℕ) (U : Matrix Qubit Qubit ℂ) :=
  liftSubsetMat (singleEmb (retainedHead d)) (mat1OfQubit U)

abbrev retainedSelect (A : Matrix (QubitVec d) (QubitVec d) ℂ) :=
  ctrlEmbeddedMat (retainedHead d) (retainedTail d) A

lemma retainedCons_mul (A B : Matrix (QubitVec (1+d)) (QubitVec (1+d)) ℂ)
    (x y : QubitVec (1+d)) :
    (A * B) x y = ∑ b : Qubit, ∑ u : QubitVec d,
      A x (retainedCons d (b,u)) * B (retainedCons d (b,u)) y := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (retainedCons d), Fintype.sum_prod_type]

lemma retainedTop_mul (R : Matrix Qubit Qubit ℂ)
    (U : Matrix (QubitVec (1+d)) (QubitVec (1+d)) ℂ) (b : Qubit) (x : QubitVec d)
    (y : QubitVec (1+d)) :
    (retainedTop d R * U) (retainedCons d (b,x)) y =
      ∑ c : Qubit, R b c * U (retainedCons d (c,x)) y := by
  rw [retainedCons_mul]
  simp [retainedTop, retainedCons_single, ite_mul]

lemma retainedSelect_mul_top (R : Matrix Qubit Qubit ℂ)
    (A : Matrix (QubitVec d) (QubitVec d) ℂ) (b c : Qubit) (x y : QubitVec d) :
    (retainedSelect A * retainedTop d R) (retainedCons d (b,x)) (retainedCons d (c,y)) =
      (if b = 1 then A else 1) x y * R b c := by
  rw [retainedCons_mul]
  simp [retainedTop, retainedCons_single, retainedSelect, retainedCons_ctrl, mul_ite, ite_mul]

lemma retainedSelect_switch (R : Matrix Qubit Qubit ℂ)
    (A B : Matrix (QubitVec d) (QubitVec d) ℂ) (b c : Qubit) (x y : QubitVec d) :
    (retainedSelect A * (retainedTop d pauliX1Mat * (retainedSelect B * retainedTop d R)))
        (retainedCons d (b,x)) (retainedCons d (c,y)) =
      if b = 1 then A x y * R 0 c else B x y * R 1 c := by
  rw [retainedCons_mul]
  simp only [retainedSelect, retainedCons_ctrl, retainedTop_mul, retainedSelect_mul_top,
    Fin.sum_univ_two, pauliX1Mat]
  fin_cases b <;> simp [Matrix.one_apply, mul_ite, ite_mul]

def retainedOutRot (t : ℝ) (u v : ℂ) : Matrix Qubit Qubit ℂ :=
  realRot2 (Real.sqrt (1-t)) (-Real.sqrt t) * Matrix.diagonal (fun b => if b = 1 then u else v)

lemma retainedOutRot_unitary (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    retainedOutRot t u v ∈ Matrix.unitaryGroup Qubit ℂ := by
  apply Submonoid.mul_mem
  · exact realRot2_mem_unitary (by rw [neg_sq, Real.sq_sqrt ht, Real.sq_sqrt (sub_nonneg.mpr ht')]; ring)
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext b
    by_cases h : b = 1 <;>
      simp [h, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, hv]

lemma retainedSelector_entry (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (u v : ℂ) (A B : Matrix (QubitVec d) (QubitVec d) ℂ) (x y : QubitVec d) :
    (retainedTop d (retainedOutRot t u v) * (retainedSelect A * (retainedTop d pauliX1Mat *
      (retainedSelect B * retainedTop d (realRot2 (Real.sqrt t) (Real.sqrt (1-t)))))))
      (splitAddEquiv 1 d (0,x)) (splitAddEquiv 1 d (0,y)) =
      (((t : ℂ) * u) • A + (((1-t : ℝ) : ℂ) * v) • B) x y := by
  rw [show splitAddEquiv 1 d (0,x) = retainedCons d (0,x) from rfl,
    show splitAddEquiv 1 d (0,y) = retainedCons d (0,y) from rfl]
  rw [retainedTop_mul, Fin.sum_univ_two, retainedSelect_switch, retainedSelect_switch]
  simp [retainedOutRot, Matrix.mul_diagonal, realRot2]
  have h₀ : (Real.sqrt t : ℂ)^2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht
  have h₁ : (Real.sqrt (1-t) : ℂ)^2 = 1 - (t : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr ht')
  linear_combination (u * A x y) * h₀ + (v * B x y) * h₁

end WUP.GeneralTomography

