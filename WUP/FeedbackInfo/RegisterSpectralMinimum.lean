import WUP.FeedbackInfo.FullStatementChecks

noncomputable section
namespace WUP.FeedbackInfo
open Matrix WUP.Foundations WUP.WeakMeasurement
open scoped Kronecker HermitianMat RealInnerProductSpace

/-- A.3, preceding eq:binary-overview. Labels may repeat and the radius may vanish. -/
theorem binary_second_moment {d : Type} [Fintype d] [DecidableEq d]
    (T : QuantumTest d) (a r : ℝ)
    (hb : ∀ x, T.val x = a + r ∨ T.val x = a - r) :
    T.D = (2 * a) • T.R + (r ^ 2 - a ^ 2) • (1 : HermitianMat d ℂ) := by
  rw [QuantumTest.D, QuantumTest.R, ← T.povm.normalized, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul, ← add_smul]
  rcases hb x with h | h <;> rw [h] <;> congr 1 <;> ring

/-- A.3, eq:binary-overview, including the discarded scalar. -/
theorem binary_field_of_outcomes {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (T : Fin M → QuantumTest d) (a rad c_hat : Fin M → ℝ) (u γ : ℝ)
    (hbin : ∀ i, ∀ x : (T i).X, (T i).val x = a i + rad i ∨ (T i).val x = a i - rad i) :
    let F : HermitianMat d ℂ := (-16 * u ^ 2 / γ) • lossOp T c_hat
    let α : ℝ := (-16 * u ^ 2 / γ) * ∑ i : Fin M, (rad i ^ 2 - a i ^ 2 + c_hat i ^ 2)
    (weakMeasH F (fun i => (T i).R) u).mat =
      (∑ i : Fin M,
        (u : ℂ) • ((probeZ M i + ((32 * u * (c_hat i - a i) / γ : ℝ) : ℂ) •
          (1 : Matrix (QubitVec M) (QubitVec M) ℂ)) ⊗ₖ (T i).R.mat)) +
      (α : ℂ) • (1 : Matrix (QubitVec M × d) (QubitVec M × d) ℂ) := by

  exact binary_field_simplification T a rad c_hat u γ
    (fun i => binary_second_moment _ _ _ (hbin i))

variable {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]

def regLossOp (S : Fin M → HermitianMat d ℂ) (c : Fin M → ℝ) : HermitianMat d ℂ :=
  ∑ i, (S i ^ 2 - (2 * c i) • S i + (c i ^ 2) • (1 : HermitianMat d ℂ))

lemma regLossOp_expectation (S : Fin M → HermitianMat d ℂ) (τ : MState d) (c : Fin M → ℝ) :
    τ.exp_val (regLossOp S c) = regVarSum S τ + ∑ i, (τ.exp_val (S i) - c i) ^ 2 := by
  unfold regLossOp regVarSum MState.exp_val
  rw [inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ⟪τ.M, (1 : HermitianMat d ℂ)⟫ = 1 := by simp
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h1]
  ring

variable [Nonempty d]

/-- A.1, minimizing in either order for arbitrary Hermitian observables. -/
theorem reg_spectral_minimum (S : Fin M → HermitianMat d ℂ) :
    minRegVar S = sInf (Set.range fun c => lambdaMin (regLossOp S c)) ∧
    ∃ τ : MState d, regVarSum S τ = minRegVar S ∧
      lambdaMin (regLossOp S (fun i => τ.exp_val (S i))) = minRegVar S := by
  obtain ⟨τ, hτ⟩ := minRegVar_attained S
  have hl (c : Fin M → ℝ) : minRegVar S ≤ lambdaMin (regLossOp S c) := by
    obtain ⟨σ, hσ⟩ := exists_mstate_exp_val_eq_lambdaMin (regLossOp S c)
    rw [← hσ, regLossOp_expectation]
    exact (minRegVar_le S σ).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  let b := fun i => τ.exp_val (S i)
  have hb : lambdaMin (regLossOp S b) = minRegVar S := by
    apply le_antisymm _ (hl b)
    exact (lambdaMin_le_exp_val _ τ).trans (by simp [regLossOp_expectation, b, hτ])
  refine ⟨?_, τ, hτ, hb⟩
  have hm : IsLeast (Set.range fun c => lambdaMin (regLossOp S c)) (minRegVar S) :=
    ⟨⟨b, hb⟩, by rintro _ ⟨c, rfl⟩; exact hl c⟩
  exact hm.csInf_eq.symm

/-- A.1 retained data, with the center evaluated in the joint register state. -/
theorem avgRegister_spectral_minimum (h : ℕ) (R : Fin M → HermitianMat d ℂ) :
    let S := fun i => avgRegisterOp h (R i)
    minRegVar S = sInf (Set.range fun c => lambdaMin (regLossOp S c)) ∧
    ∃ τ : MState (Fin h → d), regVarSum S τ = minRegVar S ∧
      lambdaMin (regLossOp S (fun i => τ.exp_val (S i))) = minRegVar S :=
  reg_spectral_minimum _

end WUP.FeedbackInfo

