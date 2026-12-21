import WUP.WeakMeasurement.LinearFieldTransferCore

/-! Appendix B. Recovering estimates for the original observables after the circle embedding. -/
noncomputable section
namespace WUP.WeakMeasurement
open BigOperators Matrix WUP.Foundations
open scoped Matrix.Norms.L2Operator ComplexOrder HermitianMat

variable {d : Type} [Fintype d] [DecidableEq d] {M : ℕ}

def linearBase (R : Fin M → HermitianMat d ℂ) (i : Fin M) : HermitianMat d ℂ :=
  (1 / (2 * Real.sqrt (M : ℝ))) • (R i + (1 / 2 : ℝ) • 1)

def linearD (R : Fin M → HermitianMat d ℂ) : HermitianMat d ℂ :=
  ∑ i, linearBase R i ^ 2

def linearTests (R : Fin M → HermitianMat d ℂ) : Fin (M+1) → HermitianMat d ℂ :=
  Fin.snoc (linearBase R) (hermitianFunc (linearD R) (fun x => Real.sqrt (1 - x)))

lemma linearD_bounds (hM : 1 ≤ M) (R : Fin M → HermitianMat d ℂ)
    (hR : ∀ i, ‖(R i).mat‖ ≤ 1 / 2) (τ : MState d) :
    0 ≤ linearD R ∧ linearD R ≤ (1/4 : ℝ) • 1 :=
  (optional_linear_field_variance hM R hR τ).2.2.1

private lemma circle_upper (S : Fin M → HermitianMat d ℂ)
    (h : (∑ i, S i ^ 2) = 1) (i : Fin M) : S i ≤ 1 := by
  have hn (A : HermitianMat d ℂ) : 0 ≤ A ^ 2 := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
    simpa [A.H] using Matrix.posSemidef_conjTranspose_mul_self A.mat
  have hi : S i ^ 2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun j => S j ^ 2) (fun j _ => hn _) (Finset.mem_univ i)
  have ha := (HermitianMat.le_iff.mp hi).add (HermitianMat.zero_le_iff.mp (hn (1 - S i)))
  rw [HermitianMat.le_iff]
  have he : (1 - S i).mat = (1/2 : ℂ) • ((1 - S i ^ 2).mat + ((1 - S i) ^ 2).mat) := by
    simp only [HermitianMat.mat_sub, HermitianMat.mat_pow, HermitianMat.mat_one, sq,
      sub_mul, mul_sub, one_mul, mul_one]
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply]
    ring
  rw [he]
  exact ha.smul (by simpa using (Complex.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)))

theorem linearTests_spec (hM : 1 ≤ M) (R : Fin M → HermitianMat d ℂ)
    (hR : ∀ i, ‖(R i).mat‖ ≤ 1 / 2) (τ : MState d) :
    (∀ i, 0 ≤ linearTests R i ∧ linearTests R i ≤ 1) ∧
    (∑ i, linearTests R i ^ 2) = 1 ∧
    4 * (M:ℝ) * regVarSum (linearTests R) τ ≤ 4/3 * regVarSum R τ := by
  obtain ⟨hn, hs, _, hsq, _, _, _, hv⟩ := optional_linear_field_variance hM R hR τ
  have he : (∑ i, linearTests R i ^ 2) = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [linearTests, Fin.snoc_castSucc, Fin.snoc_last]
    exact hsq
  refine ⟨fun i => ⟨?_, circle_upper _ he i⟩, he, ?_⟩
  · induction i using Fin.lastCases with
    | last => simp only [linearTests, Fin.snoc_last]; exact hs
    | cast i => simp only [linearTests, Fin.snoc_castSucc]; exact hn i
  · unfold regVarSum
    rw [Fin.sum_univ_castSucc]
    simp only [linearTests, Fin.snoc_castSucc, Fin.snoc_last]
    exact hv

/-- Discard the auxiliary coordinate, undo the scale, then remove the half shift. -/
def rescaledLoss (R : Fin M → HermitianMat d ℂ) (τ : MState d) (y : Fin (M+1) → ℝ) : ℝ :=
  ∑ i : Fin M, (2 * Real.sqrt (M : ℝ) * y i.castSucc - 1 / 2 - τ.exp_val (R i)) ^ 2

lemma rescaledLoss_le (hM : 1 ≤ M) (R : Fin M → HermitianMat d ℂ)
    (τ : MState d) (y : Fin (M+1) → ℝ) :
    rescaledLoss R τ y ≤ 4 * (M : ℝ) * ∑ i : Fin (M+1), (y i - (τ.exp_val (linearTests R i) - 0)) ^ 2 := by
  have hp : 0 < (M : ℝ) := by exact_mod_cast hM
  have hr : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hp
  rw [Fin.sum_univ_castSucc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
  rw [Finset.mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [linearTests, Fin.snoc_castSucc, linearBase, MState.exp_val_smul,
    MState.exp_val_add, MState.exp_val_one, sub_zero, mul_one]
  have he : 2 * Real.sqrt (M : ℝ) * y i.castSucc - 1 / 2 - τ.exp_val (R i) =
      2 * Real.sqrt (M : ℝ) * (y i.castSucc - 1 / (2 * Real.sqrt (M : ℝ)) *
        (τ.exp_val (R i) + 1 / 2)) := by field_simp; ring
  rw [he, mul_pow, mul_pow, Real.sq_sqrt hp.le]
  ring

def rescaledCondRisk (B : ℕ) {T N : ℕ} (R : Fin M → HermitianMat d ℂ)
    (P : Fin (M+1) → HermitianMat d ℂ) (τ : MState d) (b : ℝ) (u : Fin T → ℝ) : ℝ :=
  let ρ_init : MState (KeepSpace B (M+1) T N d) :=
    (productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T (M+1) N)
  let ρ_final : MState (KeepSpace B (M+1) T N d) :=
    mstateConj (linearRun B P b u) (linearRun_unitary B P b u) ρ_init
  match keepCrossing T b u with
  | some j =>
      let β : ℝ := keepBetaRaw T u j.succ
      ∑ m : Fin (M+1) → Fin (N+1),
        ((keepCountPOVM (B := B) (d_reg := d) j).measure ρ_final m : ℝ) *
          rescaledLoss R τ (keepEstVal β m 0)
  | none => rescaledLoss R τ (fun _ => 0)

lemma rescaledCondRisk_le (B : ℕ) {T N : ℕ} (hM : 1 ≤ M) (R : Fin M → HermitianMat d ℂ)
    (P : Fin (M+1) → HermitianMat d ℂ) (τ : MState d) (b : ℝ) (u : Fin T → ℝ) :
    rescaledCondRisk (N:=N) B R P τ b u ≤
      4 * (M:ℝ) * linearCondRisk (N:=N) B (linearTests R) P τ b u := by
  unfold rescaledCondRisk linearCondRisk
  cases hk : keepCrossing T b u with
  | none => exact rescaledLoss_le hM R τ (fun _ => 0)
  | some j =>
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [mul_left_comm (4 * (M : ℝ))]
    refine mul_le_mul_of_nonneg_left (rescaledLoss_le hM R τ (keepEstVal (keepBetaRaw T u j.succ) m 0)) ?_
    exact prob_nonneg _ m

end WUP.WeakMeasurement


