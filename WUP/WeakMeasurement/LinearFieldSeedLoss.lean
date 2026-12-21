import WUP.WeakMeasurement.LinearFieldSeedCore
noncomputable section
open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace Matrix.Norms.L2Operator
open WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding
namespace WUP.WeakMeasurement
variable {d : Type} [Fintype d] [DecidableEq d]
variable {M T N B p : ℕ} {b X : ℝ}

lemma gridExp (S : Fin M → HermitianMat d ℂ) (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    (τ : MState d) (i : Fin M) : τ.exp_val (S i) - 0 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sub_zero]
  exact ⟨τ.exp_val_nonneg (hS i).1, (τ.exp_val_le_exp_val (hS i).2).trans (by simp)⟩

lemma gridEst (a : ℝ) (m : Fin M → Fin (N+1)) (i : Fin M) :
    keepEstVal a m 0 i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [keepEstVal, sub_zero, clip01]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma gridLoss {s y : Fin M → ℝ} (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) : ∑ i, (y i - s i)^2 ≤ (M : ℝ) := by
  calc
    _ ≤ ∑ _ : Fin M, (1:ℝ) := Finset.sum_le_sum fun i _ => by
      have h := hy i
      have k := hs i
      rw [sq_le_one_iff_abs_le_one]
      exact abs_le.mpr ⟨by linarith [h.1,k.2], by linarith [h.2,k.1]⟩
    _ = _ := by simp

private lemma gridClip {a x y δ : ℝ} (ha : 0 ≤ a) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hδ : 0 ≤ δ) (hd : y - x ≤ δ) : clip01 (a/x) - clip01 (a/y) ≤ δ := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := by linarith
  simp only [clip01, max_eq_right (le_min zero_le_one (div_nonneg ha hxp.le)),
    max_eq_right (le_min zero_le_one (div_nonneg ha hyp.le))]
  by_cases h : 1 ≤ a/y
  · rw [min_eq_left h]
    linarith [min_le_left (1:ℝ) (a/x)]
  rw [min_eq_right (le_of_not_ge h)]
  have hm := (le_div_iff₀ hxp).mp (min_le_right (1:ℝ) (a/x))
  have hu := min_le_left (1:ℝ) (a/x)
  have hl := le_min zero_le_one (div_nonneg ha hxp.le)
  rw [sub_le_comm, le_div_iff₀ hyp]
  nlinarith [mul_le_mul_of_nonneg_left hd hl]

lemma gridMean {α : Type} [Fintype α] (P : ProbDistribution α) (f : α → ℝ)
    (c : ℝ) (hf : ∀ i, f i ≤ c) : ∑ i, (P i : ℝ) * f i ≤ c := by
  calc
    _ ≤ ∑ i, (P i : ℝ) * c := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hf i) (prob_nonneg _ _)
    _ = c := by rw [← Finset.sum_mul, ProbDistribution.normalized, one_mul]

lemma gridRiskBounds (B N : ℕ) (S : Fin M → HermitianMat d ℂ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1) (τ : MState d) (b : ℝ) (u : Fin T → ℝ) :
    keepCondRisk B S (N:=N) τ b 0 u ∈ Set.Icc (0:ℝ) M := by
  unfold keepCondRisk
  dsimp only
  split
  · exact ⟨Finset.sum_nonneg fun m _ => mul_nonneg (prob_nonneg _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      gridMean _ _ _ fun m => gridLoss (gridExp S hS τ) (gridEst _ m)⟩
  · exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, gridLoss (gridExp S hS τ)
      (y:=fun _ => 0) fun _ => ⟨le_rfl,zero_le_one⟩⟩

lemma gridRiskDiff (P Q : ProbDistribution (Fin M → Fin (N+1)))
    (s : Fin M → ℝ) (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    {x y δ : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hd : |x-y| ≤ δ) :
    ∑ m, (P m : ℝ) * ∑ i, (keepEstVal x m 0 i - s i)^2 ≤
    (∑ m, (Q m : ℝ) * ∑ i, (keepEstVal y m 0 i - s i)^2) +
      2 * M * (δ + tvDist P Q) := by
  let f := fun (a:ℝ) (m : Fin M → Fin (N+1)) => ∑ i, (keepEstVal a m 0 i - s i)^2
  have hd0 := (abs_nonneg _).trans hd
  have hf (m : Fin M → Fin (N+1)) : f x m - f y m ≤ M * (2 * δ) := by
    unfold f
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _ : Fin M, 2 * δ := Finset.sum_le_sum fun i _ => by
        have hxy : |keepEstVal x m 0 i - keepEstVal y m 0 i| ≤ δ := by
          simp only [keepEstVal, sub_zero]
          exact abs_sub_le_iff.mpr ⟨gridClip (by positivity) hx hy hd0 (by linarith [(abs_le.mp hd).1]),
            gridClip (by positivity) hy hx hd0 (abs_le.mp hd).2⟩
        have a := gridEst x m i
        have b' := gridEst y m i
        have hsum : |keepEstVal x m 0 i - s i + (keepEstVal y m 0 i - s i)| ≤ 2 :=
          abs_le.mpr ⟨by linarith [a.1,b'.1,(hs i).2],by linarith [a.2,b'.2,(hs i).1]⟩
        rw [sq_sub_sq, sub_sub_sub_cancel_right]
        apply (le_abs_self _).trans
        rw [abs_mul]
        first | exact mul_le_mul hsum hxy (abs_nonneg _) (by norm_num)
              | rw [mul_comm]; exact mul_le_mul hsum hxy (abs_nonneg _) (by norm_num)
      _ = _ := by simp
  have hm := gridMean P _ _ hf
  have ht : ∑ m, ((P m : ℝ) - Q m) * f y m ≤ 2 * tvDist P Q * M := by
    unfold tvDist
    rw [← mul_assoc, show (2:ℝ)*(1/2)=1 by norm_num, one_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ => mul_le_mul (le_abs_self _) (gridLoss hs (gridEst y m))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (abs_nonneg _)
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib] at hm ht
  change ∑ m, (P m : ℝ) * f x m ≤ (∑ m, (Q m : ℝ) * f y m) + _
  linarith only [hm, ht]
end WUP.WeakMeasurement
