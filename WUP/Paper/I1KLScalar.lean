import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! A countable scalar variational formula for relative entropy. -/
noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open Filter InformationTheory
open scoped ENNReal Topology

lemma klFun_dual_le (x g : ℝ) (hx : 0 ≤ x) :
    x * g + 1 - Real.exp g ≤ InformationTheory.klFun x := by
  rcases hx.eq_or_lt with h | hx
  · subst x
    simp [klFun, (Real.exp_pos g).le]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g - Real.log x)) hx.le
  rw [Real.exp_sub, Real.exp_log hx, mul_div_cancel₀ _ hx.ne'] at h
  unfold klFun
  linarith

theorem klFun_eq_iSup_rat (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (InformationTheory.klFun x) =
      ⨆ r : ℚ, ENNReal.ofReal (x * (r : ℝ) + 1 - Real.exp r) := by
  let C := ⨆ r : ℚ, ENNReal.ofReal (x * (r : ℝ) + 1 - Real.exp r)
  refine le_antisymm ?_ (iSup_le fun r => ENNReal.ofReal_le_ofReal (klFun_dual_le x r hx))
  change ENNReal.ofReal (klFun x) ≤ C
  have hreal (g : ℝ) : ENNReal.ofReal (x * g + 1 - Real.exp g) ≤ C := by
    have hc : IsClosed {z : ℝ | ENNReal.ofReal (x * z + 1 - Real.exp z) ≤ C} :=
      isClosed_le (ENNReal.continuous_ofReal.comp (show Continuous (fun z : ℝ => x * z + 1 - Real.exp z) by fun_prop)) continuous_const
    apply closure_minimal _ hc (Rat.denseRange_cast g)
    rintro _ ⟨r, rfl⟩
    exact le_iSup (fun r : ℚ => ENNReal.ofReal (x * (r : ℝ) + 1 - Real.exp r)) r
  rcases hx.eq_or_lt with h | hx
  · subst x
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_atBot)
    simp only [sub_zero, Function.comp_def] at ht
    simp only [klFun, zero_mul, sub_zero, zero_add] at hreal ⊢
    exact le_of_tendsto ht (Eventually.of_forall hreal)
  · simpa only [Real.exp_log hx, klFun, add_sub_right_comm] using hreal (Real.log x)

end WUP.LowerBounds.MeasurableAdaptiveProtocol
