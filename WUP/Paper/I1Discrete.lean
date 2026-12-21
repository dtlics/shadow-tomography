import WUP.Paper.I1Finite
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The extended discrete KL used for POVMs agrees with Mathlib's relative entropy. -/
noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open WUP.Foundations Finset Classical MeasureTheory
open scoped ENNReal

variable {m : ℕ}

/-- Probability measure induced by the probabilities of a finite measurement. -/
def discreteLaw (p : ProbDistribution (Fin m)) : Measure (Fin m) :=
  ∑ x, ENNReal.ofReal (p x : ℝ) • Measure.dirac x

lemma discreteLaw_singleton (p : ProbDistribution (Fin m)) (x : Fin m) :
    discreteLaw p {x} = ENNReal.ofReal (p x : ℝ) := by
  simp [discreteLaw, Measure.finsetSum_apply, Measure.smul_apply, Set.indicator, eq_comm]

instance (p : ProbDistribution (Fin m)) : IsProbabilityMeasure (discreteLaw p) where
  measure_univ := by
    simp only [discreteLaw, Measure.finsetSum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => prob_nonneg p i), p.normalized,
      ENNReal.ofReal_one]

lemma discreteLaw_ac_iff (p q : ProbDistribution (Fin m)) :
    discreteLaw p ≪ discreteLaw q ↔ AbsCont p q := by
  constructor
  · intro h x hx
    have hp := h (show discreteLaw q {x} = 0 by rw [discreteLaw_singleton, hx, ENNReal.ofReal_zero])
    rw [discreteLaw_singleton, ENNReal.ofReal_eq_zero] at hp
    exact le_antisymm hp (prob_nonneg p x)
  · intro h s hs
    rw [discreteLaw, Measure.finsetSum_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hi : i ∈ s
    · have hq := measure_mono_null (Set.singleton_subset_iff.mpr hi) hs
      rw [discreteLaw_singleton, ENNReal.ofReal_eq_zero] at hq
      rw [h i (le_antisymm hq (prob_nonneg q i)), ENNReal.ofReal_zero, zero_mul]
    · simp [hi]

lemma extendedDiscreteKL_eq_klDiv (p q : ProbDistribution (Fin m)) :
    extendedDiscreteKL p q = InformationTheory.klDiv (discreteLaw p) (discreteLaw q) := by
  by_cases h : AbsCont p q
  · have ha := (discreteLaw_ac_iff p q).mpr h
    have hi : Integrable (llr (discreteLaw p) (discreteLaw q)) (discreteLaw p) :=
      Integrable.of_finite
    rw [extendedDiscreteKL, ite_eq_left h, InformationTheory.klDiv_of_ac_of_integrable ha hi,
      measureReal_def, measureReal_def, measure_univ, measure_univ, add_sub_cancel_right,
      integral_fintype hi]
    apply congrArg ENNReal.ofReal
    unfold klDiv
    refine sum_congr rfl fun x _ => ?_
    rw [measureReal_def, discreteLaw_singleton, ENNReal.toReal_ofReal (prob_nonneg p x),
      smul_eq_mul]
    by_cases hx : (p x : ℝ) = 0
    · simp [hx]
    have hq : (q x : ℝ) ≠ 0 := mt (h x) hx
    have hr := Measure.setLIntegral_rnDeriv ha {x}
    rw [lintegral_singleton, discreteLaw_singleton, discreteLaw_singleton] at hr
    have ht := congrArg ENNReal.toReal hr
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (prob_nonneg q x),
      ENNReal.toReal_ofReal (prob_nonneg p x)] at ht
    rw [ite_eq_right hx, llr, (eq_div_iff hq).mpr ht]
  · rw [extendedDiscreteKL, ite_eq_right h,
      InformationTheory.klDiv_of_not_ac (mt (discreteLaw_ac_iff p q).mp h)]

end WUP.LowerBounds.MeasurableAdaptiveProtocol
