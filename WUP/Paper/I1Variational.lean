import WUP.Paper.I1KLScalar
import WUP.Paper.I1KLMax
import WUP.Paper.I1KLSing

/-! # Finite measurable tests recover the full Kullback–Leibler divergence -/

noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open MeasureTheory Finset InformationTheory
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma integral_entropyTest (t : EntropyTest X) (a : Fin t.m → ℝ) :
    Integrable (fun x => a (t.f x)) μ ∧
      (∫ x, a (t.f x) ∂μ) = ∑ j, (μ (t.cell j)).toReal * a j := by
  let F (j : Fin t.m) := (t.cell j).indicator (fun _ => a j)
  have hi (j : Fin t.m) (_ : j ∈ univ) : Integrable (F j) μ :=
    (integrable_const _).indicator (t.measurable_cell j)
  have he : (fun x => a (t.f x)) = fun x => ∑ j, F j x := by
    funext x
    rw [sum_eq_single (t.f x)]
    · exact (Set.indicator_of_mem (show x ∈ t.cell (t.f x) from rfl) (fun _ => a (t.f x))).symm
    · intro j _ hj
      exact Set.indicator_of_notMem (show x ∉ t.cell j from Ne.symm hj) _
    · simp
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun j _ => integral_indicator_const (a j) (t.measurable_cell j)

private def dualDensity (t : EntropyTest X) (x : X) : ℝ :=
  (μ.rnDeriv ν x).toReal * t.g (t.f x) + 1 - Real.exp (t.g (t.f x))

private lemma integral_dualDensity (h : μ ≪ ν) (t : EntropyTest X) :
    Integrable (dualDensity μ ν t) ν ∧
      (∫ x, dualDensity μ ν t x ∂ν) =
        (∑ j, (μ (t.cell j)).toReal * (1 + t.g j)) -
          ∑ j, (ν (t.cell j)).toReal * Real.exp (t.g j) := by
  obtain ⟨hg, _⟩ := integral_entropyTest μ t t.g
  obtain ⟨_, ea⟩ := integral_entropyTest μ t (fun j => 1 + t.g j)
  obtain ⟨hb, eb⟩ := integral_entropyTest ν t (fun j => Real.exp (t.g j))
  have hi := (integrable_toReal_rnDeriv_mul_iff h).mpr hg
  have hi' : Integrable (fun x => (μ.rnDeriv ν x).toReal * t.g (t.f x) + 1) ν :=
    hi.add (integrable_const (1 : ℝ))
  refine ⟨hi'.sub hb, ?_⟩
  unfold dualDensity
  rw [integral_sub hi' hb, integral_add hi (integrable_const _),
    integral_toReal_rnDeriv_mul h, eb, ← ea, integral_add (integrable_const _) hg]
  simp [add_comm]

omit [IsProbabilityMeasure ν] in
private lemma ofReal_integral_le_pos {f : X → ℝ} (hi : Integrable f ν) :
    ENNReal.ofReal (∫ x, f x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

/-- The supremum over finite-valued measurable tests equals relative entropy,
including when the divergence is infinite. -/
theorem klDiv_eq_iSup_entropyTest :
    InformationTheory.klDiv μ ν = ⨆ t : EntropyTest X, ENNReal.ofReal
      ((∑ j, (μ (t.cell j)).toReal * (1 + t.g j)) -
        ∑ j, (ν (t.cell j)).toReal * Real.exp (t.g j)) := by
  by_cases h : μ ≪ ν
  swap
  · rw [klDiv_of_not_ac h, entropyTest_singular μ ν h]
  rw [klDiv_eq_lintegral_klFun_of_ac h]
  apply le_antisymm
  · let f := fun x => (μ.rnDeriv ν x).toReal
    have hf : Measurable f := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
    let F := fun (r : ℚ) x => ENNReal.ofReal (f x * (r : ℝ) + 1 - Real.exp r)
    have hF (r : ℚ) : Measurable (F r) :=
      (((hf.mul_const _).add_const _).sub_const _).ennreal_ofReal
    have hs : ∃ s : Set ℚ, s.Countable ∧ ∀ x, (⨆ j, F j x) = ⨆ j : s, F j x := by
      refine ⟨Set.univ, Set.countable_univ, fun x => le_antisymm ?_ ?_⟩
      · exact iSup_le fun j => le_iSup (fun k : (Set.univ : Set ℚ) => F k x) ⟨j, trivial⟩
      · exact iSup_le fun j => le_iSup (fun k => F k x) j.val
    simp_rw [klFun_eq_iSup_rat _ ENNReal.toReal_nonneg]
    refine (lintegral_iSup_bound ν F hF hs ?_).2
    intro s
    obtain ⟨t, ht⟩ := entropyTest_max f hf s
    obtain ⟨hi, he⟩ := integral_dualDensity μ ν h t
    refine le_iSup_of_le t ?_
    rw [← he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (ht x).1)]
    exact lintegral_mono fun x => iSup_le fun j =>
      ENNReal.ofReal_le_ofReal ((ht x).2 j.val j.property)
  · refine iSup_le fun t => ?_
    obtain ⟨hi, he⟩ := integral_dualDensity μ ν h t
    rw [← he]
    exact (ofReal_integral_le_pos ν hi).trans (lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal (klFun_dual_le _ _ ENNReal.toReal_nonneg))

end WUP.LowerBounds.MeasurableAdaptiveProtocol
