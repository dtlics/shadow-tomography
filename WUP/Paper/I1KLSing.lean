import WUP.Paper.I1Measure

/-! A two-cell test detects failure of absolute continuity. -/

noncomputable section
namespace WUP.LowerBounds.MeasurableAdaptiveProtocol
open MeasureTheory
open scoped ENNReal

theorem entropyTest_singular {X : Type} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ¬ μ ≪ ν) :
    (⨆ t : EntropyTest X, ENNReal.ofReal ((∑ j, (μ (t.cell j)).toReal * (1 + t.g j)) -
      ∑ j, (ν (t.cell j)).toReal * Real.exp (t.g j))) = ⊤ := by
  classical
  unfold Measure.AbsolutelyContinuous at h
  push Not at h
  obtain ⟨s, hν, hμ⟩ := h
  let A := toMeasurable ν s
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hzero : ν A = 0 := (measure_toMeasurable s).trans hν
  have hp : 0 < (μ A).toReal := ENNReal.toReal_pos
    (ne_of_gt ((pos_iff_ne_zero.mpr hμ).trans_le
      (measure_mono (subset_toMeasurable ν s)))) (measure_ne_top _ _)
  let F := fun t : EntropyTest X => ENNReal.ofReal ((∑ j, (μ (t.cell j)).toReal * (1 + t.g j)) -
    ∑ j, (ν (t.cell j)).toReal * Real.exp (t.g j))
  change (⨆ t, F t) = ⊤
  by_contra hfin
  let C := (⨆ t, F t).toReal
  let a := (C + 2) / (μ A).toReal
  let t : EntropyTest X := ⟨2, (fun x => if x ∈ A then 0 else 1),
    Measurable.ite hA measurable_const measurable_const, fun j => if j = 0 then a else 0⟩
  have hcell : t.cell 0 = A := by
    ext x
    by_cases hx : x ∈ A <;> simp [EntropyTest.cell, t, hx]
  have h₁ : (ν (t.cell 1)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (show ν (t.cell 1) ≤ 1 from prob_le_one)
  have hbig : ENNReal.ofReal (C + 1) ≤ F t := by
    apply ENNReal.ofReal_le_ofReal
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hcell, hzero]
    have hprod : (μ A).toReal * a = C + 2 := mul_div_cancel₀ _ hp.ne'
    have hg : t.g 0 = a := rfl
    have hg' : t.g 1 = 0 := by simp [t]
    rw [hg, hg', Real.exp_zero, ENNReal.toReal_zero]
    linarith [ENNReal.toReal_nonneg (a := μ (t.cell 1))]
  have hle : C + 1 ≤ C := by
    have ht := ENNReal.toReal_mono hfin (hbig.trans (le_iSup F t))
    rwa [ENNReal.toReal_ofReal (by unfold C; positivity)] at ht
  linarith

end WUP.LowerBounds.MeasurableAdaptiveProtocol
