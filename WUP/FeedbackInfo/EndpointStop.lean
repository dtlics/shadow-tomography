import WUP.FeedbackInfo.ScopeClosuresCore

noncomputable section
namespace WUP.FeedbackInfo
open MeasureTheory Set Filter

/-- The stop-work inequalities also hold when the density is unbounded
at the left endpoint. No monotonicity or sign condition at zero is needed. -/
theorem nonincreasing_stop_work_open_left {w a : ℝ → ℝ}
    (hw_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ w t)
    (hw_anti : AntitoneOn w (Ioc 0 1))
    (hw_int : IntervalIntegrable w volume 0 1)
    (ha : ContinuousOn a (Icc 0 1))
    (ha_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a t) :
    2 * ∫ t in (0 : ℝ)..1, w t * a t * (∫ s in (0 : ℝ)..t, a s) ≤
      (∫ t in (0 : ℝ)..1, Real.sqrt (w t) * a t) ^ 2 ∧
    (∫ t in (0 : ℝ)..1, Real.sqrt (w t) * a t) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, w t * a t ^ 2 := by
  let v (n : ℕ) (t : ℝ) := if t = 0 then (n : ℝ) else min (n : ℝ) (w t)
  have hv (n : ℕ) : AntitoneOn (v n) (Icc 0 1) := by
    intro s hs t ht hst
    by_cases h : s = 0
    · simp only [v, h, ite_true]
      split <;> simp
    have hs' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h)
    have ht' := hs'.trans_le hst
    simp only [v, ite_eq_right h, ite_eq_right ht'.ne']
    exact min_le_min le_rfl (hw_anti ⟨hs', hs.2⟩ ⟨ht', ht.2⟩ hst)
  have hvn (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ v n t := by
    unfold v
    split
    · positivity
    · next h => exact le_min (Nat.cast_nonneg _) (hw_nn t ⟨lt_of_le_of_ne ht.1 (Ne.symm h), ht.2⟩)
  have hvi (n : ℕ) : IntervalIntegrable (v n) volume 0 1 :=
    AntitoneOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hv n)
  have lim (F g : ℝ → ℝ) (hf : Continuous F) (hm : Monotone F) (hz : F 0 = 0)
      (hi : IntervalIntegrable (fun t => F (w t)) volume 0 1) (hg : ContinuousOn g (Icc 0 1)) :
      Tendsto (fun n => ∫ t in (0 : ℝ)..1, F (v n t) * g t) atTop
        (nhds (∫ t in (0 : ℝ)..1, F (w t) * g t)) := by
    have hg' : ContinuousOn g (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine tendsto_integral_of_dominated_convergence (fun t => ‖F (w t) * g t‖)
      (fun n => ?_) (hi.mul_continuousOn hg').1.norm (fun n => ?_) ?_
    · exact (hf.comp_aestronglyMeasurable (hvi n).1.aestronglyMeasurable).mul
        (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      have h0 : 0 ≤ F (v n t) := hz ▸ hm (hvn n t ⟨ht.1.le, ht.2⟩)
      have h1 : F (v n t) ≤ F (w t) := hm (by simp [v, ht.1.ne'])
      rw [norm_mul, norm_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans h1)]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt (w t)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [v, ht.1.ne', min_eq_right (hN.le.trans (Nat.cast_le.mpr hn))]
  have hprim : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, a s) (Icc 0 1) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) (μ := volume)
      (by rw [uIcc_of_le zero_le_one]; exact ha.integrableOn_Icc)
    rwa [uIcc_of_le zero_le_one] at hc
  have hsqrt : IntervalIntegrable (fun t => Real.sqrt (w t)) volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
    refine Integrable.mono' (hw_int.1.add (integrable_const (1 : ℝ)))
      (Real.continuous_sqrt.comp_aestronglyMeasurable hw_int.1.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt (w t) ≤ w t + 1
    nlinarith [Real.sq_sqrt (hw_nn t ht), sq_nonneg (Real.sqrt (w t) - 1), hw_nn t ht]
  have hl := (lim id _ continuous_id monotone_id rfl hw_int (ha.mul hprim)).const_mul (2 : ℝ)
  have hc := (lim Real.sqrt a Real.continuous_sqrt (fun _ _ h => Real.sqrt_le_sqrt h)
    Real.sqrt_zero hsqrt ha).pow 2
  have hr := lim id _ continuous_id monotone_id rfl hw_int (ha.pow 2)
  have hb (n : ℕ) := nonincreasing_stop_work_measurable (hvn n) (hv n) (hvi n) ha ha_nn
  simp only [id_eq, Pi.mul_apply, ← mul_assoc] at hl hr
  exact ⟨le_of_tendsto_of_tendsto hl hc (Eventually.of_forall fun n => (hb n).1),
    le_of_tendsto_of_tendsto hc hr (Eventually.of_forall fun n => (hb n).2)⟩

end WUP.FeedbackInfo

