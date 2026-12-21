import WUP.WeakMeasurement.LinearFieldRescale

/-! Measurability and integrability of the stopped linear-field count readout. -/

noncomputable section
namespace WUP.WeakMeasurement

open BigOperators Matrix MeasureTheory Set WUP.Foundations
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

variable {d : Type} [Fintype d] [DecidableEq d]

private lemma measurable_piecewise_entries {α : Type} [MeasurableSpace α] {K : ℕ}
    (H : α → Fin K → HermitianMat d ℂ) (t : α → Fin K → ℝ)
    (hH : ∀ j x y, Measurable (fun a => (H a j).mat x y))
    (ht : ∀ j, Measurable (fun a => t a j)) (x y : d) :
    Measurable (fun a => piecewiseUnitary (H a) (t a) x y) := by
  induction K generalizing x y with
  | zero => simp only [piecewiseUnitary]; exact measurable_const
  | succ k ih =>
    simp only [piecewiseUnitary, Matrix.mul_apply]
    refine Finset.measurable_sum _ fun z _ => ?_
    exact (measurable_unitaryEvol (H := fun a => H a (Fin.last k))
      (hH (Fin.last k)) (ht (Fin.last k)) x z).mul
      (ih (fun a j => H a j.castSucc) (fun a j => t a j.castSucc)
        (fun j => hH j.castSucc) (fun j => ht j.castSucc) z y)

lemma linear_measurable_beta (T : ℕ) (k : Fin (T+1)) :
    Measurable (fun u => keepBetaRaw T u k) := by
  unfold keepBetaRaw
  exact measurable_const.mul (Finset.measurable_prod _ fun a _ =>
    measurable_const.mul ((measurable_pi_apply _).pow_const 2))

private lemma linear_measurable_active (T : ℕ) (b : ℝ) (j : Fin T) :
    MeasurableSet {u | keepActive T b u j} := by
  have hset : {u | keepActive T b u j} =
      ⋂ k ∈ Finset.univ.filter (fun k : Fin T => k.val < j.val),
        {u | keepBetaRaw T u k.succ < b} := by
    ext u; simp [keepActive]
  rw [hset]
  exact Finset.measurableSet_biInter _ fun k _ =>
    measurableSet_lt (linear_measurable_beta T k.succ) measurable_const

lemma measurable_linearRun (B : ℕ) {M T N : ℕ} (P : Fin (M+1) → HermitianMat d ℂ)
    (b : ℝ) (x y : KeepSpace B (M+1) T N d) :
    Measurable (fun u => linearRun B P b u x y) := by
  unfold linearRun
  refine measurable_piecewise_entries
    (fun u j => optionalLinearFieldPulse 4096 j (min (keepBetaRaw T u j.castSucc) b) P)
    (keepEffTime T b) ?_ ?_ x y
  · intro j a c
    simp only [optionalLinearFieldPulse]
    exact (Complex.continuous_ofReal.measurable.comp
      ((linear_measurable_beta T j.castSucc).min measurable_const)).mul measurable_const
  · intro j
    exact Measurable.ite (linear_measurable_active T b j)
      ((measurable_pi_apply j).pow_const 2) measurable_const

private lemma measurable_conj_prob {α ι : Type} [MeasurableSpace α] [Fintype ι]
    (U : α → Matrix d d ℂ) (hU : ∀ a, U a ∈ Matrix.unitaryGroup d ℂ)
    (hm : ∀ i j, Measurable (fun a => U a i j))
    (ρ : MState d) (E : POVM ι d) (m : ι) :
    Measurable (fun a => (E.measure (mstateConj (U a) (hU a) ρ) m : ℝ)) := by
  change Measurable (fun a => ((E.mats m).mat * (U a * ρ.m * (U a)ᴴ)).trace.re)
  refine Complex.continuous_re.measurable.comp
    (f := fun a => ((E.mats m).mat * (U a * ρ.m * (U a)ᴴ)).trace) ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      (Finset.measurable_sum _ fun l _ => (hm j l).mul measurable_const).mul
        (Complex.continuous_conj.measurable.comp (hm i k)))

/-- The readout is integrable for every continuous postprocessing of its clipped values,
including arbitrary affine rescaling and discarding the added coordinate. -/
lemma boxInt_linearLoss (B : ℕ) {M T N : ℕ} (P : Fin (M+1) → HermitianMat d ℂ)
    (τ : MState d) (b : ℝ) (F : (Fin (M+1) → ℝ) → ℝ) (hF : Continuous F) :
    BoxInt T (fun u =>
      let ρ_init : MState (KeepSpace B (M+1) T N d) :=
        (productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T (M+1) N)
      let ρ_final := mstateConj (linearRun B P b u) (linearRun_unitary B P b u) ρ_init
      match keepCrossing T b u with
      | some j => ∑ m : Fin (M+1) → Fin (N+1),
          ((keepCountPOVM (B := B) (d_reg := d) j).measure ρ_final m : ℝ) *
            F (keepEstVal (keepBetaRaw T u j.succ) m 0)
      | none => F 0) := by
  classical
  let ρ : MState (KeepSpace B (M+1) T N d) :=
    (productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T (M+1) N)
  let p := fun j u => (keepCountPOVM (B := B) (M := M+1) (N := N) (d_reg := d) j).measure
    (mstateConj (linearRun B P b u) (linearRun_unitary B P b u) ρ)
  let L := fun (j : Fin T) (m : Fin (M+1) → Fin (N+1)) u =>
    F (keepEstVal (keepBetaRaw T u j.succ) m 0)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin (M+1) → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hF.continuousOn
  have hz : ‖F 0‖ ≤ C := hC 0 ⟨le_rfl, fun _ => zero_le_one⟩
  refine boxInt_of_measurable_bounded ?_ ((norm_nonneg _).trans hz) ?_
  · have hsome : ∀ j : Fin T, MeasurableSet {u | keepCrossing T b u = some j} := by
      intro j
      simp only [keepCrossing_eq_some_iff, ofPred_and]
      exact (linear_measurable_active T b j).inter
        (measurableSet_le measurable_const (linear_measurable_beta T j.succ))
    have hnone : MeasurableSet {u | keepCrossing T b u = none} := by
      simp only [keepCrossing_eq_none_iff, ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_lt (linear_measurable_beta T j.succ) measurable_const
    let g := fun u => (∑ j : Fin T, if keepCrossing T b u = some j then
        ∑ m, (p j u m : ℝ) * L j m u else 0) +
        (if keepCrossing T b u = none then F 0 else 0)
    have hg : Measurable g := by
      refine Measurable.add (Finset.measurable_sum _ fun j _ => ?_)
        (Measurable.ite hnone measurable_const measurable_const)
      refine Measurable.ite (hsome j) ?_ measurable_const
      refine Finset.measurable_sum _ fun m _ => Measurable.mul ?_ ?_
      · exact measurable_conj_prob (linearRun B P b) (linearRun_unitary B P b)
          (measurable_linearRun B P b) ρ (keepCountPOVM j) m
      · refine hF.measurable.comp (f := fun u => keepEstVal (keepBetaRaw T u j.succ) m 0) ?_
        refine Measurable.of_eval fun i => ?_
        unfold keepEstVal clip01
        exact (measurable_const.max (measurable_const.min
          (measurable_const.div (linear_measurable_beta T j.succ)))).sub measurable_const
    convert hg using 1
    funext u
    dsimp only [g]
    cases hc : keepCrossing T b u with
    | none => simp
    | some j =>
      rw [Finset.sum_eq_single j]
      · simp [p, L, ρ]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
  · intro u _
    dsimp only
    cases hc : keepCrossing T b u with
    | none => exact hz
    | some j =>
      change ‖∑ m, (p j u m : ℝ) * L j m u‖ ≤ C
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ m, (p j u m : ℝ) * C := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, Real.norm_of_nonneg (p j u m).zero_le]
          refine mul_le_mul_of_nonneg_left (hC _ ?_) (p j u m).zero_le
          constructor
          · intro i; simp only [keepEstVal, sub_zero]; exact le_max_left _ _
          · intro i; simp only [keepEstVal, sub_zero]; exact max_le zero_le_one (min_le_left _ _)
        _ = C := by rw [← Finset.sum_mul, (p j u).normalized, one_mul]

lemma boxInt_linearCondRisk (B : ℕ) {M T N : ℕ} (S P : Fin (M+1) → HermitianMat d ℂ)
    (τ : MState d) (b : ℝ) : BoxInt T (linearCondRisk B (N := N) S P τ b) := by
  exact boxInt_linearLoss B (T := T) (N := N) P τ b
    (fun y => ∑ i, (y i - (τ.exp_val (S i) - 0)) ^ 2) (by fun_prop)

lemma boxInt_rescaledCondRisk (B : ℕ) {M T N : ℕ} (R : Fin M → HermitianMat d ℂ)
    (P : Fin (M+1) → HermitianMat d ℂ) (τ : MState d) (b : ℝ) :
    BoxInt T (rescaledCondRisk B (N := N) R P τ b) := by
  exact boxInt_linearLoss B (T := T) (N := N) P τ b
    (rescaledLoss R τ) (by unfold rescaledLoss; fun_prop)

end WUP.WeakMeasurement
