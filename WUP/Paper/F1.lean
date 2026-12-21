import WUP.WeakMeasurement.CountSketch

/-!
# Proposition F.1, replay at doublings

The field alternative allows any fixed initial field. The observer for a
single slot keeps the logical probes. After resets the data alone suffice,
by `hashed_dimension_holevo_bound`.
-/

noncomputable section

namespace WUP.WeakMeasurement

open BigOperators Matrix MeasureTheory WUP.Foundations
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

variable {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]

/-- Centering the feedback tests changes only the scalar part of the joint
Hamiltonian. The probe coupling and the initial data field remain fixed. -/
theorem shared_probe_feedback_field
    (F₀ : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ)
    (b c : Fin M → ℝ) (u a : ℝ) :
    weakMeasH (F₀ + (∑ i, (32 * u ^ 2 * c i) • R i) + a • (1 : HermitianMat d ℂ))
      R (2 * u) =
    weakMeasH F₀ R (2 * u) +
      (∑ i, (32 * u ^ 2 * c i) • ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ
        (R i - b i • (1 : HermitianMat d ℂ)))) +
      (a + ∑ i, 32 * u ^ 2 * c i * b i) • (1 : HermitianMat (QubitVec M × d) ℂ) := by
  have hcenter :
      F₀ + (∑ i, (32 * u ^ 2 * c i) • R i) + a • (1 : HermitianMat d ℂ) =
      F₀ + (∑ i, (32 * u ^ 2 * c i) • (R i - b i • (1 : HermitianMat d ℂ))) +
        (a + ∑ i, 32 * u ^ 2 * c i * b i) • (1 : HermitianMat d ℂ) := by
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, add_smul]
    abel
  rw [hcenter]
  apply Subtype.ext
  change (weakMeasH
    (F₀ + (∑ i, (32 * u ^ 2 * c i) • (R i - b i • (1 : HermitianMat d ℂ))) +
      (a + ∑ i, 32 * u ^ 2 * c i * b i) • (1 : HermitianMat d ℂ)) R (2 * u)).mat =
    (weakMeasH F₀ R (2 * u) +
      (∑ i, (32 * u ^ 2 * c i) • ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ
        (R i - b i • (1 : HermitianMat d ℂ)))) +
      (a + ∑ i, 32 * u ^ 2 * c i * b i) • (1 : HermitianMat (QubitVec M × d) ℂ)).mat
  simp only [weakMeasH_eq_sum, HermitianMat.mat_add, HermitianMat.mat_finset_sum,
    HermitianMat.mat_smul, HermitianMat.kronecker_mat, HermitianMat.mat_one]
  ext ⟨z, x⟩ ⟨w, y⟩
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul]
  by_cases hz : z = w
  · subst w
    simp only [Prod.mk.injEq, true_and, ↓reduceIte, one_mul]
    abel
  · simp [hz, Prod.mk.injEq]

/-- A uniform stop in the joint evolution gives the same expectation as
one-slot replay for every data observable, including both drift moments. -/
theorem shared_probe_one_slot_replay
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ)
    (u : ℝ) (ω : MState d) (A : HermitianMat d ℂ) :
    (∫ t in (0 : ℝ)..1, (weakMeasState F R (2 * u) ω t).exp_val
      ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ A)) =
    (multiSlotReplay F R (2 * u) 1 le_rfl ω).exp_val A := by
  simp_rw [weakMeasState_exp_val_data]
  rw [← replayState_exp_val, multiSlotReplay_exp_val]
  simp [slotReplayState, slotInputState]

/-- The uniform bound on second moments controls the centered drift tests
at every replay state, for both choices of observer. -/
theorem shared_probe_drift_moment
    (T : Fin M → QuantumTest d) (ω σ : MState d) {W : ℝ}
    (hD : ∑ i, (T i).D ≤ (W / 4) • (1 : HermitianMat d ℂ)) :
    ∑ i, σ.exp_val (((T i).R - (T i).testMean ω • (1 : HermitianMat d ℂ)) ^ 2) ≤ W := by
  have hR : ∑ i, (T i).R ^ 2 ≤ (W / 4) • (1 : HermitianMat d ℂ) :=
    (Finset.sum_le_sum fun i _ => (T i).test_D_ge_R_sq).trans hD
  have hb : ∑ i, ((T i).testMean ω) ^ 2 ≤ W / 4 := by
    have hω := mstate_exp_val_mono ω hD
    rw [MState.exp_val_smul, MState.exp_val_one, mul_one] at hω
    refine le_trans ?_ hω
    have he : ω.exp_val (∑ i, (T i).D) = ∑ i, ω.exp_val (T i).D := by
      change ⟪ω.M, ∑ i, (T i).D⟫ = ∑ i, ⟪ω.M, (T i).D⟫
      rw [inner_sum]
    rw [he]
    exact Finset.sum_le_sum fun i _ => sub_nonneg.mp ((T i).testVar_nonneg ω)
  refine (drift_test_second_moment_bound (fun i => (T i).R)
    (fun i => (T i).testMean ω) σ).trans ?_
  linarith [exp_val_sum_sq_le (fun i => (T i).R) hR σ]

end WUP.WeakMeasurement
