import WUP.WeakMeasurement.LinearFieldTransferNorm
noncomputable section
namespace WUP.WeakMeasurement

open BigOperators Matrix Set WUP.Foundations WUP.GeneralTomography
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

variable {d : Type} [Fintype d] [DecidableEq d]


/-- Double the test count *in the tail estimate only*. Each summand grows by
at least a factor two, leaving the second quarter of the budget for rounding. -/
lemma linear_exact_risk [Nonempty d] {L B : ℕ} (hL : 1 ≤ L)
    (S : Fin L → HermitianMat d ℂ) (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1)
    (τ : MState d) {X : ℝ} (hX2 : 2 ≤ X) (hXL : 2 * (L : ℝ) ≤ X)
    (hB : 1 + 65536 * (keepSteps X : ℝ) ≤ (B : ℝ)) :
    let T := keepSteps X
    let b := 2 * Real.sqrt 4096 * (L:ℝ) * X
    let N := keepCounterCutoff T b
    retainedBatchRisk B S (N := N) (T := T) τ b 0 ≤
      10 * (T : ℝ) * regVarSum S τ + 3 / (4 * X) := by
  intro T b N
  have hs : Real.sqrt 4096 = 64 := by
    rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hX : 0 < X := by linarith
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl' : (0:ℝ) < L := by linarith
  have hb : b = 128 * (L:ℝ) * X := by unfold b; rw [hs]; ring
  have hb1 : 1 ≤ b := by rw [hb]; nlinarith
  have hT : 1 ≤ T := le_trans (by decide : 1 ≤ 13) (keepSteps_bounds hX2).1
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  change 1 + 65536 * (T:ℝ) ≤ (B:ℝ) at hB
  have hB2 : 2 ≤ B := by exact_mod_cast (show (2:ℝ) ≤ B by linarith)
  have hN : (64:ℝ) * 4096 * b ^ 2 ≤ (N:ℝ) := by
    unfold N keepCounterCutoff
    push_cast
    linarith [Nat.le_ceil (64 * 4096 * b ^ 2), Nat.cast_nonneg (α := ℝ) T]
  have hNT : 16 * T ≤ N := by unfold N keepCounterCutoff; omega
  have htail := keepSteps_tail_budget (M := 2 * L) (by omega)
    (by push_cast; exact hXL) hX2 hb1 (by push_cast; nlinarith)
  dsimp only at htail
  push_cast at htail
  have hx := retainedBatchRisk_bound (shift := 0) (γ := 1) (X := 2 * X) hL hT hB2 S hS τ
    hb1 le_rfl zero_le_one zero_lt_one le_rfl (by linarith) hN hNT
  have hmain := hx (by
    let δ : ℝ := (1/256:ℝ) ^ T
    have hn : 0 ≤ (T:ℝ)^2 * (L:ℝ)^2 * δ := by positivity
    rw [show 1 / (2 * (2 * X)) = 1 / (2 * X) / 2 by ring]
    dsimp only [δ, T] at hn ⊢
    linarith only [htail, hn])
  have hsum : ∑ i, τ.exp_val (S i) ≤ (L:ℝ) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => (linear_exp_val τ (hS i)).2)
  have hread : Real.sqrt 4096 / b * ∑ i, τ.exp_val (S i) ≤ 1 / (2 * X) := by
    refine le_trans (mul_le_mul_of_nonneg_left hsum (by positivity)) ?_
    rw [hs, hb]
    field_simp
    norm_num
  have hv : 0 ≤ (T:ℝ) * minRegVar S := mul_nonneg (by positivity) (minRegVar_nonneg S)
  rw [show 3 / (4 * X) = 1 / (2 * X) + 1 / (2 * (2 * X)) by ring]
  linarith only [hmain, hread, hv]

end WUP.WeakMeasurement
