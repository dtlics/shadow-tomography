import WUP.WeakMeasurement.LinearFieldSeedLoss
noncomputable section
open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace Matrix.Norms.L2Operator
open WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding
namespace WUP.WeakMeasurement
variable {d : Type} [Fintype d] [DecidableEq d]
variable {M T N B p : ℕ} {b X : ℝ}

def gridPulseRate (M T N : ℕ) (b : ℝ) : ℝ :=
  7 * T * b * (2 * M * (4 * b * Real.sqrt (4096 * N) + b ^ 2) + 2)

def gridDelta (T p : ℕ) : ℝ := 2 * T * (256:ℝ)^T * (1 / (2:ℝ)^(p+1))

set_option maxHeartbeats 1000000 in
lemma gridStable (hM : 1 ≤ M) (hT : 1 ≤ T) (hB : 2 ≤ B) (hN : 1 ≤ N) (hb : 2 ≤ b)
    (S : Fin M → HermitianMat d ℂ) (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1) (τ : MState d)
    (u : Fin T → ℝ) (hu : ∀ j, u j ∈ Set.Ioc (0 : ℝ) 1)
    (hgood : ∀ j : Fin T, gridDelta T p < |keepBetaRaw T u j.succ - b|) :
    keepCondRisk B S (N:=N) τ b 0 (fun j => gridMid p (gridCellIdx p (u j))) ≤
      keepCondRisk B S (N:=N) τ b 0 u + 2*M*(gridDelta T p + gridPulseRate M T N b * gridDelta T p) := by
  letI : NeZero M := ⟨by omega⟩
  letI : NeZero B := ⟨by omega⟩
  let u_hat : Fin T → ℝ := fun j => gridMid p (gridCellIdx p (u j))
  let δ_u : ℝ := 1 / (2 : ℝ) ^ (p + 1)
  let Δ_β := 2 * (T:ℝ) * (256:ℝ)^T * δ_u
  have hu_hat_eq (j : Fin T) : u_hat j = gridMid p (gridCellIdx p (u j)) := rfl
  have hδ_le_Δ : δ_u ≤ Δ_β := by
    unfold Δ_β
    have h1 : (1 : ℝ) ≤ 2 * (T : ℝ) * (256 : ℝ) ^ T := by
      have hT_R : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have h256_1 : (1 : ℝ) ≤ (256 : ℝ) ^ T := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith [show 0 ≤ δ_u by dsimp only [δ_u]; positivity]
  have huv_u : ∀ j : Fin T, |u_hat j - u j| ≤ δ_u := fun j => by
    rw [hu_hat_eq j]; exact abs_sub_gridMid_gridCellIdx_le p (hu j).1.le (hu j).2
  have huv_β : ∀ idx : Fin (T + 1), |keepBetaRaw T u_hat idx - keepBetaRaw T u idx| ≤ Δ_β := fun idx => by
    unfold Δ_β
    exact keepBetaRaw_lipschitz_Icc u_hat u
      (fun j => ⟨(gridMid_pos p _).le, (gridMid_lt_one p _).le⟩)
      (fun j => ⟨(hu j).1.le, (hu j).2⟩) (by dsimp only [δ_u]; positivity) huv_u idx
  have hlt_bstar : ∀ j : Fin T, keepBetaRaw T u_hat j.succ < b ↔ keepBetaRaw T u j.succ < b := by
    intro j
    have hav : Δ_β < |keepBetaRaw T u j.succ - b| := hgood j
    have hdiff := huv_β j.succ; rw [abs_sub_comm] at hdiff
    have hlo_hi := abs_le.mp hdiff
    by_cases hlt : keepBetaRaw T u j.succ < b
    · have habs : |keepBetaRaw T u j.succ - b| = b - keepBetaRaw T u j.succ := by
        rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hav; exact ⟨fun _ => hlt, fun _ => by linarith⟩
    · push Not at hlt
      have habs : |keepBetaRaw T u j.succ - b| = keepBetaRaw T u j.succ - b :=
        abs_of_nonneg (by linarith)
      rw [habs] at hav; exact ⟨fun h => by linarith, fun h => absurd h (not_lt.mpr hlt)⟩
  have hact_eq : ∀ j : Fin T, keepActive T b u_hat j ↔ keepActive T b u j := fun j =>
    forall_congr' fun a => imp_congr_right fun _ => hlt_bstar a
  have hcross_eq : keepCrossing T b u_hat = keepCrossing T b u := by
    cases hc : keepCrossing T b u with
    | none =>
        rw [keepCrossing_eq_none_iff] at hc ⊢; exact fun j => (hlt_bstar j).mpr (hc j)
    | some j_star =>
        rw [keepCrossing_eq_some_iff] at hc ⊢
        refine ⟨(hact_eq j_star).mpr hc.1, ?_⟩
        by_contra hlt; push Not at hlt; linarith [(hlt_bstar j_star).mp hlt, hc.2]

  choose U hU hz using fun i => gridDilation (S i) (hS i).1 (hS i).2
  have hduh := keepPrefixUnitary_sub_norm_le hM hT hN (show 0 < B by omega)
    S U hU hz hb u u_hat (fun j => (hu j).1) (fun j => (hu j).2)
    (fun j => gridMid_pos p _) (fun j => (gridMid_lt_one p _).le)
    hact_eq (by dsimp only [δ_u]; positivity) hδ_le_Δ huv_u huv_β
  unfold keepCondRisk
  dsimp only
  rw [hcross_eq]
  cases hcr : keepCrossing T b u with
  | none =>
      apply le_add_of_nonneg_right
      unfold gridDelta gridPulseRate
      positivity
  | some j =>
      dsimp only
      have h1 := (keepCrossing_eq_some_iff.mp hcr).2
      have h2 := (keepCrossing_eq_some_iff.mp (hcross_eq.trans hcr)).2
      have hpovm := povm_tvDist_le_opNorm_up_to_phase
        (keepCountPOVM (B := B) (d_reg := d) j)
        (keepPrefixUnitary_unitary B S (N := N) b u_hat T le_rfl)
        (keepPrefixUnitary_unitary B S (N := N) b u T le_rfl) 0
        ((productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T M N))
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hpovm
      refine (gridRiskDiff _ ((keepCountPOVM (B:=B) (d_reg:=d) j).measure
        (mstateConj (keepPrefixUnitary B S b u T le_rfl)
          (keepPrefixUnitary_unitary B S b u T le_rfl)
          ((productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T M N)))) _ (gridExp S hS τ) (by linarith) (by linarith) (huv_β j.succ)).trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (hpovm.trans hduh)) (by positivity))
end WUP.WeakMeasurement

