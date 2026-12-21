import WUP.GeneralTomography.SharpFreshH5Core

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
set_option maxHeartbeats 2000000

/-- Uniform logarithmic envelope for all levels of one structural fresh run. -/
lemma structural_fresh_gates_sum_le {n M S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (d : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (∑ j : Fin J,
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      (peelingStages M k_q l : ℝ) *
        (C * (q : ℝ) ^ 2 * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ (d+4) *
          ((peelingK M k_q j.val l : ℝ) * (n : ℝ) +
            Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
          L_gate ^ (d+3))) ≤
      C * (q : ℝ)^2 * 8398080000000 * (50 : ℝ)^(d+4) *
        ((M : ℝ)^2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε^2) * L_gate^(2*d+14) := by
  intro J q L
  have hL : 1 ≤ L := paperLog_ge_one _
  have hPL : paperLog ((M : ℝ) / ε) ≤ L := paperLog_Meps_le_L_gate hM hS hε0
  have hJ : (J : ℝ) ≤ 4 * L :=
    (peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2).trans (by linarith)
  have hkq1 : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
  let T := 36 * L * (C * (q : ℝ)^2 * M * (18 * L)^3 * (50 * L)^(d+4) *
    ((10000000 * L^2 / ε^2) * n + (10000000 * L^2 / ε) * M * S) * L^(d+3))
  refine le_trans (b := ∑ _ : Fin J, T) (Finset.sum_le_sum ?_) ?_
  · intro j _
    let l := J - 1 - j.val
    let X := peelingX M l
    let ξ := stageTVBudget M k_q ε j
    let K := peelingK M k_q j.val l
    have ha : (peelingAExp M l : ℝ) ≤ 18 * L :=
      (peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j).trans (by linarith)
    have hX : paperLog (X : ℝ) ≤ 18 * L := (peelingAExp_paperLog_bounds hM l).2.2.2.trans_le ha
    have hξ : paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ)) ≤ 50 * L :=
      (stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j).trans (by linarith)
    have hs : (peelingStages M k_q l : ℝ) ≤ 36 * L := by
      have h := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
      exact (h.trans (div_le_self (by positivity) hkq1)).trans (by linarith)
    have hK : (K : ℝ) ≤ 10000000 * L^2 / ε^2 := by
      refine (peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2.2.trans ?_
      refine div_le_div₀ (by positivity) ?_ (by positivity) (le_mul_of_one_le_right (sq_nonneg ε) hkq1)
      calc
        _ ≤ 18504 * (18 * L)^2 * 1 := by
          gcongr
          exact pow_le_one₀ (by norm_num) (by norm_num)
        _ ≤ _ := by nlinarith [sq_nonneg L]
    have hroot : Real.sqrt (K:ℝ) ≤ 10000000 * L^2 / ε := by
      apply (Real.sqrt_le_iff.mpr ⟨by positivity, hK.trans ?_⟩)
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL)) (by norm_num)
    have hX0 := paperLog_ge_one (X:ℝ)
    have hξ0 := paperLog_ge_one (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ))
    dsimp only [T]
    gcongr
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hJ (show 0 ≤ T by unfold T; positivity)).trans ?_
    unfold T
    rw [mul_pow (50:ℝ) L]
    exact le_of_eq (by ring)

end WUP.GeneralTomography

