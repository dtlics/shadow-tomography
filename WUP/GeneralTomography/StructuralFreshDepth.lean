import WUP.GeneralTomography.SharpFreshH5Core

/-! Measurement and offset-bit depth of the fresh single-probe peeling run. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations

set_option maxHeartbeats 1500000 in
lemma structural_fresh_depth_sum_le {M k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M) (Q : ℝ) (hQ : 0 ≤ Q) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L := paperLog ((M : ℝ) / ε)
    (∑ j : Fin J,
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let fp := WUP.FeedbackInfo.freshParams (X_l : ℝ) (1 / (64 * (q : ℝ))) 1 true
      let B_tot := (fp.g + 1) * fp.s * fp.B
      (peelingStages M k_q l : ℝ) *
        ((B_tot : ℝ) * (Q + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g)))) ≤
      (2 : ℝ)^144 * (q : ℝ)^2 * L^6 * (Q + (M : ℝ)) := by
  intro J q L
  have hL : 1 ≤ L := paperLog_ge_one _
  have hJ : (J : ℝ) ≤ 4 * L := peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2
  have hkq1 : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
  have hq : 2 ≤ q := Nat.le_self_pow (by omega) 2
  let T := 36 * L * (((145 * L) * ((2 : ℝ)^22 * q * (18 * L)) *
    ((2 : ℝ)^82 * q * (18 * L))) * (1024 * L * (Q + M)))
  refine le_trans (b := ∑ _ : Fin J, T) (Finset.sum_le_sum ?_) ?_
  · intro j _
    let l := J - 1 - j.val
    let X := peelingX M l
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true
    have ha : (peelingAExp M l : ℝ) ≤ 18 * L :=
      peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j
    have hst : (peelingStages M k_q l : ℝ) ≤ 36 * L := by
      have h := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
      exact (h.trans (div_le_self (by positivity) hkq1)).trans (by linarith)
    have hX : paperLog (X : ℝ) ≤ 18 * L := (peelingAExp_paperLog_bounds hM l).2.2.2.trans_le ha
    have hX2 : 2 ≤ X := le_trans (by norm_num : 2 ≤ 256) (peelingX_ge_bounds M l).2.1
    have hqX : q ≤ X := hkq_le.trans (max_le hX2 (peelingX_ge_bounds M l).2.2)
    have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
    have hlog : paperLog (max 2 ((q : ℝ) * X)) ≤ 36 * L := by
      rw [max_eq_right (hqr.trans (le_mul_of_one_le_right (by positivity) (by linarith : (1 : ℝ) ≤ X)))]
      have hqL : paperLog (q : ℝ) ≤ paperLog (X : ℝ) :=
        WUP.Foundations.paperLog_mono (by positivity) (by exact_mod_cast hqX)
      exact (paperLog_mul_le_add (by linarith : (1 : ℝ) ≤ q) (by linarith : (1 : ℝ) ≤ X)).trans (by linarith)
    obtain ⟨_, _, _, _, _, hkX, hg, _, hs, hB, haStar⟩ := freshParams_peeling_bounds hq hX2
    have hg' : (fp.g : ℝ) + 1 ≤ 145 * L := by linarith only [hg, hX, hL]
    have hs' : (fp.s : ℝ) ≤ (2 : ℝ)^22 * q * (18 * L) :=
      hs.trans (mul_le_mul_of_nonneg_left hX (by positivity))
    have hB' : (fp.B : ℝ) ≤ (2 : ℝ)^82 * q * (18 * L) := by
      have hlam : WUP.FeedbackInfo.freshEngineLambda + 1 ≤ (2 : ℝ)^60 := by
        linarith only [freshEngineLambda_add_le_pow60]
      refine hB.trans ?_
      calc
        _ ≤ (2 : ℝ)^60 * ((2 : ℝ)^22 * q * (18 * L)) :=
          mul_le_mul hlam hs' (by positivity) (by positivity)
        _ = _ := by ring
    have hbits : (fp.kX : ℝ) + 1 + fp.aStar + fp.g ≤ 1024 * L := by
      linarith only [hkX, haStar, hX, hg, hL, hlog]
    have hd : Q + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g) ≤ 1024 * L * (Q + M) := by
      rw [mul_add (1024 * L) Q (M : ℝ), mul_comm (1024 * L) (M : ℝ)]
      exact add_le_add (le_mul_of_one_le_left hQ (by linarith)) (mul_le_mul_of_nonneg_left hbits (by positivity))
    change (peelingStages M k_q l : ℝ) * (((((fp.g + 1) * fp.s * fp.B : ℕ) : ℝ)) *
      (Q + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g))) ≤ T
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, T]
    exact mul_le_mul hst (mul_le_mul
      (mul_le_mul (mul_le_mul hg' hs' (by positivity) (by positivity)) hB' (by positivity) (by positivity))
      hd (by positivity) (by positivity)) (by positivity) (by positivity)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hJ (show 0 ≤ T by unfold T; positivity)).trans ?_
    unfold T
    calc
      _ = (4 * 36 * 145 * (2 : ℝ)^22 * 18 * 2^82 * 18 * 1024) *
          (q : ℝ)^2 * L^6 * (Q + M) := by ring
      _ ≤ _ := by gcongr; norm_num

end WUP.GeneralTomography
