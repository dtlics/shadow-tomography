import WUP.GeneralTomography.CompiledMain

namespace WUP.GeneralTomography
open WUP.Foundations

/-- Sum a uniform per-stage budget over all adaptive levels of H.8. -/
lemma spaceRunCount (n D : ℕ) {M S k_q : ℕ} {ε A : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M:ℝ)/ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2^k_q ≤ max 2 M) (hA : 1 ≤ A) :
    let P := ((n:ℝ)+1)*M*S/ε
    let G := (A * P)^D
    (∑ j : Fin (peelingLevels ε), (peelingStages M k_q (peelingLevels ε - 1 - j.val) : ℝ) * G)
      ≤ 144 * A^D * P^(D+2) := by
  intro P G
  have hP : (M : ℝ)/ε ≤ P := by
    apply div_le_div_of_nonneg_right _ hε0.le
    exact (le_mul_of_one_le_left (by positivity) (by simp)).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hS))
  have hL := (paperLog_le_self_of_ge_one (one_le_two.trans hMeps2)).trans hP
  have hJ := (peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2).trans
    (mul_le_mul_of_nonneg_left hL (by norm_num))
  have hG : 0 ≤ G := by unfold G P; positivity
  have hP0 : 0 ≤ P := by unfold P; positivity
  calc
    _ ≤ ∑ _ : Fin (peelingLevels ε), 36 * P * G := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ hG
      have h := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le (peelingLevels ε - 1 - j.val))).2.2.1
      have hk : 1 ≤ (k_q:ℝ) := by exact_mod_cast hkq
      have h' := h.trans (div_le_self (by positivity) hk)
      linarith [peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j]
    _ = (peelingLevels ε : ℝ) * (36*P*G) := by simp
    _ ≤ 4 * P * (36*P*G) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = _ := by unfold G; rw [mul_pow, pow_add]; ring

end WUP.GeneralTomography
