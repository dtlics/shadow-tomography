import WUP.GeneralTomography.CompiledSpace
import WUP.GeneralTomography.CompiledFresh

noncomputable section
namespace WUP.GeneralTomography

open WUP.Foundations
set_option maxHeartbeats 1000000

/-- Simultaneous polynomial bounds on the inputs to each shot.
The bound on the number of bins here is for work only. -/
theorem shotSize_bounds {n K M k_q X : ℕ} {W ξ R : ℝ}
    (hn : 1 ≤ n) (hK : 1 ≤ K) (hM : 1 ≤ M) (hkq : 1 ≤ k_q)
    (hX : 2^12 * M^3 ≤ X) (hW0 : 0 ≤ W) (hWM : W ≤ M)
    (hξ : 0 < ξ) (hξ1 : ξ < 1) (hR : 2^200 ≤ R)
    (hMR : (M:ℝ) ≤ R) (hqR : ((2^k_q:ℕ):ℝ) ≤ R) (hXR : (X:ℝ) ≤ R)
    (hiR : 1 / ξ ≤ R) (hnR : (n:ℝ) ≤ R) (hKR : (K:ℝ) ≤ R)
    (step_k : ℕ) :
    let q : ℕ := 2^k_q
    (hashedPCell n K M q X W (ξ/2):ℝ) ≤ R^100 ∧
    ((K*n:ℕ):ℝ) ≤ R^100 ∧
    2/(ξ/2) ≤ R^100 ∧
    (hashedStepSlots n K M q X W step_k:ℝ) ≤ R^100 ∧
    (hashedStepBins n K M q X W step_k:ℝ) ≤ R^100 ∧
    (hashedBTotal n K M q X W:ℝ) ≤ R^100 := by
  intro q
  have hq : 2 ≤ q := Nat.pow_le_pow_right (n:=2) (i:=1) (by norm_num) hkq
  have hR32 : 32 ≤ R := le_trans (by norm_num) hR
  have hR2 : 2 ≤ R := by linarith only [hR32]
  have hR1 : 1 ≤ R := by linarith only [hR2]
  have hR0 : 0 < R := by linarith only [hR1]
  have hξh : 0 < ξ/2 := by positivity
  have hξh1 : ξ/2 < 1 := by linarith only [hξ1]
  let P := paperLog (max 2 ((M:ℝ) * X * q / (ξ/2)))
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
  change (q:ℝ) ≤ R at hqR
  have hPR : P ≤ R^5 := by
    refine (paperLog_le_self_of_ge_one (le_trans one_le_two (le_max_left _ _))).trans (max_le ?_ ?_)
    · exact hR2.trans (le_self_pow₀ hR1 (by norm_num))
    · calc
        _ = (M:ℝ) * X * q * 2 * (1/ξ) := by ring
        _ ≤ R * R * R * R * R := by gcongr
        _ = R^5 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hashedSimParams_bounds (n:=n) (K:=K) (W:=W) hM hkq hX hξh hξh1
    refine h.2.2.2.2.2.2.1.trans ?_
    calc
      32 * P ≤ R * R^5 := by gcongr
      _ = R^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hR1 (by norm_num)
  · rw [Nat.cast_mul]
    calc
      _ ≤ R * R := by gcongr
      _ = R^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ hR1 (by norm_num)
  · have h4 : 4 ≤ R := by linarith only [hR32]
    calc
      2/(ξ/2) = 4*(1/ξ) := by ring
      _ ≤ R * R := by gcongr
      _ = R^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ hR1 (by norm_num)
  · have h56 : (2:ℝ)^56 ≤ R := (pow_le_pow_right₀ one_le_two (by norm_num : 56 ≤ 200)).trans hR
    refine (hashedStepSlots_le hM hq hX hW0 hWM step_k).trans ?_
    calc
      _ ≤ R * R := by gcongr
      _ = R^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ hR1 (by norm_num)
  · have h16 : 16 ≤ R := by linarith only [hR32]
    have hn' : (n:ℝ)+1 ≤ R^2 := by nlinarith only [hnR, hR2]
    have hK' : (K:ℝ)+1 ≤ R^2 := by nlinarith only [hKR, hR2]
    refine (hashedStepBins_poly_le hn hK hM hkq hX hξh hξh1 step_k).trans ?_
    calc
      16 * (((n:ℝ)+1)*M*X*q*((K:ℝ)+1)*P)^2 ≤ R * (R^2*R*R*R*R^2*R^5)^2 := by gcongr
      _ = R^25 := by ring
      _ ≤ _ := pow_le_pow_right₀ hR1 (by norm_num)
  · have h185 : (2:ℝ)^185 ≤ R := (pow_le_pow_right₀ one_le_two (by norm_num : 185 ≤ 200)).trans hR
    refine (hashedTotalShots_bounds (n:=n) (K:=K) (W:=W) hM hq hX).2.2.trans ?_
    calc
      _ ≤ R * R^2 * R^3 := by gcongr
      _ = R^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hR1 (by norm_num)

end WUP.GeneralTomography

