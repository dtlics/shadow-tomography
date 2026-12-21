import WUP.GeneralTomography.SharpFreshH5Core

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
set_option maxHeartbeats 3000000

def freshStageChargeC (fsk : FiniteSynthSpec) (Cshot : ℝ) : ℝ :=
  max 1 (freshL2EngineSpec_of_feedbackInfo.C_fresh * 64^2 * Cshot * 2^140 *
    2048^(fsk.polyDeg+3) * (2^46 * max 1 fsk.constC * 1520^fsk.polyDeg + 34000))

lemma freshStageChargeC_ge_one (fsk : FiniteSynthSpec) (Cshot : ℝ) :
    1 ≤ freshStageChargeC fsk Cshot := le_max_left _ _

lemma structural_fresh_stage_charge (fsk : FiniteSynthSpec) (Cshot : ℝ) (hCshot : 0 < Cshot)
    {K n M S X q P B_tot G_coh a_coh : ℕ} {ε L : ℝ} (ξ_stage : ℝ)
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hK : 1 ≤ K) (hε0 : 0 < ε) (hL1 : 1 ≤ L)
    (hP : (P : ℝ) ≤ 2048 * (paperLog (max 2 ((M : ℝ) * X * q / ξ_stage))))
    (hL : L ≤ 2^140 * (paperLog (max 2 ((M : ℝ) * X * q / ξ_stage))))
    (hG : (G_coh : ℝ) ≤ 2^46 * max 1 fsk.constC * 1520^fsk.polyDeg *
      ((K : ℝ) * n + Real.sqrt K * M * S) * (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * S / ε))) ^ (fsk.polyDeg+3))
    (ha : (a_coh : ℝ) ≤ 75 * ((S : ℝ) + 452 * paperLog ((M : ℝ) / ε)))
    (hB : (B_tot : ℝ) ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 *
      (paperLog (X : ℝ)) ^ 3) :
    (B_tot : ℝ) * (Cshot * M * L * (P : ℝ)^(fsk.polyDeg+3) * ((G_coh : ℝ) + M + a_coh)) ≤
      freshStageChargeC fsk Cshot * (q : ℝ)^2 * M * (paperLog (X : ℝ)) ^ 3 *
        (paperLog (max 2 ((M : ℝ) * X * q / ξ_stage))) ^ (fsk.polyDeg+4) * ((K : ℝ) * n + Real.sqrt K * M * S) * (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * S / ε))) ^ (fsk.polyDeg+3) := by
  set T := paperLog (max 2 ((M : ℝ) * X * q / ξ_stage)) with ht
  set H := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * S / ε)) with hh
  set A := (K : ℝ) * n + Real.sqrt K * M * S with ha'
  let c := (2 : ℝ)^46 * max 1 fsk.constC * 1520^fsk.polyDeg + 34000
  have hH : 1 ≤ H := paperLog_ge_one _
  have hT : 1 ≤ T := paperLog_ge_one _
  have hX : 1 ≤ paperLog (X : ℝ) := paperLog_ge_one _
  have hc := freshL2EngineSpec_of_feedbackInfo.hC_fresh
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hK' : 1 ≤ Real.sqrt K := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
  have hMA : (M : ℝ) ≤ A := by
    apply le_add_of_nonneg_of_le (by positivity)
    exact (le_mul_of_one_le_left (by positivity) hK').trans
      (le_mul_of_one_le_right (by positivity) hS')
  have hSA : (S : ℝ) ≤ A := by
    apply le_add_of_nonneg_of_le (by positivity)
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hK' hM')
  have hA := hM'.trans hMA
  have hHL : H ≤ H^(fsk.polyDeg+3) := by
    simpa using pow_le_pow_right₀ hH (show 1 ≤ fsk.polyDeg+3 by omega)
  have hAH := le_mul_of_one_le_right (show 0 ≤ A by linarith) (hH.trans hHL)
  have hlog : paperLog ((M : ℝ) / ε) ≤ A * H^(fsk.polyDeg+3) :=
    ((paperLog_Meps_le_L_gate (n := n) hM hS hε0).trans hHL).trans
      (le_mul_of_one_le_left (by positivity) hA)
  have hsum : (G_coh : ℝ) + M + a_coh ≤ c * A * H^(fsk.polyDeg+3) := by
    dsimp only [c]
    linarith only [hG, ha, hMA.trans hAH, hSA.trans hAH, hlog, hM'.trans (hMA.trans hAH)]
  have hc0 : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ))^2 * (paperLog (X : ℝ))^3 *
        (Cshot * M * (2^140 * T) * (2048 * T)^(fsk.polyDeg+3) * (c * A * H^(fsk.polyDeg+3))) := by
          gcongr
    _ = (freshL2EngineSpec_of_feedbackInfo.C_fresh * 64^2 * Cshot * 2^140 *
        2048^(fsk.polyDeg+3) * c) * (q : ℝ)^2 * M * (paperLog (X : ℝ)) ^ 3 *
        T ^ (fsk.polyDeg+4) * A * H ^ (fsk.polyDeg+3) := by ring
    _ ≤ _ := by
      unfold freshStageChargeC
      gcongr
      exact le_max_right _ _

end WUP.GeneralTomography

