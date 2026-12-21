import WUP.FermionicPool.Table3DedicatedStats

noncomputable section
namespace WUP.FermionicPool.Dedicated
open WUP.Foundations
open scoped Classical
set_option maxHeartbeats 1300000

variable {n : ℕ}

def firstN (H : FermionicObjective n) (ε δ : ℝ) :=
  ∑ i : Fin (2*n), pairsSelIndexCopies H i ε (H.lambdaH / ε) δ

def secondN (H : FermionicObjective n) (ε δ : ℝ) :=
  let h := (H.lambdaH / ε)^4 / (n : ℝ)
  8 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * h)) * paperLog (1 / (δ / 2)) *
    ∑ i : Fin (2*n), (H.commonWeight i / ε) ^ 2

theorem stageRates (hn : 2 ≤ n) (H : FermionicObjective n)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε)
    (hLn : H.lambdaH / ε < (n : ℝ)) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    (firstN H ε δ : ℝ) + secondN H ε δ ≤
      3 * 10^13 * L^4 * paperLog ((n : ℝ) / (L * δ)) := by
  intro L
  let h := L ^ 4 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < L := by linarith
  let R1 : ℝ := ∑ i : Fin (2 * n), if 1 / 32 < H.commonWeight i / ε then
    5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
      (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / (H.commonWeight i / ε))) else 0
  let R2 : ℝ := 4 * 10 ^ 11 * Real.sqrt ((n : ℝ) * (2 * h)) * paperLog (1 / (δ / 2)) *
    ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2
  let N₁ : ℕ := ∑ i : Fin (2 * n), pairsSelIndexCopies H i ε L δ
  have hR1_le : R1 ≤ 5 * 10 ^ 12 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) := by
    have hterm : ∀ i : Fin (2 * n), (if 1 / 32 < H.commonWeight i / ε then
        5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
          (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / (H.commonWeight i / ε))) else 0) ≤
        5 * 10 ^ 10 * L ^ 2 * ((H.commonWeight i / ε) ^ 2 * paperLog ((n : ℝ) / (L * δ)) +
          L * (H.commonWeight i / ε)) := by
      intro i; split_ifs with hgt
      · have hli_pos : 0 < H.commonWeight i / ε := by linarith
        have hxlog : (H.commonWeight i / ε) ^ 2 * Real.log (L / (H.commonWeight i / ε)) ≤
            L * (H.commonWeight i / ε) := by
          have hl := Real.log_le_sub_one_of_pos (div_pos hL_pos hli_pos)
          have hmul := mul_le_mul_of_nonneg_left (show Real.log (L / (H.commonWeight i / ε)) ≤
              L / (H.commonWeight i / ε) by linarith) (sq_nonneg (H.commonWeight i / ε))
          have hsimp : (H.commonWeight i / ε) ^ 2 * (L / (H.commonWeight i / ε)) = L * (H.commonWeight i / ε) := by
            field_simp [hli_pos.ne']
          linarith only [hmul, hsimp]
        have hmul := mul_le_mul_of_nonneg_left
          (add_le_add_left hxlog ((H.commonWeight i / ε) ^ 2 * paperLog ((n : ℝ) / (L * δ))))
          (show (0 : ℝ) ≤ 5 * 10 ^ 10 * L ^ 2 by positivity)
        linarith only [hmul,
          show 5 * 10 ^ 10 * L ^ 2 * (H.commonWeight i / ε) ^ 2 *
              (paperLog ((n : ℝ) / (L * δ)) + Real.log (L / (H.commonWeight i / ε))) =
            5 * 10 ^ 10 * L ^ 2 * ((H.commonWeight i / ε) ^ 2 * paperLog ((n : ℝ) / (L * δ)) +
              (H.commonWeight i / ε) ^ 2 * Real.log (L / (H.commonWeight i / ε))) by ring]
      · exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (sq_nonneg _) (paperLog_pos _).le)
          (mul_nonneg hL_pos.le (div_nonneg (H.commonWeight_nonneg i) hε.le)))
    have hsum_u : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ≤ 4 * L := by
      rw [← Finset.sum_div]; calc (∑ i : Fin (2 * n), H.commonWeight i) / ε ≤ (4 * H.lambdaH) / ε :=
        div_le_div_of_nonneg_right H.sum_commonWeight_le hε.le
        _ = 4 * L := by dsimp [L]; ring
    have hsum_u2 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 ≤ 4 * L ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
      calc (∑ i : Fin (2 * n), (H.commonWeight i) ^ 2) / ε ^ 2 ≤ (4 * H.lambdaH ^ 2) / ε ^ 2 :=
        div_le_div_of_nonneg_right H.sum_commonWeight_sq_le (sq_nonneg ε)
        _ = 4 * L ^ 2 := by dsimp [L]; rw [div_pow]; ring
    calc R1 ≤ ∑ i : Fin (2 * n), 5 * 10 ^ 10 * L ^ 2 *
            ((H.commonWeight i / ε) ^ 2 * paperLog ((n : ℝ) / (L * δ)) + L * (H.commonWeight i / ε)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = 5 * 10 ^ 10 * L ^ 2 * ((∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2) * paperLog ((n : ℝ) / (L * δ)) +
            L * ∑ i : Fin (2 * n), (H.commonWeight i / ε)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 5 * 10 ^ 10 * L ^ 2 * ((4 * L ^ 2) * paperLog ((n : ℝ) / (L * δ)) + L * (4 * L)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_right hsum_u2 (paperLog_pos _).le)
            (mul_le_mul_of_nonneg_left hsum_u hL_pos.le)
      _ ≤ 5 * 10 ^ 12 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) := by
          have hpl_ge1 : 1 ≤ paperLog ((n : ℝ) / (L * δ)) := paperLog_ge_one _
          have h4L2 : L * (4 * L) ≤ (4 * L ^ 2) * paperLog ((n : ℝ) / (L * δ)) := by
            have hm := mul_le_mul_of_nonneg_left hpl_ge1 (show (0 : ℝ) ≤ 4 * L ^ 2 by positivity)
            linarith only [hm, show L * (4 * L) = 4 * L ^ 2 by ring]
          have hnn : 0 ≤ L ^ 4 * paperLog ((n : ℝ) / (L * δ)) :=
            mul_nonneg (pow_nonneg hL_pos.le 4) (paperLog_pos _).le
          linarith only [mul_le_mul_of_nonneg_left (show (4 * L ^ 2) * paperLog ((n : ℝ) / (L * δ)) + L * (4 * L) ≤
              8 * L ^ 2 * paperLog ((n : ℝ) / (L * δ)) by linarith only [h4L2])
              (show (0 : ℝ) ≤ 5 * 10 ^ 10 * L ^ 2 by positivity), hnn,
            show 5 * 10 ^ 10 * L ^ 2 * (8 * L ^ 2 * paperLog ((n : ℝ) / (L * δ))) =
              (4 * 10 ^ 11 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring,
            show 5 * (10 : ℝ) ^ 12 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) =
              (50 * 10 ^ 11 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring]
  have hR2_le : R2 ≤ 10 ^ 13 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) := by
    have hsq : Real.sqrt ((n : ℝ) * (2 * h)) ≤ 2 * L ^ 2 := by
      have heq : (n : ℝ) * (2 * h) = 2 * L ^ 4 := by dsimp [h]; field_simp [hn_pos.ne']
      rw [heq]
      calc Real.sqrt (2 * L ^ 4) ≤ Real.sqrt (4 * L ^ 4) := Real.sqrt_le_sqrt (by nlinarith only [pow_nonneg hL_pos.le 4])
        _ = 2 * L ^ 2 := by rw [show 4 * L ^ 4 = (2 * L ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hpl : paperLog (1 / (δ / 2)) ≤ 2 * paperLog ((n : ℝ) / (L * δ)) := by
      have h1 : paperLog (1 / (δ / 2)) ≤ 2 * paperLog (1 / δ) := by
        have heq : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp [hδ0.ne']
        rw [heq]; unfold paperLog
        refine max_le (by linarith [le_max_left 1 (Real.logb 2 (1 / δ))]) ?_
        rw [Real.logb_mul (by norm_num) (div_pos one_pos hδ0).ne', Real.logb_self_eq_one (by norm_num)]
        linarith [le_max_right 1 (Real.logb 2 (1 / δ)), le_max_left 1 (Real.logb 2 (1 / δ))]
      have h2 : paperLog (1 / δ) ≤ paperLog ((n : ℝ) / (L * δ)) := by
        unfold paperLog
        exact max_le_max_left 1 (Real.logb_le_logb_of_le (by norm_num) (div_pos one_pos hδ0)
          (by rw [div_le_div_iff₀ hδ0 (mul_pos hL_pos hδ0)]; nlinarith only [hLn, hδ0]))
      linarith
    have hsum_u2 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 ≤ 4 * L ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
      calc (∑ i : Fin (2 * n), (H.commonWeight i) ^ 2) / ε ^ 2 ≤ (4 * H.lambdaH ^ 2) / ε ^ 2 :=
        div_le_div_of_nonneg_right H.sum_commonWeight_sq_le (sq_nonneg ε)
        _ = 4 * L ^ 2 := by dsimp [L]; rw [div_pow]; ring
    dsimp only [R2]
    have hpl_nn : 0 ≤ paperLog ((n : ℝ) / (L * δ)) := (paperLog_pos _).le
    have hm1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 11)
    have hm2 := mul_le_mul hm1 hpl (paperLog_pos (1 / (δ / 2))).le (by positivity)
    have hm3 := mul_le_mul hm2 hsum_u2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (by positivity) (mul_nonneg zero_le_two hpl_nn))
    have hnn : 0 ≤ L ^ 4 * paperLog ((n : ℝ) / (L * δ)) := mul_nonneg (pow_nonneg hL_pos.le 4) hpl_nn
    linarith only [hm3, hnn,
      show 4 * 10 ^ 11 * (2 * L ^ 2) * (2 * paperLog ((n : ℝ) / (L * δ))) * (4 * L ^ 2) =
        (64 * 10 ^ 11 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring,
      show (10 : ℝ) ^ 13 * L ^ 4 * paperLog ((n : ℝ) / (L * δ)) =
        (100 * 10 ^ 11 : ℝ) * (L ^ 4 * paperLog ((n : ℝ) / (L * δ))) by ring]

  have hN1_le : (N₁ : ℝ) ≤ R1 := by
    dsimp only [N₁, R1]; rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => pairsSelIndexCopies_real_le hn H hε hL hLn hδ0 hδ1 i
  have hnn : 0 ≤ L ^ 4 * paperLog ((n : ℝ) / (L * δ)) :=
    mul_nonneg (pow_nonneg hL_pos.le 4) (paperLog_pos _).le
  have h2 : secondN H ε δ = 2 * R2 := by unfold secondN R2 h L; ring
  rw [h2]
  change (N₁ : ℝ) + 2 * R2 ≤ _
  linarith only [hN1_le, hR1_le, hR2_le, hnn]

end WUP.FermionicPool.Dedicated
