import WUP.GeneralTomography.StructuralRetainedError
import WUP.GeneralTomography.IndexedCoherentEffect
import WUP.GeneralTomography.SharpFreshH5Core

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol

namespace WUP.GeneralTomography
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000

/-- S is the cost of one shared indexed call, including workspace and label overhead. -/
def sweepStageWork (fsk : FiniteSynthSpec) (n M K S : ℕ) (ε : ℝ) : ℝ :=
  (2 : ℝ) ^ 500 * max 1 fsk.constC * (2 : ℝ) ^ (100 * fsk.polyDeg) * (M : ℝ) *
    ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (S : ℝ)) *
    paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) ^ (fsk.polyDeg + 50)

def sweepRunWork (fsk : FiniteSynthSpec) (n M S : ℕ) (ε : ℝ) : ℝ :=
  (2 : ℝ) ^ 540 * max 1 fsk.constC * (2 : ℝ) ^ (100 * fsk.polyDeg) *
    ((M : ℝ) * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
    paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) ^ (fsk.polyDeg + 54)

lemma sweepStageWork_nonneg (fsk : FiniteSynthSpec) (n M K S : ℕ) (ε : ℝ) :
    0 ≤ sweepStageWork fsk n M K S ε := by
  unfold sweepStageWork
  have := paperLog_ge_one (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
  positivity

lemma sweepRunWork_sum_le {n M S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (fsk : FiniteSynthSpec) :
    let J := peelingLevels ε
    (∑ j : Fin J, (peelingStages M 1 (J - 1 - j.val) : ℝ) *
      sweepStageWork fsk n M (peelingK M 1 j.val (J - 1 - j.val)) S ε) ≤ sweepRunWork fsk n M S ε := by
  intro J
  let L := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
  have hL1 : 1 ≤ L := paperLog_ge_one _
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hPL : paperLog ((M : ℝ) / ε) ≤ L := paperLog_Meps_le_L_gate hM hS hε0
  have hJ : (J : ℝ) ≤ 4 * L := (peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2).trans (by linarith)
  have h1 : 2 ^ 1 ≤ max 2 M := by omega
  let C := (2 : ℝ) ^ 500 * max 1 fsk.constC * (2 : ℝ) ^ (100 * fsk.polyDeg)
  have hC : 0 ≤ C := by unfold C; positivity
  let T := (M : ℝ) * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2
  have hT : 0 ≤ T := by unfold T; positivity
  let W := 18 * L * (C * (2 ^ 24 * L ^ 2 * T) * L ^ (fsk.polyDeg + 50))
  have hW : 0 ≤ W := by unfold W; positivity
  refine (Finset.sum_le_sum (g := fun _ => W) (fun j _ => ?_)).trans ?_
  · let l := J - 1 - j.val
    let K := peelingK M 1 j.val l
    have ha : (peelingAExp M l : ℝ) ≤ 18 * L :=
      (peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j).trans (by linarith)
    have hst : (peelingStages M 1 l : ℝ) ≤ 18 * L := by simpa [peelingStages] using ha
    have hK : (K : ℝ) ≤ 18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
      simpa [K, l, J] using (peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1 l)).2.2
    have hK' : (K : ℝ) ≤ 2 ^ 24 * L ^ 2 / ε ^ 2 := by
      refine hK.trans ?_
      have hpow : (9/16 : ℝ)^l ≤ 1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 9/16) (by norm_num : (9 : ℝ)/16 ≤ 1)
      calc _ ≤ 18504 * (18 * L) ^ 2 * 1 / ε ^ 2 := by gcongr
           _ ≤ _ := by
             apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
             nlinarith [sq_nonneg L]
    have hs : Real.sqrt (K : ℝ) ≤ 2 ^ 24 * L ^ 2 / ε := by
      have hh : 2 ^ 24 * L ^ 2 / ε ^ 2 = (4096 * L / ε) ^ 2 := by ring
      rw [hh] at hK'
      have h := Real.sqrt_le_sqrt hK'
      rw [Real.sqrt_sq (by positivity)] at h
      exact h.trans (div_le_div_of_nonneg_right (by nlinarith) hε0.le)
    have hbase : (M : ℝ) * ((K : ℝ) * n + Real.sqrt (K : ℝ) * S) ≤ 2 ^ 24 * L ^ 2 * T := by
      calc _ ≤ (M : ℝ) * (2 ^ 24 * L ^ 2 / ε ^ 2 * n + 2 ^ 24 * L ^ 2 / ε * S) := by gcongr
           _ = _ := by unfold T; ring
    change (peelingStages M 1 l : ℝ) * (C * M * ((K : ℝ) * n + Real.sqrt (K : ℝ) * S) *
      L ^ (fsk.polyDeg + 50)) ≤ W
    rw [mul_assoc C (M : ℝ)]
    unfold W
    gcongr
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hJ hW).trans ?_
    change 4 * L * W ≤ (2 : ℝ) ^ 540 * max 1 fsk.constC * (2 : ℝ) ^ (100 * fsk.polyDeg) *
      T * L ^ (fsk.polyDeg + 54)
    calc _ = (72 * 2 ^ 24 * 2 ^ 500) * (max 1 fsk.constC * (2 : ℝ) ^ (100 * fsk.polyDeg) *
        T * L ^ (fsk.polyDeg + 54)) := by unfold W C; ring
         _ ≤ 2 ^ 540 * (max 1 fsk.constC * (2 : ℝ) ^ (100 * fsk.polyDeg) *
        T * L ^ (fsk.polyDeg + 54)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
         _ = _ := by ring

end
end WUP.GeneralTomography

