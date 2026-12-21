import WUP.GeneralTomography.StructuralRetainedResources
import WUP.GeneralTomography.StructuralRetainedCounts
import WUP.GeneralTomography.StructuralRetainedBE

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

lemma h3Alpha_upper {q M N : ℕ} {Lξ β cA cD : ℝ}
    (hq : 2^q ≤ 2*M) (hN : (N:ℝ) ≤ 2^49 * Lξ)
    (hL : 1 ≤ Lξ) (hβ : 0 < β) (hβ' : β ≤ 32768)
    (hcA : 1/2 ≤ cA) (hcD : 1/2 ≤ cD) :
    2 * ((2^q : ℝ)*(4*β*Real.sqrt (4096 * (N : ℝ))/cA+β^2/cD)) ≤ (h3Seg M Lξ:ℝ) := by
  have hs : Real.sqrt (4096 * (N:ℝ)) ≤ 2^31 * Lξ := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hcA' : 0 < cA := by linarith
  have hcD' : 0 < cD := by linarith
  have hq' : (2:ℝ)^q ≤ 2*M := by exact_mod_cast hq
  have hsum : 4*β*Real.sqrt (4096 * (N : ℝ))/cA+β^2/cD ≤ 2^58 * Lξ := by
    calc _ ≤ 4*32768*(2^31*Lξ)/(1/2) + 32768^2/(1/2) := by gcongr
         _ ≤ _ := by linarith
  refine le_trans ?_ (h3Seg_ge M (le_refl Lξ))
  calc _ ≤ 2 * (2*M * (2^58 * Lξ)) := by gcongr
       _ = _ := by ring

theorem h3RetainedSimInput {n K M B h T P N q a G : ℕ} {Lξ δ cA cD b_star : ℝ}
    (Rbar : Fin M → HermitianMat (Fin h → Fin K → QubitVec n) ℂ)
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hq : 2^q ≤ 2*M) (hN : (N:ℝ) ≤ 2^49 * Lξ)
    (hL : 1 ≤ Lξ) (hb : b_star = 32768)
    (hcA : 1/2 ≤ cA) (hcD : 1/2 ≤ cD)
    (hBE : ∀ (ret : Bool) (β : ℝ), 0 < β →
      RetainedBE a G δ
        (((((2^q : ℝ)*(4*β*Real.sqrt (4096 * (N : ℝ))/cA+β^2/cD))⁻¹ : ℝ) : ℂ) •
          reindexMat (retainedDataEquiv (retainedBatchEquiv B h K n) M P).symm
            (twoBankPulseH B (P := P) (N := N) Rbar ret β).mat))
    (p_bits : ℕ) (c : Fin (2 ^ (T * p_bits))) (j : Fin T) (i : Fin (j.val+1)) :
    retainedPulse B P N Rbar b_star p_bits c j i = 1 ∨
      RetainedSimInput (retainedDataEquiv (retainedBatchEquiv B h K n) M P)
        (retainedPulse B P N Rbar b_star p_bits c j i) (h3Taylor Lξ) a (h3Seg M Lξ) G δ := by
  have hi : i.val < T := by omega
  unfold retainedPulse
  simp only [dite_eq_left hi]
  let u := gridVec T p_bits c
  let t : Fin T := ⟨i.val,hi⟩
  by_cases hact : keepActive T b_star u t
  · right
    have hu : ∀ l, 0 < u l := fun _ => gridMid_pos p_bits _
    have hu' : ∀ l, u l < 1 := fun _ => gridMid_lt_one p_bits _
    let β := keepBetaRaw T u t.castSucc
    have hβ : 0 < β := keepBetaRaw_pos hu _
    have hβ' : β ≤ 32768 := (keepActive_lt_bstar hT (by linarith : 1 ≤ b_star) hact).le.trans hb.le
    let α := (2^q : ℝ)*(4*β*Real.sqrt (4096 * (N : ℝ))/cA+β^2/cD)
    have hα : 0 < α := by
      have : 0 < cA := by linarith
      have : 0 < cD := by linarith
      unfold α
      positivity
    have ht : 2 * |keepEffTime T b_star u t * α| ≤ (h3Seg M Lξ:ℝ) := by
      refine le_trans ?_ (h3Alpha_upper hq hN hL hβ hβ' hcA hcD)
      unfold keepEffTime
      rw [ite_eq_left hact, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hα.le (by nlinarith [hu t, hu' t])) (by norm_num)
    obtain ⟨U, hU, hz⟩ := hBE (decide (0 < i.val)) β hβ
    refine retainedSimInput_of_encoding _ _ α _ _ _ _ _ _ hα (h3Seg_pos hM hL) ht U hU.unitary ?_ hU.word
    rw [← Complex.ofReal_inv]
    ext x y
    exact hz x y
  · left
    have hz : keepEffTime T b_star u t = 0 := ite_eq_right hact
    rw [hz, unitaryEvol_zero]

end WUP.GeneralTomography
