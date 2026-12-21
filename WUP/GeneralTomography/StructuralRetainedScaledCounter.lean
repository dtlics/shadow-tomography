import WUP.GeneralTomography.StructuralRetainedScaledDec
import WUP.GeneralTomography.StructuralRetainedFiniteLCU

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix
set_option maxHeartbeats 1500000
variable {M P N q B : ℕ}

theorem retainedScaledCounterZ (p : ℕ) (hp : 1 ≤ p)
    (hN : 0 < N) (Q : ℕ) (hQ : N ≤ Q^2) (hb : Q^2 < 2^B) (hB : 2 < 2^B)
     (hq : M ≤ 2^q) (flag : RetainedFlag M P N q) :
    FiniteRetainedBE p B (retainedCounterAnc M P N q) (retainedCounterCost unconditionalFiniteSynthSpec p M P N q)
      (retainedCounterErr p M P N q)
      (retainedIndexed q (retainedBankEquiv M P) hq (fun i =>
        ((128 * (Q : ℝ) : ℝ)⁻¹ : ℂ) • compZ M P N 4096 i)) := by
  have hd := retainedScaledCounterDec p hp hN Q hQ hb hq flag
  have h := hd.lcu hd.adjoint hp 1 1 (by norm_num) hB .one .one
  rw [show retainedRatio 1 1 = 1/2 by norm_num [retainedRatio], retainedScaledCounter_sum] at h
  simpa only [RetainedPhase.val, one_smul, compZ, retainedCounterAnc, retainedCounterCost, retainedCounterErr] using h

theorem retainedScaledCounterY (p : ℕ) (hp : 1 ≤ p)
    (hN : 0 < N) (Q : ℕ) (hQ : N ≤ Q^2) (hb : Q^2 < 2^B) (hB : 2 < 2^B)
     (hq : M ≤ 2^q) (flag : RetainedFlag M P N q) :
    FiniteRetainedBE p B (retainedCounterAnc M P N q) (retainedCounterCost unconditionalFiniteSynthSpec p M P N q)
      (retainedCounterErr p M P N q)
      (retainedIndexed q (retainedBankEquiv M P) hq (fun i =>
        ((128 * (Q : ℝ) : ℝ)⁻¹ : ℂ) • compY M P N 4096 i)) := by
  have hd := retainedScaledCounterDec p hp hN Q hQ hb hq flag
  have h := hd.lcu hd.adjoint hp 1 1 (by norm_num) hB .i .negI
  rw [show retainedRatio 1 1 = 1/2 by norm_num [retainedRatio], retainedScaledCounter_sum] at h
  simpa only [RetainedPhase.val, neg_smul, compY, smul_add, smul_neg, sub_eq_add_neg,
    retainedCounterAnc, retainedCounterCost, retainedCounterErr] using h

end WUP.GeneralTomography

