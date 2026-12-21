import WUP.GeneralTomography.StructuralFreshTable
import WUP.GeneralTomography.StructuralSynthesisBudget
import WUP.GeneralTomography.StructuralFiniteAccTotal

/-! # Level cache, acceptance tables and shared rotations -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 3000000

def freshStageCount (q X : ℕ) : ℝ :=
  freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3

def freshTotalShots (M k_q : ℕ) (ε : ℝ) : ℝ :=
  (4 * 2 * 4096 * 18 ^ 4 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
    ((2 ^ k_q : ℕ) : ℝ)^2 * (paperLog ((M : ℝ) / ε)) ^ 5

def freshGenerationCost {n M a S k_q : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : (j : Fin (peelingLevels ε)) →
      FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val))
    (W : ℕ) : ℝ :=
  ((∑ j : Fin (peelingLevels ε), levelCacheCost C k_q j : ℕ) : ℝ) +
    ∑ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      (peelingStages M k_q l : ℝ) *
        ((finiteAccTotal M (2^(s j).base.q_D) k_q j.val l ((finiteAccR M n S ε)^2) : ℝ) +
          freshStageCount (2^k_q) (peelingX M l) * (W : ℝ))

theorem freshGenerationCost_le {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (s : (j : Fin (peelingLevels ε)) →
      FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val))
    (hs : ∀ j, IsFiniteSamplerWithZ j (s j)) (W : ℕ) :
    freshGenerationCost s W ≤ (peelingLevels ε : ℝ) * budget (budgetArg M n S ε) +
      freshTotalShots M k_q ε * ((finiteAccR M n S ε : ℝ)^17 + W) := by
  refine add_le_add ?_ ?_
  · exact_mod_cast sum_levelCache_le hM haS hS hε0 hε1 hMeps2 hkq hkq_le C O hO hO_zb
  have hsum := (peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le
    freshL2EngineSpec_of_feedbackInfo.hC_fresh).2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  dsimp only
  conv_rhs => rw [mul_assoc, mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine add_le_add ?_ le_rfl
  have hs1 : 1 ≤ freshStageCount (2^k_q) (peelingX M (peelingLevels ε - 1 - j.val)) := by
    have hq : (1 : ℝ) ≤ ((2^k_q : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos k_q
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le freshL2EngineSpec_of_feedbackInfo.hC_fresh
        (one_le_pow₀ (by linarith only [hq]))) (one_le_pow₀ (paperLog_ge_one _))
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hs1)
  exact_mod_cast (hs j).total_le hM hS hε0 hε1 hMeps2 hkq hkq_le

end WUP.GeneralTomography

