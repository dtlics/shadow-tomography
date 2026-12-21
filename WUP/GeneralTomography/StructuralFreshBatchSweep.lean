/-
Copyright (c) 2026 WUP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import WUP.GeneralTomography.StructuralFreshBatchCost

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
set_option maxHeartbeats 1800000

/-- Exact block encodings of both normalized batch moments of a sampler's effect. -/
theorem FreshLevelSampler.sweepBatchEffects {n M a S k_q j l : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : FreshLevelSampler (ε := ε) fsk C O k_q j l)
    (acc : Fin M → Fin (2 ^ s.base.q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 1)
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hMS : M ≤ S) (hε : 0 < ε) (B h : ℕ) (hB : 1 ≤ B) (hh : 1 ≤ h)
    (hB' : (B:ℝ) ≤ 2^25 * paperLog ((M:ℝ)/ε))
    (hh' : (h:ℝ) ≤ 2^20 * paperLog ((M:ℝ)/ε))
    (hp : ((2 * s.base.w_idx.length + 2 * s.base.q_M + 2 ^ s.base.q_M * 2 ^ s.base.q_D *
      (108 * (s.base.q_M + s.base.q_D) + 96) : ℕ) : ℝ) ≤
      2^46 * max 1 fsk.constC * 1520^fsk.polyDeg *
      ((peelingK M k_q j l : ℝ) * n + Real.sqrt (peelingK M k_q j l) * S) *
      h3GateLog n M S ε ^ (fsk.polyDeg+3)) :
    let K := peelingK M k_q j l
    let R := fun i => avgRegisterOp h ((1/2:ℝ) • compiledEffect (b := 0) s.base.V_real s.base.hV_u acc i)
    let W := 2^160*((S:ℝ)+M+paperLog ((M:ℝ)/ε))
    let T := 2^285*h3GBase fsk n 1 K S (h3GateLog n M S ε)
    ∃ aA aD GA GD : ℕ, ∃ cA cD : ℝ, 1/2 ≤ cA ∧ 1/2 ≤ cD ∧
      (aA:ℝ) ≤ W ∧ (aD:ℝ) ≤ W ∧ (GA:ℝ) ≤ T ∧ (GD:ℝ) ≤ T ∧
      RetainedBE aA GA 0 (retainedIndexed s.base.q_M (retainedBatchEquiv B h K n) s.hqM_le
        (fun i => (cA:ℂ) • (batchAvgA B R i).mat)) ∧
      RetainedBE aD GD 0 (retainedIndexed s.base.q_M (retainedBatchEquiv B h K n) s.hqM_le
        (fun i => (cD:ℂ) • (batchAvgD B R i).mat)) := by
  intro K R W T
  have hK : 1 ≤ K := Nat.two_pow_pos _
  have ha := (s.hcoh_effect 0 0 (Nat.zero_le _) acc hacc true).2.1
  simp only [Nat.cast_zero, mul_zero, add_zero] at ha
  -- Reuse the arithmetic estimate with multiplier one. The rescaled denominator
  -- preserves both logarithms. The circuit and its M addresses are unchanged.
  have hratio : ((1:ℕ):ℝ) / (ε / M) = M / ε := by
    rw [Nat.cast_one, div_div_eq_mul_div, one_mul]
  have hlog : h3GateLog n 1 S (ε / M) = h3GateLog n M S ε := by
    unfold h3GateLog
    rw [Nat.cast_one, one_mul, div_div_eq_mul_div]
    ring_nf
  let a₀ := s.base.w_anc + s.base.q_D + effExtraWidth (s.base.q_M + s.base.q_D) 0
  let G₀ := 2 * s.base.w_idx.length + 2 * s.base.q_M + 2 ^ s.base.q_M * 2 ^ s.base.q_D *
    (108 * (s.base.q_M + s.base.q_D) + 96)
  have hcost := h3BatchEffectCost fsk (n := n) (M := 1) (ε := ε / M)
    (a := a₀) (G := G₀) le_rfl hK (hM.trans hMS) hB hh (paperLog_ge_one _)
  rw [hratio, hlog, Nat.cast_one, mul_one] at hcost
  obtain ⟨haA,haD,hGA,hGD⟩ := hcost (paperLog_Meps_le_L_gate (n := n) hM hS hε)
    hB' hh' ha hp
  have hw : 2^160*((S:ℝ)+1+paperLog ((M:ℝ)/ε)) ≤ W := by
    unfold W
    gcongr
    exact_mod_cast hM
  have hc : 1/2 ≤ (B:ℝ)/2^(Nat.clog 2 B) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm]
    exact_mod_cast pow_clog_two_le_two_mul hB
  have hd : 1 ≤ 2*(h:ℝ)/2^(Nat.clog 2 h) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast pow_clog_two_le_two_mul hh
  have hcA := hc.trans (le_mul_of_one_le_right (by positivity) hd)
  have hcD := hc.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd (n := 2)))
  exact ⟨_, _, _, _, _, _, hcA, hcD, haA.trans hw, haD.trans hw, hGA, hGD,
    RetainedBE.batch (E := compiledEffect (b := 0) s.base.V_real s.base.hV_u acc)
      (s.retainedBE acc hacc) B h hB hh⟩

end WUP.GeneralTomography

