/-
Copyright (c) 2026 WUP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import WUP.GeneralTomography.StructuralRetainedResources
import WUP.GeneralTomography.CompiledSpaceCore
import WUP.GeneralTomography.CompiledMain
import WUP.GeneralTomography.StructuralFreshBase
import WUP.GeneralTomography.StructuralRetainedBatch

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
set_option maxHeartbeats 1800000

private lemma batchClogCost {b : ℕ} {J L c : ℝ} (hb : 1 ≤ b)
    (h : (b : ℝ) ≤ c * J) (hc : 0 ≤ c) (hj : J ≤ L) :
    (Nat.clog 2 b : ℝ) ≤ c * J ∧
    (8 : ℝ) ^ Nat.clog 2 b ≤ (2*c)^3 * L^3 := by
  have hpow : (2 : ℝ) ^ Nat.clog 2 b ≤ 2 * b := by
    exact_mod_cast pow_clog_two_le_two_mul hb
  constructor
  · have hq : Nat.clog 2 b ≤ b :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
    exact (Nat.cast_le.mpr hq).trans h
  · rw [← mul_pow, show (8 : ℝ) = 2^3 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_assoc]
    exact hpow.trans (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hj hc)) (by norm_num))

/-- Nested indexed means, with two copies of the inner mean for the quadratic term. -/
theorem h3BatchEffectCost (fsk : FiniteSynthSpec) {n M K S B h a G : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hS : 1 ≤ S) (hB : 1 ≤ B) (hh : 1 ≤ h)
    (hJ : 1 ≤ paperLog ((M:ℝ) / ε)) (hj : paperLog ((M:ℝ) / ε) ≤ h3GateLog n M S ε)
    (hB' : (B:ℝ) ≤ 2^25 * paperLog ((M:ℝ) / ε))
    (hh' : (h:ℝ) ≤ 2^20 * paperLog ((M:ℝ) / ε))
    (ha : (a:ℝ) ≤ 75 * ((S:ℝ) + 452 * paperLog ((M:ℝ) / ε)))
    (hG : (G:ℝ) ≤ 2^46 * max 1 fsk.constC * 1520^fsk.polyDeg *
      ((K:ℝ)*n + Real.sqrt K*M*S) * h3GateLog n M S ε ^ (fsk.polyDeg+3)) :
    let qh := Nat.clog 2 h
    let qB := Nat.clog 2 B
    let ai := a+1+3*qh
    let Gi := 8^qh*(G+1000)
    let W := 2^160*((S:ℝ)+M+paperLog ((M:ℝ)/ε))
    let R := 2^285*h3GBase fsk n M K S (h3GateLog n M S ε)
    ((ai+1+3*qB : ℕ):ℝ) ≤ W ∧ ((ai+ai+1+3*qB : ℕ):ℝ) ≤ W ∧
    ((8^qB*(Gi+1000) : ℕ):ℝ) ≤ R ∧ ((8^qB*(Gi+Gi+1000) : ℕ):ℝ) ≤ R := by
  intro qh qB ai Gi W R
  obtain ⟨hqb,hpb⟩ := batchClogCost hB hB' (by positivity) hj
  obtain ⟨hqh,hph⟩ := batchClogCost hh hh' (by positivity) hj
  have haw : ((ai+ai+1+3*qB : ℕ):ℝ) ≤ W := by
    dsimp only [W, ai, qh, qB]
    push_cast
    linarith only [hqb, hqh, ha, hJ, Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) S]
  refine ⟨le_trans (Nat.cast_le.mpr (by omega)) haw, haw, ?_⟩
  let L := h3GateLog n M S ε
  have hL : 1 ≤ L := hJ.trans hj
  let F := max 1 fsk.constC * (2:ℝ)^(100*fsk.polyDeg)
  let Y := (K:ℝ)*n + Real.sqrt K*M*S
  let U := F*Y*L^(fsk.polyDeg+3)
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (by norm_num))
  have hY : 1 ≤ Y := by
    have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
    have hs : (1:ℝ) ≤ S := by exact_mod_cast hS
    have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
    have ht : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hk
    exact (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ht hm) hs).trans
      (le_add_of_nonneg_left (by positivity))
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hF hY) (one_le_pow₀ hL)
  have hgu : (G:ℝ) + 1000 ≤ 2^47 * U := by
    have h : (G:ℝ) ≤ 2^46 * U := by
      apply hG.trans
      change _ ≤ 2^46 * (F * Y * L ^ (fsk.polyDeg+3))
      rw [← mul_assoc, ← mul_assoc]
      dsimp only [F]
      rw [← mul_assoc, pow_mul]
      have hl : 1 ≤ h3GateLog n M S ε := hL
      dsimp only [L,Y]
      gcongr
      norm_num
    linarith only [h, hU]
  have hgi : (Gi:ℝ) ≤ 2^110 * (U*L^3) := by
    dsimp only [Gi, qh]
    push_cast
    apply (mul_le_mul hph hgu (by positivity) (by have hl : 1 ≤ h3GateLog n M S ε := hL; positivity)).trans
    dsimp only [L]
    exact le_of_eq (by ring)
  have hgi' : (Gi:ℝ)+Gi+1000 ≤ 2^112 * (U*L^3) := by
    have ht : 1 ≤ U*L^3 := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hL)
    linarith only [ht, hgi]
  have hgd : ((8^qB*(Gi+Gi+1000) : ℕ):ℝ) ≤ R := by
    dsimp only [qB]
    push_cast
    have hl : 1 ≤ h3GateLog n M S ε := hL
    apply (mul_le_mul hpb hgi' (by positivity) (by positivity)).trans
    calc
      _ = 2^190 * (F * Y * L ^ (fsk.polyDeg+9)) := by dsimp only [U,L]; ring
      _ ≤ 2^285 * (F * Y * L ^ (fsk.polyDeg+40)) := by
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by norm_num : 190 ≤ (285:ℕ)))
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (by positivity))
          (by positivity) (by positivity)
      _ = R := rfl
  exact ⟨le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by omega))) hgd, hgd⟩


/-- Exact block encodings of both normalized batch moments of a sampler's effect. -/
theorem FreshLevelSampler.h3BatchEffects {n M a S k_q j l : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : FreshLevelSampler (ε := ε) fsk C O k_q j l)
    (acc : Fin M → Fin (2 ^ s.base.q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 1)
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε : 0 < ε) (B h : ℕ) (hB : 1 ≤ B) (hh : 1 ≤ h)
    (hB' : (B:ℝ) ≤ 2^25 * paperLog ((M:ℝ)/ε))
    (hh' : (h:ℝ) ≤ 2^20 * paperLog ((M:ℝ)/ε)) :
    let K := peelingK M k_q j l
    let R := fun i => avgRegisterOp h ((1/2:ℝ) • compiledEffect (b := 0) s.base.V_real s.base.hV_u acc i)
    let W := 2^160*((S:ℝ)+M+paperLog ((M:ℝ)/ε))
    let T := 2^285*h3GBase fsk n M K S (h3GateLog n M S ε)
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
  obtain ⟨haA,haD,hGA,hGD⟩ := h3BatchEffectCost fsk hM hK hS hB hh (paperLog_ge_one _)
    (paperLog_Meps_le_L_gate (n := n) hM hS hε) hB' hh' ha s.hgate_coh
  have hc : 1/2 ≤ (B:ℝ)/2^(Nat.clog 2 B) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm]
    exact_mod_cast pow_clog_two_le_two_mul hB
  have hd : 1 ≤ 2*(h:ℝ)/2^(Nat.clog 2 h) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast pow_clog_two_le_two_mul hh
  have hcA := hc.trans (le_mul_of_one_le_right (by positivity) hd)
  have hcD := hc.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd (n := 2)))
  exact ⟨_, _, _, _, _, _, hcA, hcD, haA, haD, hGA, hGD,
    RetainedBE.batch (E := compiledEffect (b := 0) s.base.V_real s.base.hV_u acc)
      (s.retainedBE acc hacc) B h hB hh⟩

end WUP.GeneralTomography

