/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography.CompiledSpace:
Genuine Finite-Precision Compiled Space-Optimal CountSketch Stage Protocol (Theorem H.8 /
thm:probe-space and space-optimal fresh branch of Main Theorem 2):
- Imports WUP.GeneralTomography.CompiledSpaceCore (exact block-encoded pilot,
  deferred-measurement Stinespring multi-slot CountSketch clean simulation, and
  deterministic parameter/qubit/work bounds).
- Section 4: Compiled CountSketch hashed feedback engine (compiledHashedFeedbackCosted).
- Section 5: Locked stage exports (spaceStageWorkConst, spaceStageWorkDeg,
  compiledProbeSpaceStageCosted, _copies_real_le, _tvLe, _peakQubits_le, _work_le).
-/

import WUP.GeneralTomography.CompiledSpaceCore

set_option linter.unusedVariables false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section


section WorkSumBounds

private lemma hashedShotWork_poly_le {P G M Lk kk r m c_slot gs p_coin p_cell cl4k clM cntjt clm pg po : ℝ}
    (hP1 : 1 ≤ P) (hG1 : 1 ≤ G)
    (hM_nn : 0 ≤ M) (hLk_nn : 0 ≤ Lk) (hkk_nn : 0 ≤ kk)
    (hr_nn : 0 ≤ r) (hm_nn : 0 ≤ m) (hc_nn : 0 ≤ c_slot) (hgs_nn : 0 ≤ gs)
    (hpc_nn : 0 ≤ p_coin) (hpce_nn : 0 ≤ p_cell)
    (hcl4k_nn : 0 ≤ cl4k) (hclM_nn : 0 ≤ clM) (hcnt_nn : 0 ≤ cntjt) (hclm_nn : 0 ≤ clm)
    (hG_eq : pg + po + 1 = G)
    (hM_P : M ≤ P) (hLk_P : Lk ≤ (2 : ℝ) ^ (56 : ℕ) * P) (hkk_P : kk ≤ 16 * P ^ 2)
    (hr_P : r ≤ (2 : ℝ) ^ (89 : ℕ) * P ^ 8) (hm_P : m + 1 ≤ 67 * P)
    (hc_P : c_slot ≤ (2 : ℝ) ^ (100 : ℕ) * P ^ 12) (hgs_P : gs ≤ (2 : ℝ) ^ (38 : ℕ) * P ^ 3)
    (hpc_P : p_coin ≤ 25 * P) (hpce_P : p_cell ≤ 32 * P)
    (hcl4k_P : cl4k ≤ 64 * P ^ 2) (hclM_P : clM ≤ 2 * P)
    (hcnt_P : cntjt ≤ 3 * P) (hclm_P : clm ≤ P) :
    Lk * (8 * kk + c_slot * (pg + 1) +
      3 * r * (m + 1) * (2 * M * (cl4k + clM + cntjt + 4) + clm + 4)) +
    Lk * c_slot * po +
    (M * gs * (p_coin + 1) + Lk * M * (cl4k + p_coin + p_cell + 4) + Lk * M * (p_coin + 2)) ≤
    (2 : ℝ) ^ (162 : ℕ) * P ^ 13 * G := by
  have hP_nn : 0 ≤ P := by linarith only [hP1]
  have hG_nn : 0 ≤ G := by linarith only [hG1]
  have hP13_nn : 0 ≤ P ^ 13 := pow_nonneg hP_nn 13
  have hPG_nn : 0 ≤ P ^ 13 * G := mul_nonneg hP13_nn hG_nn
  have hP_pow : ∀ a b : ℕ, a ≤ b → P ^ a ≤ P ^ b := fun _ _ hab => pow_le_pow_right₀ hP1 hab
  have hP12 : P ≤ P ^ 2 := by simpa using hP_pow 1 2 (by omega)
  have h12 : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
  have hP13 : P ≤ P ^ 3 := by simpa using hP_pow 1 3 (by omega)
  have h13 : (1 : ℝ) ≤ P ^ 3 := one_le_pow₀ hP1
  have hcast : Lk * (8 * kk + c_slot * (pg + 1) +
        3 * r * (m + 1) * (2 * M * (cl4k + clM + cntjt + 4) + clm + 4)) +
      Lk * c_slot * po +
      (M * gs * (p_coin + 1) + Lk * M * (cl4k + p_coin + p_cell + 4) + Lk * M * (p_coin + 2)) =
      Lk * (8 * kk) + Lk * c_slot * G +
      Lk * (3 * r * (m + 1) * (2 * M * (cl4k + clM + cntjt + 4) + clm + 4)) +
      (M * gs * (p_coin + 1) + Lk * M * (cl4k + p_coin + p_cell + 4) + Lk * M * (p_coin + 2)) := by
    rw [← hG_eq]; ring
  rw [hcast]
  have hterm1 : Lk * (8 * kk) ≤ (2 : ℝ) ^ (63 : ℕ) * (P ^ 13 * G) := by
    have hP3 : P ^ 3 ≤ P ^ 13 := hP_pow 3 13 (by omega)
    have h816 : (8 : ℝ) * 16 = (2 : ℝ) ^ (7 : ℕ) := by norm_num
    have hpow : (2 : ℝ) ^ (56 : ℕ) * (2 : ℝ) ^ (7 : ℕ) = (2 : ℝ) ^ (63 : ℕ) := by rw [← pow_add]
    calc Lk * (8 * kk) ≤ ((2 : ℝ) ^ (56 : ℕ) * P) * (8 * (16 * P ^ 2)) := by gcongr
      _ = ((2 : ℝ) ^ (56 : ℕ) * (8 * 16)) * P ^ 3 := by generalize (2 : ℝ) ^ (56 : ℕ) = c; ring
      _ = (2 : ℝ) ^ (63 : ℕ) * P ^ 3 := by rw [h816, hpow]
      _ ≤ (2 : ℝ) ^ (63 : ℕ) * P ^ 13 := mul_le_mul_of_nonneg_left hP3 (space_two_pow_nonneg 63)
      _ ≤ (2 : ℝ) ^ (63 : ℕ) * (P ^ 13 * G) := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_right (mul_nonneg (space_two_pow_nonneg 63) hP13_nn) hG1
  have hterm2 : Lk * c_slot * G ≤ (2 : ℝ) ^ (156 : ℕ) * (P ^ 13 * G) := by
    have hpow : (2 : ℝ) ^ (56 : ℕ) * (2 : ℝ) ^ (100 : ℕ) = (2 : ℝ) ^ (156 : ℕ) := by rw [← pow_add]
    calc Lk * c_slot * G ≤ ((2 : ℝ) ^ (56 : ℕ) * P) * ((2 : ℝ) ^ (100 : ℕ) * P ^ 12) * G := by gcongr
      _ = ((2 : ℝ) ^ (56 : ℕ) * (2 : ℝ) ^ (100 : ℕ)) * (P ^ 13 * G) := by
          generalize (2 : ℝ) ^ (56 : ℕ) = c1; generalize (2 : ℝ) ^ (100 : ℕ) = c2; ring
      _ = (2 : ℝ) ^ (156 : ℕ) * (P ^ 13 * G) := by rw [hpow]
  have hterm3 : Lk * (3 * r * (m + 1) * (2 * M * (cl4k + clM + cntjt + 4) + clm + 4)) ≤
      (2 : ℝ) ^ (161 : ℕ) * (P ^ 13 * G) := by
    have hinner : 2 * M * (cl4k + clM + cntjt + 4) + clm + 4 ≤ 151 * P ^ 3 := by
      have h1 : cl4k + clM + cntjt + 4 ≤ 73 * P ^ 2 := by
        linarith only [hcl4k_P, hclM_P, hcnt_P, hP12, h12]
      have h2 : 2 * M * (cl4k + clM + cntjt + 4) ≤ 2 * P * (73 * P ^ 2) :=
        mul_le_mul (by linarith only [hM_P]) h1 (by positivity) (by positivity)
      have h2' : 2 * P * (73 * P ^ 2) = 146 * P ^ 3 := by ring
      have h3 : clm + 4 ≤ 5 * P ^ 3 := by linarith only [hclm_P, hP13, h13]
      linarith only [h2, h2', h3]
    have hpow : (2 : ℝ) ^ (56 : ℕ) * (2 : ℝ) ^ (89 : ℕ) = (2 : ℝ) ^ (145 : ℕ) := by rw [← pow_add]
    have hc : (3 * 67 * 151 : ℝ) * (2 : ℝ) ^ (145 : ℕ) ≤ (2 : ℝ) ^ (161 : ℕ) :=
      space_mul_two_pow_le (b := 16) (by norm_num) (by omega)
    calc Lk * (3 * r * (m + 1) * (2 * M * (cl4k + clM + cntjt + 4) + clm + 4))
        ≤ ((2 : ℝ) ^ (56 : ℕ) * P) * (3 * ((2 : ℝ) ^ (89 : ℕ) * P ^ 8) * (67 * P) * (151 * P ^ 3)) := by gcongr
      _ = ((3 * 67 * 151 : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (2 : ℝ) ^ (89 : ℕ))) * P ^ 13 := by
          generalize (2 : ℝ) ^ (56 : ℕ) = c1; generalize (2 : ℝ) ^ (89 : ℕ) = c2; ring
      _ = ((3 * 67 * 151 : ℝ) * (2 : ℝ) ^ (145 : ℕ)) * P ^ 13 := by rw [hpow]
      _ ≤ (2 : ℝ) ^ (161 : ℕ) * P ^ 13 := mul_le_mul_of_nonneg_right hc hP13_nn
      _ ≤ (2 : ℝ) ^ (161 : ℕ) * (P ^ 13 * G) := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_right (mul_nonneg (space_two_pow_nonneg 161) hP13_nn) hG1
  have hterm4 : M * gs * (p_coin + 1) + Lk * M * (cl4k + p_coin + p_cell + 4) + Lk * M * (p_coin + 2) ≤
      (2 : ℝ) ^ (65 : ℕ) * (P ^ 13 * G) := by
    have ha : M * gs * (p_coin + 1) ≤ (2 : ℝ) ^ (43 : ℕ) * P ^ 13 := by
      have hpc : p_coin + 1 ≤ 26 * P := by linarith only [hpc_P, hP1]
      have hP5 : P ^ 5 ≤ P ^ 13 := hP_pow 5 13 (by omega)
      have hc : (26 : ℝ) * (2 : ℝ) ^ (38 : ℕ) ≤ (2 : ℝ) ^ (43 : ℕ) :=
        space_mul_two_pow_le (b := 5) (by norm_num) (by omega)
      calc M * gs * (p_coin + 1) ≤ P * ((2 : ℝ) ^ (38 : ℕ) * P ^ 3) * (26 * P) := by gcongr
        _ = (26 * (2 : ℝ) ^ (38 : ℕ)) * P ^ 5 := by generalize (2 : ℝ) ^ (38 : ℕ) = c; ring
        _ ≤ (2 : ℝ) ^ (43 : ℕ) * P ^ 5 := mul_le_mul_of_nonneg_right hc (pow_nonneg hP_nn 5)
        _ ≤ (2 : ℝ) ^ (43 : ℕ) * P ^ 13 := mul_le_mul_of_nonneg_left hP5 (space_two_pow_nonneg 43)
    have hb : Lk * M * (cl4k + p_coin + p_cell + 4) ≤ (2 : ℝ) ^ (64 : ℕ) * P ^ 13 := by
      have hmid : cl4k + p_coin + p_cell + 4 ≤ 125 * P ^ 2 := by
        linarith only [hcl4k_P, hpc_P, hpce_P, hP12, h12]
      have hP4 : P ^ 4 ≤ P ^ 13 := hP_pow 4 13 (by omega)
      have hc : (125 : ℝ) * (2 : ℝ) ^ (56 : ℕ) ≤ (2 : ℝ) ^ (64 : ℕ) :=
        space_mul_two_pow_le (b := 8) (by norm_num) (by omega)
      calc Lk * M * (cl4k + p_coin + p_cell + 4) ≤ ((2 : ℝ) ^ (56 : ℕ) * P) * P * (125 * P ^ 2) := by gcongr
        _ = (125 * (2 : ℝ) ^ (56 : ℕ)) * P ^ 4 := by generalize (2 : ℝ) ^ (56 : ℕ) = c; ring
        _ ≤ (2 : ℝ) ^ (64 : ℕ) * P ^ 4 := mul_le_mul_of_nonneg_right hc (pow_nonneg hP_nn 4)
        _ ≤ (2 : ℝ) ^ (64 : ℕ) * P ^ 13 := mul_le_mul_of_nonneg_left hP4 (space_two_pow_nonneg 64)
    have hc' : Lk * M * (p_coin + 2) ≤ (2 : ℝ) ^ (61 : ℕ) * P ^ 13 := by
      have hpc : p_coin + 2 ≤ 27 * P := by linarith only [hpc_P, hP1]
      have hP3 : P ^ 3 ≤ P ^ 13 := hP_pow 3 13 (by omega)
      have h27 : (27 : ℝ) * (2 : ℝ) ^ (56 : ℕ) ≤ (2 : ℝ) ^ (61 : ℕ) :=
        space_mul_two_pow_le (b := 5) (by norm_num) (by omega)
      calc Lk * M * (p_coin + 2) ≤ ((2 : ℝ) ^ (56 : ℕ) * P) * P * (27 * P) := by gcongr
        _ = (27 * (2 : ℝ) ^ (56 : ℕ)) * P ^ 3 := by generalize (2 : ℝ) ^ (56 : ℕ) = c; ring
        _ ≤ (2 : ℝ) ^ (61 : ℕ) * P ^ 3 := mul_le_mul_of_nonneg_right h27 (pow_nonneg hP_nn 3)
        _ ≤ (2 : ℝ) ^ (61 : ℕ) * P ^ 13 := mul_le_mul_of_nonneg_left hP3 (space_two_pow_nonneg 61)
    have hac : M * gs * (p_coin + 1) + Lk * M * (p_coin + 2) ≤ (2 : ℝ) ^ (62 : ℕ) * P ^ 13 :=
      space_add_mul_le_of_coeff ha hc' (space_two_pow_add_le (by omega) (by omega)) hP13_nn
    have hsum : M * gs * (p_coin + 1) + Lk * M * (cl4k + p_coin + p_cell + 4) + Lk * M * (p_coin + 2) ≤
        (2 : ℝ) ^ (65 : ℕ) * P ^ 13 := by
      have hre : M * gs * (p_coin + 1) + Lk * M * (cl4k + p_coin + p_cell + 4) + Lk * M * (p_coin + 2) =
          (M * gs * (p_coin + 1) + Lk * M * (p_coin + 2)) + Lk * M * (cl4k + p_coin + p_cell + 4) := by ring
      rw [hre]
      exact space_add_mul_le_of_coeff hac hb (space_two_pow_add_le (by omega) (by omega)) hP13_nn
    exact hsum.trans (by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg (space_two_pow_nonneg 65) hP13_nn) hG1)
  have h12' : Lk * (8 * kk) + Lk * c_slot * G ≤ (2 : ℝ) ^ (157 : ℕ) * (P ^ 13 * G) :=
    space_add_mul_le_of_coeff hterm1 hterm2 (space_two_pow_add_le (by omega) (by omega)) hPG_nn
  have h124 : (Lk * (8 * kk) + Lk * c_slot * G) +
      (M * gs * (p_coin + 1) + Lk * M * (cl4k + p_coin + p_cell + 4) + Lk * M * (p_coin + 2)) ≤
      (2 : ℝ) ^ (158 : ℕ) * (P ^ 13 * G) :=
    space_add_mul_le_of_coeff h12' hterm4 (space_two_pow_add_le (by omega) (by omega)) hPG_nn
  have hall : (Lk * (8 * kk) + Lk * c_slot * G) +
      Lk * (3 * r * (m + 1) * (2 * M * (cl4k + clM + cntjt + 4) + clm + 4)) +
      (M * gs * (p_coin + 1) + Lk * M * (cl4k + p_coin + p_cell + 4) + Lk * M * (p_coin + 2)) ≤
      (2 : ℝ) ^ (162 : ℕ) * (P ^ 13 * G) := by
    have hre : (Lk * (8 * kk) + Lk * c_slot * G) +
        Lk * (3 * r * (m + 1) * (2 * M * (cl4k + clM + cntjt + 4) + clm + 4)) +
        (M * gs * (p_coin + 1) + Lk * M * (cl4k + p_coin + p_cell + 4) + Lk * M * (p_coin + 2)) =
        ((Lk * (8 * kk) + Lk * c_slot * G) +
          (M * gs * (p_coin + 1) + Lk * M * (cl4k + p_coin + p_cell + 4) + Lk * M * (p_coin + 2))) +
        Lk * (3 * r * (m + 1) * (2 * M * (cl4k + clM + cntjt + 4) + clm + 4)) := by ring
    rw [hre]
    exact space_add_mul_le_of_coeff h124 hterm3 (space_two_pow_add_le (by omega) (by omega)) hPG_nn
  simpa only [mul_assoc] using hall

private lemma hashedCalls_poly_le {P M q X r m jt : ℝ}
    (hP1 : 1 ≤ P) (hM_nn : 0 ≤ M) (hq_nn : 0 ≤ q) (hX_nn : 0 ≤ X)
    (hr_nn : 0 ≤ r) (hm_nn : 0 ≤ m) (hjt_nn : 0 ≤ jt)
    (hM_P : M ≤ P) (hq_P : q ≤ P) (hX_P : X ≤ P)
    (hr_ub : r ≤ (2 : ℝ) ^ (89 : ℕ) * M ^ 2 * q ^ 2 * X ^ 4)
    (hm_P : m + 1 ≤ 67 * P) (hjt_P : 2 * jt + 1 ≤ 2 * P) :
    r ≤ (2 : ℝ) ^ (89 : ℕ) * P ^ 8 ∧
    3 * r * (m + 1) * (2 * M) * (2 * jt + 1) * M ≤ (2 : ℝ) ^ (100 : ℕ) * P ^ 12 := by
  have hP_nn : 0 ≤ P := by linarith only [hP1]
  have hr_P : r ≤ (2 : ℝ) ^ (89 : ℕ) * P ^ 8 := by
    calc r ≤ (2 : ℝ) ^ (89 : ℕ) * M ^ 2 * q ^ 2 * X ^ 4 := hr_ub
      _ ≤ (2 : ℝ) ^ (89 : ℕ) * P ^ 2 * P ^ 2 * P ^ 4 := by gcongr
      _ = (2 : ℝ) ^ (89 : ℕ) * P ^ 8 := by generalize (2 : ℝ) ^ (89 : ℕ) = c; ring
  have hc : (3 * 67 * 4 : ℝ) * (2 : ℝ) ^ (89 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) :=
    space_mul_two_pow_le (b := 11) (by norm_num) (by omega)
  refine ⟨hr_P, ?_⟩
  calc 3 * r * (m + 1) * (2 * M) * (2 * jt + 1) * M
      ≤ 3 * ((2 : ℝ) ^ (89 : ℕ) * P ^ 8) * (67 * P) * (2 * P) * (2 * P) * P := by gcongr
    _ = ((3 * 67 * 4 : ℝ) * (2 : ℝ) ^ (89 : ℕ)) * P ^ 12 := by generalize (2 : ℝ) ^ (89 : ℕ) = c; ring
    _ ≤ (2 : ℝ) ^ (100 : ℕ) * P ^ 12 := mul_le_mul_of_nonneg_right hc (pow_nonneg hP_nn 12)

private lemma hashedGS_poly_le {P q X g s : ℝ}
    (hP1 : 1 ≤ P) (hq_nn : 0 ≤ q) (hX_nn : 0 ≤ X) (hg_nn : 0 ≤ g) (hs_nn : 0 ≤ s)
    (hq_P : q ≤ P) (hX_P : X ≤ P) (hg_le : g ≤ 2 * X)
    (hs_le : s ≤ 1024 * (18 * (2 : ℝ) ^ (20 : ℕ) * q * g)) :
    g * s + 1 ≤ (2 : ℝ) ^ (38 : ℕ) * P ^ 3 := by
  have hP_nn : 0 ≤ P := by linarith only [hP1]
  have h1 : s ≤ 1024 * (18 * (2 : ℝ) ^ (20 : ℕ) * q * (2 * X)) := hs_le.trans (by gcongr)
  have h2 : g * s ≤ (2 * X) * (1024 * (18 * (2 : ℝ) ^ (20 : ℕ) * q * (2 * X))) :=
    mul_le_mul hg_le h1 hs_nn (by positivity)
  have hqX : q * X ^ 2 ≤ P ^ 3 := by
    calc q * X ^ 2 ≤ P * P ^ 2 := by gcongr
      _ = P ^ 3 := by ring
  have h1P3 : (1 : ℝ) ≤ P ^ 3 := one_le_pow₀ hP1
  have hc1 : (4 * 1024 * 18 : ℝ) * (2 : ℝ) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (37 : ℕ) :=
    space_mul_two_pow_le (b := 17) (by norm_num) (by omega)
  have hc2 : (1 : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) := one_le_pow₀ (by norm_num)
  have hc : (4 * 1024 * 18 : ℝ) * (2 : ℝ) ^ (20 : ℕ) + 1 ≤ (2 : ℝ) ^ (38 : ℕ) :=
    (add_le_add hc1 hc2).trans (space_two_pow_add_le (by omega) (by omega))
  calc g * s + 1
      ≤ (2 * X) * (1024 * (18 * (2 : ℝ) ^ (20 : ℕ) * q * (2 * X))) + 1 := by linarith only [h2]
    _ = ((4 * 1024 * 18 : ℝ) * (2 : ℝ) ^ (20 : ℕ)) * (q * X ^ 2) + 1 := by ring
    _ ≤ ((4 * 1024 * 18 : ℝ) * (2 : ℝ) ^ (20 : ℕ)) * P ^ 3 + P ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hqX (by positivity)) h1P3
    _ = ((4 * 1024 * 18 : ℝ) * (2 : ℝ) ^ (20 : ℕ) + 1) * P ^ 3 := by ring
    _ ≤ (2 : ℝ) ^ (38 : ℕ) * P ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hP_nn 3)

private lemma hashedTotal_combine_le {P G C_hash B_tot M q g pc sumW : ℝ}
    (hP1 : 1 ≤ P) (hG1 : 1 ≤ G) (hCh1 : 1 ≤ C_hash)
    (hB_nn : 0 ≤ B_tot) (hM_nn : 0 ≤ M) (hq_nn : 0 ≤ q) (hg_nn : 0 ≤ g) (hpc_nn : 0 ≤ pc)
    (hM_P : M ≤ P) (hq_P : q ≤ P) (hg1_P : g + 1 ≤ 3 * P) (hpc_P : pc ≤ 32 * P)
    (hBt_le : B_tot ≤ C_hash * q ^ 2 * (g + 1) ^ 3)
    (hsumW : sumW ≤ B_tot * ((2 : ℝ) ^ (162 : ℕ) * P ^ 13 * G)) :
    sumW + B_tot * M * ((2 : ℝ) ^ (56 : ℕ) * M) * (pc + 2) + M * (pc + 2) ≤
      (2 : ℝ) ^ (168 : ℕ) * C_hash * P ^ 18 * G := by
  have hP_nn : 0 ≤ P := by linarith only [hP1]
  have hG_nn : 0 ≤ G := by linarith only [hG1]
  have hCh0 : 0 ≤ C_hash := by linarith only [hCh1]
  have hP8_nn : 0 ≤ P ^ 8 := pow_nonneg hP_nn 8
  have hP13_nn : 0 ≤ P ^ 13 := pow_nonneg hP_nn 13
  have hP18_nn : 0 ≤ P ^ 18 := pow_nonneg hP_nn 18
  have hB_P : B_tot ≤ 27 * C_hash * P ^ 5 := by
    have hcub : (g + 1) ^ 3 ≤ 27 * P ^ 3 := by
      calc (g + 1) ^ 3 ≤ (3 * P) ^ 3 := pow_le_pow_left₀ (by positivity) hg1_P 3
        _ = 27 * P ^ 3 := by ring
    calc B_tot ≤ C_hash * q ^ 2 * (g + 1) ^ 3 := hBt_le
      _ ≤ C_hash * P ^ 2 * (27 * P ^ 3) := by gcongr
      _ = 27 * C_hash * P ^ 5 := by ring
  have h27 : (27 : ℝ) * (2 : ℝ) ^ (162 : ℕ) ≤ (2 : ℝ) ^ (167 : ℕ) :=
    space_mul_two_pow_le (b := 5) (by norm_num) (by omega)
  have hA : sumW ≤ (2 : ℝ) ^ (167 : ℕ) * (C_hash * P ^ 18 * G) := by
    calc sumW ≤ B_tot * ((2 : ℝ) ^ (162 : ℕ) * P ^ 13 * G) := hsumW
      _ ≤ (27 * C_hash * P ^ 5) * ((2 : ℝ) ^ (162 : ℕ) * P ^ 13 * G) :=
          mul_le_mul_of_nonneg_right hB_P (mul_nonneg (mul_nonneg (space_two_pow_nonneg 162) hP13_nn) hG_nn)
      _ = (27 * (2 : ℝ) ^ (162 : ℕ)) * (C_hash * P ^ 18 * G) := by generalize (2 : ℝ) ^ (162 : ℕ) = c; ring
      _ ≤ (2 : ℝ) ^ (167 : ℕ) * (C_hash * P ^ 18 * G) :=
          mul_le_mul_of_nonneg_right h27 (mul_nonneg (mul_nonneg hCh0 hP18_nn) hG_nn)
  have hpc2 : pc + 2 ≤ 34 * P := by linarith only [hpc_P, hP1]
  have h1 : B_tot * M * ((2 : ℝ) ^ (56 : ℕ) * M) * (pc + 2) ≤ (2 : ℝ) ^ (66 : ℕ) * (C_hash * P ^ 8) := by
    have h2734 : (27 * 34 : ℝ) * (2 : ℝ) ^ (56 : ℕ) ≤ (2 : ℝ) ^ (66 : ℕ) :=
      space_mul_two_pow_le (b := 10) (by norm_num) (by omega)
    calc B_tot * M * ((2 : ℝ) ^ (56 : ℕ) * M) * (pc + 2)
        ≤ (27 * C_hash * P ^ 5) * P * ((2 : ℝ) ^ (56 : ℕ) * P) * (34 * P) := by gcongr
      _ = ((27 * 34 : ℝ) * (2 : ℝ) ^ (56 : ℕ)) * (C_hash * P ^ 8) := by generalize (2 : ℝ) ^ (56 : ℕ) = c; ring
      _ ≤ (2 : ℝ) ^ (66 : ℕ) * (C_hash * P ^ 8) := mul_le_mul_of_nonneg_right h2734 (mul_nonneg hCh0 hP8_nn)
  have h2 : M * (pc + 2) ≤ 34 * (C_hash * P ^ 8) := by
    have hP28 : P ^ 2 ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by omega)
    calc M * (pc + 2) ≤ P * (34 * P) := by gcongr
      _ = 34 * (1 * P ^ 2) := by ring
      _ ≤ 34 * (C_hash * P ^ 8) := by gcongr
  have h34_le : (2 : ℝ) ^ (66 : ℕ) + 34 ≤ (2 : ℝ) ^ (67 : ℕ) :=
    (add_le_add le_rfl ((by norm_num : (34 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ)).trans (space_two_pow_le (a := 6) (b := 66) (by omega)))).trans
      (space_two_pow_add_le (by omega) (by omega))
  have hP818 : P ^ 8 ≤ P ^ 18 := pow_le_pow_right₀ hP1 (by omega)
  have hB : B_tot * M * ((2 : ℝ) ^ (56 : ℕ) * M) * (pc + 2) + M * (pc + 2) ≤
      (2 : ℝ) ^ (67 : ℕ) * (C_hash * P ^ 18 * G) := by
    have h8 := space_add_mul_le_of_coeff h1 h2 h34_le (mul_nonneg hCh0 hP8_nn)
    calc _ ≤ (2 : ℝ) ^ (67 : ℕ) * (C_hash * P ^ 8) := h8
      _ ≤ (2 : ℝ) ^ (67 : ℕ) * (C_hash * P ^ 18) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP818 hCh0) (space_two_pow_nonneg 67)
      _ ≤ (2 : ℝ) ^ (67 : ℕ) * (C_hash * P ^ 18) * G :=
          le_mul_of_one_le_right (mul_nonneg (space_two_pow_nonneg 67) (mul_nonneg hCh0 hP18_nn)) hG1
      _ = (2 : ℝ) ^ (67 : ℕ) * (C_hash * P ^ 18 * G) := by rw [mul_assoc]
  have htot := space_add_mul_le_of_coeff hA hB (space_two_pow_add_le (a := 167) (b := 67) (c := 168) (by omega) (by omega))
    (mul_nonneg (mul_nonneg hCh0 hP18_nn) hG_nn)
  rw [add_assoc]
  simpa only [mul_assoc] using htot

lemma hashedFeedback_workSum_le {n M k_q X K : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (perCallGates perCallOracles : ℕ) :
    let q : ℕ := 2 ^ k_q
    let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
    let hp := mkHashedParams n K M q X W
    let B_total : ℕ := hashedBTotal n K M q X W
    let r_slot : ℕ := hashedRSlot M q X
    let m_slot : ℕ := hashedMSlot n K M q X W ξ_stage
    let p_coin : ℕ := hashedPCoin n K M q X W ξ_stage
    let p_cell : ℕ := hashedPCell n K M q X W ξ_stage
    let callsPerSlot : ℕ := 3 * r_slot * (m_slot + 1) * (2 * M) * (2 * j_t.val + 1) * M
    let W_shot : ℕ → ℕ := fun step_k =>
      let Lk := hashedStepSlots n K M q X W step_k
      let kk := hashedStepBins n K M q X W step_k
      Lk * (8 * kk + callsPerSlot * (perCallGates + 1) +
        3 * r_slot * (m_slot + 1) *
          (2 * M * (Nat.clog 2 (4 * kk) + Nat.clog 2 M + counterBits (2 * j_t.val + 1) + 4) +
            Nat.clog 2 (m_slot + 2) + 4)) +
      Lk * callsPerSlot * perCallOracles +
      (M * (hp.g * hp.s + 1) * (p_coin + 1) +
        Lk * M * (Nat.clog 2 (4 * kk) + p_coin + p_cell + 4) +
        Lk * M * (p_coin + 2))
    let postHHatBitOps : ℕ := B_total * M * (2 ^ 56 * M) * (p_cell + 2)
    let postPeelBitOps : ℕ := M * (p_cell + 2)
    (∑ step_k ∈ Finset.range (hp.g * hp.s + 1),
        ((if step_k = 0 then hp.s * hp.B else hp.B : ℕ) : ℝ) * (W_shot step_k : ℝ)) +
      (postHHatBitOps : ℝ) + (postPeelBitOps : ℝ) ≤
      (2 : ℝ) ^ (168 : ℕ) * hashedFeedbackRateSpec_of_feedbackInfo.C_hash *
        (((n : ℝ) + 1) * (M : ℝ) * (X : ℝ) * (q : ℝ) * ((K : ℝ) + 1) *
          paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))) ^ (18 : ℕ) *
        ((perCallGates : ℝ) + (perCallOracles : ℝ) + 1) := by
  intro q W hp B_total r_slot m_slot p_coin p_cell callsPerSlot W_shot postHHatBitOps postPeelBitOps
  have hq2 : 2 ≤ q := by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; dsimp only [q]; omega
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hX1 : 1 ≤ X := by omega
  have hX_ne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let L_stage : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
  let P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (X : ℝ) * (q : ℝ) * ((K : ℝ) + 1) * L_stage
  let G : ℝ := (perCallGates : ℝ) + (perCallOracles : ℝ) + 1
  have hL := stageLog_bounds hM hkq hX hξ hξ1
  obtain ⟨_, hr_ub, hm_ub, hclogm_ub, _, hpcoin_ub, hpcell_ub, _, _⟩ :=
    hashedSimParams_bounds (n := n) (K := K) (W := W) hM hkq hX hξ hξ1
  have hBt := hashedTotalShots_bounds (n := n) (K := K) (W := W) hM hq2 hX
  have hL13 : 13 ≤ L_stage := hL.1
  have hLM : Real.logb 2 (M : ℝ) ≤ L_stage := hL.2.2.1
  have hLX : Real.logb 2 (X : ℝ) ≤ L_stage := hL.2.2.2.1
  have hgL : (hp.g : ℝ) ≤ 2 * L_stage + 1 := hL.2.2.2.2.2.2
  have hG1 : (1 : ℝ) ≤ G := by
    dsimp only [G]
    linarith only [Nat.cast_nonneg (α := ℝ) perCallGates, Nat.cast_nonneg (α := ℝ) perCallOracles]
  obtain ⟨hP1, hM_P, hX_P, hq_P, hL_P⟩ := stagePoly_factor_bounds (n := n) (K := K) hM hkq hX hξ hξ1
  have hm_P : (m_slot : ℝ) + 1 ≤ 67 * P := by
    have hm_ub' : (m_slot : ℝ) ≤ 66 * L_stage := hm_ub
    linarith only [hm_ub', hL13, hL_P]
  have hjt_P : 2 * (j_t.val : ℝ) + 1 ≤ 2 * P := by
    have h1 : 2 * j_t.val + 1 ≤ 2 * X := by have := j_t.isLt; omega
    have h2 : 2 * (j_t.val : ℝ) + 1 ≤ 2 * (X : ℝ) := by exact_mod_cast h1
    linarith only [h2, hX_P]
  have hrc := hashedCalls_poly_le hP1 (Nat.cast_nonneg M) (Nat.cast_nonneg q) (Nat.cast_nonneg X)
    (Nat.cast_nonneg r_slot) (Nat.cast_nonneg m_slot) (Nat.cast_nonneg j_t.val)
    hM_P hq_P hX_P hr_ub hm_P hjt_P
  have hr_P : (r_slot : ℝ) ≤ (2 : ℝ) ^ (89 : ℕ) * P ^ 8 := hrc.1
  have hcalls_P : (callsPerSlot : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) * P ^ 12 := by
    have hcast : (callsPerSlot : ℝ) =
        3 * (r_slot : ℝ) * ((m_slot : ℝ) + 1) * (2 * (M : ℝ)) * (2 * (j_t.val : ℝ) + 1) * (M : ℝ) := by
      dsimp only [callsPerSlot]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]; exact hrc.2
  have hgs_P : ((hp.g * hp.s + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (38 : ℕ) * P ^ 3 := by
    have hg1 : 1 ≤ hp.g := by
      dsimp only [hp, mkHashedParams]; exact Nat.clog_pos one_lt_two (by nlinarith only [hX2])
    have hr1 : 1 ≤ hp.r := by
      dsimp only [hp, mkHashedParams]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hg1
    have hs_le : (hp.s : ℝ) ≤ 1024 * (18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (hp.g : ℝ)) := by
      have h1 := (WUP.InfoGain.rotStep_bounds hr1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).2.2
      change (hp.s : ℝ) ≤ 512 * ((hp.r : ℝ) / (1 / 2)) at h1
      have hr_eq : (hp.r : ℝ) = 18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (hp.g : ℝ) := by
        dsimp only [hp, mkHashedParams]; simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hr_eq] at h1; linarith only [h1]
    have hg_le : (hp.g : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast clog_two_sq_le_two_mul X
    have hcast : ((hp.g * hp.s + 1 : ℕ) : ℝ) = (hp.g : ℝ) * (hp.s : ℝ) + 1 := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [hcast]
    exact hashedGS_poly_le hP1 (Nat.cast_nonneg q) (Nat.cast_nonneg X)
      (Nat.cast_nonneg hp.g) (Nat.cast_nonneg hp.s) hq_P hX_P hg_le hs_le
  have hp_coin_P : (p_coin : ℝ) ≤ 25 * P := by
    have hp1 : (p_coin : ℝ) ≤ 25 * L_stage := hpcoin_ub; linarith only [hp1, hL_P]
  have hp_cell_P : (p_cell : ℝ) ≤ 32 * P := by
    have hp2 : (p_cell : ℝ) ≤ 32 * L_stage := hpcell_ub; linarith only [hp2, hL_P]
  have hclogM_P : (Nat.clog 2 M : ℝ) ≤ 2 * P := by
    have h1 : (Nat.clog 2 M : ℝ) ≤ L_stage + 1 := (clog_two_lt_logb_add_one hM).trans (by linarith only [hLM])
    linarith only [h1, hP1, hL_P]
  have hcntjt_P : (counterBits (2 * j_t.val + 1) : ℝ) ≤ 3 * P := by
    have hle : counterBits (2 * j_t.val + 1) ≤ Nat.clog 2 (2 * X) :=
      Nat.clog_mono_right 2 (by have := j_t.isLt; omega)
    have h1 := clog_two_lt_logb_add_one (show 1 ≤ 2 * X by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num) hX_ne,
      Real.logb_self_eq_one one_lt_two] at h1
    have hleR : (counterBits (2 * j_t.val + 1) : ℝ) ≤ (Nat.clog 2 (2 * X) : ℝ) := by exact_mod_cast hle
    linarith only [h1, hleR, hLX, hP1, hL_P]
  have hclogm_P : (Nat.clog 2 (m_slot + 2) : ℝ) ≤ P := by
    have h1 : (Nat.clog 2 (m_slot + 2) : ℝ) ≤ L_stage := hclogm_ub; linarith only [h1, hL_P]
  have hW_shot_ub : ∀ step_k : ℕ, (W_shot step_k : ℝ) ≤ (2 : ℝ) ^ (162 : ℕ) * P ^ 13 * G := by
    intro step_k
    have hW0 : 0 ≤ W := by dsimp only [W]; positivity
    have hWM : W ≤ (M : ℝ) := div_le_self (Nat.cast_nonneg M) (by exact_mod_cast (show 1 ≤ j_t.val + 1 by omega))
    have hLk_P : (hashedStepSlots n K M q X W step_k : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) * P :=
      (hashedStepSlots_le (n := n) (K := K) (W := W) hM hq2 hX hW0 hWM step_k).trans
        (mul_le_mul_of_nonneg_left hM_P (space_two_pow_nonneg 56))
    have hkk_P : (hashedStepBins n K M q X W step_k : ℝ) ≤ 16 * P ^ 2 :=
      hashedStepBins_poly_le (W := W) hn hK hM hkq hX hξ hξ1 step_k
    have hclog4k_P : (Nat.clog 2 (4 * hashedStepBins n K M q X W step_k) : ℝ) ≤ 64 * P ^ 2 := by
      have h1 : Nat.clog 2 (4 * hashedStepBins n K M q X W step_k) ≤ 4 * hashedStepBins n K M q X W step_k :=
        (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
      have h1R : (Nat.clog 2 (4 * hashedStepBins n K M q X W step_k) : ℝ) ≤
          4 * (hashedStepBins n K M q X W step_k : ℝ) := by exact_mod_cast h1
      linarith only [h1R, hkk_P]
    dsimp only [W_shot]
    have hcast : (((hashedStepSlots n K M q X W step_k *
          (8 * hashedStepBins n K M q X W step_k + callsPerSlot * (perCallGates + 1) +
            3 * r_slot * (m_slot + 1) *
              (2 * M * (Nat.clog 2 (4 * hashedStepBins n K M q X W step_k) + Nat.clog 2 M +
                counterBits (2 * j_t.val + 1) + 4) + Nat.clog 2 (m_slot + 2) + 4)) +
          hashedStepSlots n K M q X W step_k * callsPerSlot * perCallOracles +
          (M * (hp.g * hp.s + 1) * (p_coin + 1) +
            hashedStepSlots n K M q X W step_k * M *
              (Nat.clog 2 (4 * hashedStepBins n K M q X W step_k) + p_coin + p_cell + 4) +
            hashedStepSlots n K M q X W step_k * M * (p_coin + 2)) : ℕ) : ℝ)) =
        (hashedStepSlots n K M q X W step_k : ℝ) *
          (8 * (hashedStepBins n K M q X W step_k : ℝ) + (callsPerSlot : ℝ) * ((perCallGates : ℝ) + 1) +
            3 * (r_slot : ℝ) * ((m_slot : ℝ) + 1) *
              (2 * (M : ℝ) * ((Nat.clog 2 (4 * hashedStepBins n K M q X W step_k) : ℝ) + (Nat.clog 2 M : ℝ) +
                (counterBits (2 * j_t.val + 1) : ℝ) + 4) + (Nat.clog 2 (m_slot + 2) : ℝ) + 4)) +
        (hashedStepSlots n K M q X W step_k : ℝ) * (callsPerSlot : ℝ) * (perCallOracles : ℝ) +
        ((M : ℝ) * ((hp.g * hp.s + 1 : ℕ) : ℝ) * ((p_coin : ℝ) + 1) +
          (hashedStepSlots n K M q X W step_k : ℝ) * (M : ℝ) *
            ((Nat.clog 2 (4 * hashedStepBins n K M q X W step_k) : ℝ) + (p_coin : ℝ) + (p_cell : ℝ) + 4) +
          (hashedStepSlots n K M q X W step_k : ℝ) * (M : ℝ) * ((p_coin : ℝ) + 2)) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    exact hashedShotWork_poly_le hP1 hG1
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rfl hM_P hLk_P hkk_P hr_P hm_P hcalls_P hgs_P hp_coin_P hp_cell_P
      hclog4k_P hclogM_P hcntjt_P hclogm_P
  have hsumW :
      ∑ step_k ∈ Finset.range (hp.g * hp.s + 1),
        ((if step_k = 0 then hp.s * hp.B else hp.B : ℕ) : ℝ) * (W_shot step_k : ℝ) ≤
      (B_total : ℝ) * ((2 : ℝ) ^ (162 : ℕ) * P ^ 13 * G) := by
    have hsumB : (∑ step_k ∈ Finset.range (hp.g * hp.s + 1),
        ((if step_k = 0 then hp.s * hp.B else hp.B : ℕ) : ℝ)) = (B_total : ℝ) := by
      have hnat : ∑ step_k ∈ Finset.range (hp.g * hp.s + 1), (if step_k = 0 then hp.s * hp.B else hp.B) = B_total := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Finset.sum_const,
          Finset.card_range, smul_eq_mul]
        dsimp only [B_total, hashedBTotal]; ring
      exact_mod_cast hnat
    calc ∑ step_k ∈ Finset.range (hp.g * hp.s + 1), _
        ≤ ∑ step_k ∈ Finset.range (hp.g * hp.s + 1),
            ((if step_k = 0 then hp.s * hp.B else hp.B : ℕ) : ℝ) * ((2 : ℝ) ^ (162 : ℕ) * P ^ 13 * G) :=
          Finset.sum_le_sum fun step_k _ => mul_le_mul_of_nonneg_left (hW_shot_ub step_k) (Nat.cast_nonneg _)
      _ = (B_total : ℝ) * ((2 : ℝ) ^ (162 : ℕ) * P ^ 13 * G) := by rw [← Finset.sum_mul, hsumB]
  have hpost1 : (postHHatBitOps : ℝ) =
      (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) * ((p_cell : ℝ) + 2) := by
    dsimp only [postHHatBitOps]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpost2 : (postPeelBitOps : ℝ) = (M : ℝ) * ((p_cell : ℝ) + 2) := by
    dsimp only [postPeelBitOps]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hpost1, hpost2]
  have hCh_eq : hashedFeedbackRateSpec_of_feedbackInfo.C_hash = hashedCHash := rfl
  rw [hCh_eq]
  have hg1_P : (hp.g : ℝ) + 1 ≤ 3 * P := by linarith only [hgL, hL13, hL_P]
  exact hashedTotal_combine_le hP1 hG1 hashedCHash_ge1
    (Nat.cast_nonneg B_total) (Nat.cast_nonneg M) (Nat.cast_nonneg q) (Nat.cast_nonneg hp.g) (Nat.cast_nonneg p_cell)
    hM_P hq_P hg1_P hp_cell_P hBt.2.1 hsumW


private lemma pilotWork_poly_le {P G C_hash M X kq clM clX pg po W_pil : ℝ}
    (hP1 : 1 ≤ P) (hG1 : 1 ≤ G) (hCh1 : 1 ≤ C_hash)
    (hM_nn : 0 ≤ M) (hX_nn : 0 ≤ X) (hkq_nn : 0 ≤ kq)
    (hclM_nn : 0 ≤ clM) (hclX_nn : 0 ≤ clX) (hpg_nn : 0 ≤ pg) (hpo_nn : 0 ≤ po)
    (hG_eq : pg + po + 1 = G)
    (hM_P : M ≤ P) (hX_P : X ≤ P) (hkq_P : 1 + kq ≤ 2 * P)
    (hclM_P : clM + 1 ≤ 3 * P) (hclX_P : clX + 1 ≤ 3 * P)
    (hW : W_pil ≤ 4096 * (1 + kq) * (X * M * (pg + 16 * (clM + 1)) + X * M * po + X * (clM + 1)) +
      4096 * (1 + kq) * X * (clX + 1)) :
    W_pil ≤ (2 : ℝ) ^ (25 : ℕ) * C_hash * P ^ (18 : ℕ) * G := by
  have hP_nn : 0 ≤ P := by linarith only [hP1]
  have hG_nn : 0 ≤ G := by linarith only [hG1]
  have hGO : pg + po ≤ G := by linarith only [hG_eq]
  have hP23 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by omega)
  have hP34 : P ^ 3 ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by omega)
  have hP418 : P ^ 4 ≤ P ^ 18 := pow_le_pow_right₀ hP1 (by omega)
  have h1 : X * M * (pg + po) ≤ P ^ 3 * G := by
    calc X * M * (pg + po) ≤ P * P * G := by gcongr
      _ = P ^ 2 * G := by ring
      _ ≤ P ^ 3 * G := mul_le_mul_of_nonneg_right hP23 hG_nn
  have h2 : X * M * (16 * (clM + 1)) ≤ 48 * P ^ 3 * G := by
    calc X * M * (16 * (clM + 1)) ≤ P * P * (16 * (3 * P)) := by gcongr
      _ = 48 * P ^ 3 := by ring
      _ ≤ 48 * P ^ 3 * G := le_mul_of_one_le_right (by positivity) hG1
  have h3 : X * (clM + 1) ≤ 3 * P ^ 3 * G := by
    calc X * (clM + 1) ≤ P * (3 * P) := by gcongr
      _ = 3 * P ^ 2 := by ring
      _ ≤ 3 * P ^ 3 := by gcongr
      _ ≤ 3 * P ^ 3 * G := le_mul_of_one_le_right (by positivity) hG1
  have hinner : X * M * (pg + 16 * (clM + 1)) + X * M * po + X * (clM + 1) ≤ 52 * P ^ 3 * G := by
    have hrew : X * M * (pg + 16 * (clM + 1)) + X * M * po + X * (clM + 1) =
        X * M * (pg + po) + X * M * (16 * (clM + 1)) + X * (clM + 1) := by ring
    linarith only [hrew, h1, h2, h3]
  have htermA : 4096 * (1 + kq) * (X * M * (pg + 16 * (clM + 1)) + X * M * po + X * (clM + 1)) ≤
      425984 * (P ^ 4 * G) := by
    calc _ ≤ 4096 * (2 * P) * (52 * P ^ 3 * G) := by gcongr
      _ = 425984 * (P ^ 4 * G) := by ring
  have htermB : 4096 * (1 + kq) * X * (clX + 1) ≤ 24576 * (P ^ 4 * G) := by
    calc _ ≤ 4096 * (2 * P) * P * (3 * P) := by gcongr
      _ = 24576 * P ^ 3 := by ring
      _ ≤ 24576 * P ^ 4 := by gcongr
      _ ≤ 24576 * P ^ 4 * G := le_mul_of_one_le_right (by positivity) hG1
      _ = 24576 * (P ^ 4 * G) := by ring
  have htot : W_pil ≤ (2 : ℝ) ^ (25 : ℕ) * P ^ 4 * G := by
    have hPG4 : 0 ≤ P ^ 4 * G := mul_nonneg (pow_nonneg hP_nn 4) hG_nn
    have hsum := space_add_mul_le_of_coeff htermA htermB (by norm_num : (425984 + 24576 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ)) hPG4
    exact hW.trans (by simpa only [mul_assoc] using hsum)
  calc W_pil ≤ (2 : ℝ) ^ (25 : ℕ) * P ^ 4 * G := htot
    _ = (2 : ℝ) ^ (25 : ℕ) * 1 * P ^ 4 * G := by ring
    _ ≤ (2 : ℝ) ^ (25 : ℕ) * C_hash * P ^ 18 * G := by gcongr

end WorkSumBounds

/-! ## Section 4: Compiled CountSketch Hashed Feedback Engine (`compiledHashedFeedbackCosted`) -/

section CompiledHashedFeedback

open scoped Matrix.Norms.L2Operator

lemma singleStep_singleCopyPOVM_protocolLaw {d α Out : Type} [Fintype d] [DecidableEq d]
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Out] [DecidableEq Out]
    (Λ : POVM α d) (g o b postB q : ℕ) (f : α → Out) (ω : MState d) :
    (CostedBatchProtocol.singleStep (B := 1) le_rfl (singleCopyPOVM Λ) g o b postB q f).protocolLaw ω =
      probMap f (Λ.measure ω) := by
  ext y
  have hpt : ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : ProbDistribution β) (a : β),
      (μ a : ℝ) = probExpect μ (fun x => if x = a then (1 : ℝ) else 0) := fun μ a => by
    unfold probExpect; rw [Finset.sum_eq_single a]; · simp
    · intro x _ hx; simp [hx]
    · simp
  rw [hpt, hpt]
  change probExpect (probMap AdaptiveBatchProtocol.transcriptOut
      ((CostedBatchProtocol.singleStep (B := 1) le_rfl (singleCopyPOVM Λ) g o b postB q f).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ω))) _ = _
  rw [probExpect_map]
  change probExpect
      ((CostedBatchProtocol.singleStep (B := 1) le_rfl (singleCopyPOVM Λ) g o b postB q f).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ω))
      (fun τ => (fun x => if x = y then (1 : ℝ) else 0) (CostedBatchProtocol.transcriptOut τ)) = _
  rw [CostedBatchProtocol.singleStep_probExpect_out (h := fun x => if x = y then (1 : ℝ) else 0), probExpect_map]
  change probExpect ((singleCopyPOVM Λ).measure (ω ⊗ᴹ^ 1)) _ = _
  rw [singleCopyPOVM_measure]

lemma oneShotProto_protocolLaw_eq_probMap {d : Type} [Fintype d] [DecidableEq d]
    {r g M B : ℕ} {γ : ℝ} (S : StateIndepFeedbackSpec d r g M B γ)
    (k : Fin (g * WUP.InfoGain.rotStep r γ + 1))
    (y_past : Fin k.val → Fin M → ℝ) (ω : MState d) :
    AdaptiveBatchProtocol.protocolLaw (S.oneShotProto k y_past) ω =
      probMap (fun p : S.RawOut k.val × S.CellType k.val => fun q' => (S.decode k.val p.1 q', p.2 q'))
        ((prodClassicalPOVM (S.shotPOVM k y_past) (S.cellDist k.val)).measure ω) := by
  classical
  let Λ_prod := prodClassicalPOVM (S.shotPOVM k y_past) (S.cellDist k.val)
  let e : Fin (Fintype.card (S.RawOut k.val × S.CellType k.val)) ≃ S.RawOut k.val × S.CellType k.val :=
    (Fintype.equivFin _).symm
  let _ : Nonempty (S.RawOut k.val × S.CellType k.val) := ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩
  ext s
  rw [probMap_apply]
  have hfiltR : ∑ p ∈ Finset.univ.filter (fun p : S.RawOut k.val × S.CellType k.val =>
        (fun q' => (S.decode k.val p.1 q', p.2 q')) = s), (Λ_prod.measure ω p : ℝ) =
      ∑ p : S.RawOut k.val × S.CellType k.val,
        (Λ_prod.measure ω p : ℝ) * if (fun q' => (S.decode k.val p.1 q', p.2 q')) = s then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [hfiltR]
  change (probMap AdaptiveBatchProtocol.transcriptOut
      (AdaptiveBatchProtocol.transcriptLaw (S.oneShotProto k y_past) (AdaptiveBatchProtocol.iidSupply ω)) s : ℝ) = _
  rw [probMap_apply]
  have hfiltL : ∑ tr ∈ Finset.univ.filter (fun tr => AdaptiveBatchProtocol.transcriptOut tr = s),
        (AdaptiveBatchProtocol.transcriptLaw (S.oneShotProto k y_past) (AdaptiveBatchProtocol.iidSupply ω) tr : ℝ) =
      ∑ tr : AdaptiveBatchProtocol.Transcript (S.oneShotProto k y_past),
        (AdaptiveBatchProtocol.transcriptLaw (S.oneShotProto k y_past) (AdaptiveBatchProtocol.iidSupply ω) tr : ℝ) *
          if AdaptiveBatchProtocol.transcriptOut tr = s then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun tr _ => by split_ifs <;> simp
  rw [hfiltL]
  change ∑ tr : AdaptiveBatchProtocol.Transcript (.step 1 le_rfl _ Fintype.card_pos
      (singleCopyPOVM (reindexPOVM e Λ_prod)) _), _ = _
  rw [AdaptiveBatchProtocol.sum_transcript_step]
  have hterm : ∀ j : Fin (Fintype.card (S.RawOut k.val × S.CellType k.val)),
      ∑ t : PUnit,
        (((singleCopyPOVM (reindexPOVM e Λ_prod)).measure (ω ⊗ᴹ^ 1) j : ℝ) *
          (ProbDistribution.constant PUnit.unit t : ℝ)) *
          (if (fun q' => (S.decode k.val (e j).1 q', (e j).2 q')) = s then (1 : ℝ) else 0) =
      (Λ_prod.measure ω (e j) : ℝ) *
        if (fun q' => (S.decode k.val (e j).1 q', (e j).2 q')) = s then (1 : ℝ) else 0 := fun j => by
    rw [Fintype.sum_unique, singleCopyPOVM_measure, reindexPOVM_measure]
    simp [ProbDistribution.constant]
  refine (Finset.sum_congr rfl fun j _ => hterm j).trans ?_
  exact Equiv.sum_comp e (fun p : S.RawOut k.val × S.CellType k.val =>
    (Λ_prod.measure ω p : ℝ) * if (fun q' => (S.decode k.val p.1 q', p.2 q')) = s then (1 : ℝ) else 0)

/-- Single 1-copy compiled CountSketch shot protocol at feedback step `step_k` with past readings `yp`
    (clamped to `± 2^50 M q X^3` so clean-simulation parameters `(r_slot, m_slot)` are uniform). -/
def compiledHashedShotCosted {n M k_q X K : ℕ} {A_QEQ : Type}
    [Fintype A_QEQ] [DecidableEq A_QEQ] [Zero A_QEQ] [NeZero M]
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (perCallGates perCallOracles auxQubits : ℕ)
    (QEQ : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hD_ge : ∀ i, R' i ^ 2 ≤ D' i)
    (U_QEQ : Fin M → Matrix (A_QEQ × (Fin K → QubitVec n)) (A_QEQ × (Fin K → QubitVec n)) ℂ)
    (hU_QEQ_u : ∀ i, U_QEQ i ∈ Matrix.unitaryGroup (A_QEQ × (Fin K → QubitVec n)) ℂ)
    (hU_QEQ_zb : ∀ i, zeroBlock (U_QEQ i) = (QEQ i).mat)
    (step_k : Fin ((mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).g *
      (mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).s + 1))
    (yp : Fin step_k.val → Fin M → ℝ) :
    CostedBatchProtocol (Fin K → QubitVec n)
      ((hashedFeedbackSpec (W := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) hM
        (by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; omega) hX R' D' hD_ge).ShotVal step_k.val) 1 :=
  let q : ℕ := 2 ^ k_q
  have hq2 : 2 ≤ q := by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; dsimp only [q]; omega
  have hM_pos : 0 < M := by omega
  let _ : NeZero (2 * M) := ⟨by omega⟩
  let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
  let hp := mkHashedParams n K M q X W
  let S := hashedFeedbackSpec (W := W) hM hq2 hX R' D' hD_ge
  let B_total : ℕ := hashedBTotal n K M q X W
  let α_ub : ℝ := (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4
  let r_slot : ℕ := hashedRSlot M q X
  let ξ_slot : ℝ := hashedXiSlot n K M q X W ξ_stage
  let m_slot : ℕ := hashedMSlot n K M q X W ξ_stage
  let p_coin : ℕ := hashedPCoin n K M q X W ξ_stage
  let p_cell : ℕ := hashedPCell n K M q X W ξ_stage
  let Y_max : ℝ := (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3
  let uk := hashedStepU n K M q X W step_k
  let Lk := hashedStepSlots n K M q X W step_k.val
  let kk := hashedStepBins n K M q X W step_k.val
  have hkk : 1 ≤ kk := hashedStepBins_pos n K M q X W step_k.val
  let lam : ℝ := 2 * uk / Real.sqrt (Lk : ℝ)
  have huk_pos : 0 < uk := S.hu_pos step_k
  have hLk_pos : 0 < (Lk : ℝ) := by exact_mod_cast hashedStepSlots_pos n K M q X W step_k.val
  have hlam_pos : 0 < lam := div_pos (mul_pos (by norm_num) huk_pos) (Real.sqrt_pos.mpr hLk_pos)
  let yp_clamp : Fin step_k.val → Fin M → ℝ := fun j i => max (-Y_max) (min Y_max (yp j i))
  let y_ext : Fin (hp.g * hp.s + 1) → Fin M → ℝ :=
    fun j i => if hj : j.val < step_k.val then yp_clamp ⟨j.val, hj⟩ i else 0
  let cHat : Fin M → ℝ := WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext step_k
  let w : Fin M → ℝ := fun i => if step_k.val = 0 then 0 else 64 * uk ^ 2 * (cHat i - 1 / 4)
  let α_slot : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + lam)
  let U_slot : (Fin M → Fin (4 * kk)) → QubitVec M →
      Matrix ((Fin (2 * M) × A_QEQ) × (QubitVec (4 * kk) × (Fin K → QubitVec n)))
             ((Fin (2 * M) × A_QEQ) × (QubitVec (4 * kk) × (Fin K → QubitVec n))) ℂ := fun b g =>
    (hashedSlotBlockEnc hM_pos w hlam_pos b g QEQ U_QEQ hU_QEQ_u hU_QEQ_zb).choose
  have hU_slot_be : ∀ b g, IsBlockEncoding (U_slot b g) (hashedSlotShiftedHam w lam b g QEQ).mat α_slot 0 :=
    fun b g => (hashedSlotBlockEnc hM_pos w hlam_pos b g QEQ U_QEQ hU_QEQ_u hU_QEQ_zb).choose_spec
  have hα_pos : 0 < α_slot := by
    dsimp only [α_slot]
    have hsum_pos : 0 < ∑ i : Fin M, (|w i| + lam) :=
      Finset.sum_pos (fun i _ => lt_of_lt_of_le hlam_pos (le_add_of_nonneg_left (abs_nonneg _)))
        ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
    linarith
  have hyp_clamp : ∀ j i, |yp_clamp j i| ≤ Y_max := fun j i => by
    have hY_nn : 0 ≤ Y_max := by dsimp only [Y_max]; positivity
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hα_le : α_slot ≤ α_ub := hashedAlphaSlot_le (n := n) (K := K) (W := W) hM hq2 hX step_k yp_clamp hyp_clamp
  have hparams := hashedSimParams_bounds (n := n) (K := K) (W := W) hM hkq hX hξ hξ1
  have hsim : ∀ b g,
      cleanSimUnitary (U_slot b g) α_slot r_slot m_slot ∈
        Matrix.unitaryGroup (TaylorAnc m_slot (Fin (2 * M) × A_QEQ) × (QubitVec (4 * kk) × (Fin K → QubitVec n))) ℂ ∧
      ∀ {ref : Type} [Fintype ref] [DecidableEq ref]
        (ψ : EuclideanSpace ℂ ((QubitVec (4 * kk) × (Fin K → QubitVec n)) × ref)), ‖ψ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (cleanSimUnitary (U_slot b g) α_slot r_slot m_slot))
            (embedClean ψ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := ref) (unitaryEvol (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ) α_slot)) ψ)‖ ≤ ξ_slot :=
    fun b g => by
      have hzb : zeroBlock (U_slot b g) = (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat := by
        have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp (hU_slot_be b g).2)
        have hmul := congrArg (fun X => ((α_slot⁻¹ : ℝ) : ℂ) • X) h0
        simp only [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hα_pos.ne', Complex.ofReal_one, one_smul] at hmul
        rw [HermitianMat.mat_smul]
        exact hmul.symm
      exact clean_sim_general_anc_of_ge (U_slot b g) (hU_slot_be b g).1
        (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ) hzb α_slot
        hparams.1.1 hparams.1.2 (le_max_left _ _)
        (by
          rw [abs_of_pos hα_pos]
          have h1 : 2 * α_slot ≤ 2 * α_ub := by linarith
          exact h1.trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈2 * α_ub⌉₊)))
        (Nat.le_ceil _)
  let V_slot := fun b g => cleanSimUnitary (U_slot b g) α_slot r_slot m_slot
  let Λ_comp : POVM (S.RawOut step_k.val) (Fin K → QubitVec n) :=
    compMultiSlotPOVM (L := Lk) hkk p_coin V_slot (fun b g => (hsim b g).1)
  let cell_comp : ProbDistribution (S.CellType step_k.val) :=
    probProdPi (fun q' : Fin (S.S_shot step_k.val) =>
      roundUnifFinDist (S.M_shot step_k.val q') (S.hM_shot step_k.val q') p_cell)
  let _ : Nonempty (S.RawOut step_k.val × S.CellType step_k.val) :=
    ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩
  let callsPerSlot : ℕ := 3 * r_slot * (m_slot + 1) * (2 * M) * (2 * j_t.val + 1) * M
  let shotGates : ℕ :=
    Lk * (8 * kk + callsPerSlot * (perCallGates + 1) +
      3 * r_slot * (m_slot + 1) *
        (2 * M * (Nat.clog 2 (4 * kk) + Nat.clog 2 M + counterBits (2 * j_t.val + 1) + 4) +
          Nat.clog 2 (m_slot + 2) + 4))
  let shotOracles : ℕ := Lk * callsPerSlot * perCallOracles
  let shotBitOps : ℕ :=
    M * (hp.g * hp.s + 1) * (p_coin + 1) +
      Lk * M * (Nat.clog 2 (4 * kk) + p_coin + p_cell + 4)
  let postShotBitOps : ℕ := Lk * M * (p_coin + 2)
  let shotLiveQubits : ℕ :=
    n * K + 4 * kk + (auxQubits + 1) +
      Nat.clog 2 M + counterBits (2 * j_t.val + 1) +
      Nat.clog 2 (2 * M) +
      (Nat.clog 2 (m_slot + 2) + 1 + counterBits m_slot)
  CostedBatchProtocol.singleStep le_rfl
    (singleCopyPOVM (prodClassicalPOVM Λ_comp cell_comp))
    shotGates shotOracles shotBitOps postShotBitOps shotLiveQubits
    (fun p q' => (S.decode step_k.val p.1 q', p.2 q'))

lemma compiledHashedShotCosted_copies_le {n M k_q X K : ℕ} {A_QEQ : Type}
    [Fintype A_QEQ] [DecidableEq A_QEQ] [Zero A_QEQ] [NeZero M]
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (perCallGates perCallOracles auxQubits : ℕ)
    (QEQ R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD_ge : ∀ i, R' i ^ 2 ≤ D' i)
    (U_QEQ : Fin M → Matrix (A_QEQ × (Fin K → QubitVec n)) (A_QEQ × (Fin K → QubitVec n)) ℂ)
    (hU_QEQ_u : ∀ i, U_QEQ i ∈ Matrix.unitaryGroup (A_QEQ × (Fin K → QubitVec n)) ℂ)
    (hU_QEQ_zb : ∀ i, zeroBlock (U_QEQ i) = (QEQ i).mat)
    (step_k : Fin ((mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).g *
      (mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).s + 1))
    (yp : Fin step_k.val → Fin M → ℝ)
    (τ : (compiledHashedShotCosted hM hkq hX j_t ξ_stage hξ hξ1 perCallGates perCallOracles auxQubits
      QEQ R' D' hD_ge U_QEQ hU_QEQ_u hU_QEQ_zb step_k yp).Transcript) :
    CostedBatchProtocol.transcriptCopies τ ≤ 1 := by
  rcases τ with ⟨_, ⟨⟩⟩
  exact le_rfl

lemma compiledHashedShotCosted_peakQubits_eq {n M k_q X K : ℕ} {A_QEQ : Type}
    [Fintype A_QEQ] [DecidableEq A_QEQ] [Zero A_QEQ] [NeZero M]
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (perCallGates perCallOracles auxQubits : ℕ)
    (QEQ R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD_ge : ∀ i, R' i ^ 2 ≤ D' i)
    (U_QEQ : Fin M → Matrix (A_QEQ × (Fin K → QubitVec n)) (A_QEQ × (Fin K → QubitVec n)) ℂ)
    (hU_QEQ_u : ∀ i, U_QEQ i ∈ Matrix.unitaryGroup (A_QEQ × (Fin K → QubitVec n)) ℂ)
    (hU_QEQ_zb : ∀ i, zeroBlock (U_QEQ i) = (QEQ i).mat)
    (step_k : Fin ((mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).g *
      (mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).s + 1))
    (yp : Fin step_k.val → Fin M → ℝ)
    (τ : (compiledHashedShotCosted hM hkq hX j_t ξ_stage hξ hξ1 perCallGates perCallOracles auxQubits
      QEQ R' D' hD_ge U_QEQ hU_QEQ_u hU_QEQ_zb step_k yp).Transcript) :
    let q : ℕ := 2 ^ k_q
    let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
    let kk := hashedStepBins n K M q X W step_k.val
    let m_slot := hashedMSlot n K M q X W ξ_stage
    CostedBatchProtocol.transcriptPeakQubits τ =
      n * K + 4 * kk + (auxQubits + 1) +
        Nat.clog 2 M + counterBits (2 * j_t.val + 1) +
        Nat.clog 2 (2 * M) +
        (Nat.clog 2 (m_slot + 2) + 1 + counterBits m_slot) := by
  rcases τ with ⟨_, ⟨⟩⟩
  exact max_self _

lemma compiledHashedShotCosted_work_eq {n M k_q X K : ℕ} {A_QEQ : Type}
    [Fintype A_QEQ] [DecidableEq A_QEQ] [Zero A_QEQ] [NeZero M]
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (perCallGates perCallOracles auxQubits : ℕ)
    (QEQ R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD_ge : ∀ i, R' i ^ 2 ≤ D' i)
    (U_QEQ : Fin M → Matrix (A_QEQ × (Fin K → QubitVec n)) (A_QEQ × (Fin K → QubitVec n)) ℂ)
    (hU_QEQ_u : ∀ i, U_QEQ i ∈ Matrix.unitaryGroup (A_QEQ × (Fin K → QubitVec n)) ℂ)
    (hU_QEQ_zb : ∀ i, zeroBlock (U_QEQ i) = (QEQ i).mat)
    (step_k : Fin ((mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).g *
      (mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).s + 1))
    (yp : Fin step_k.val → Fin M → ℝ)
    (τ : (compiledHashedShotCosted hM hkq hX j_t ξ_stage hξ hξ1 perCallGates perCallOracles auxQubits
      QEQ R' D' hD_ge U_QEQ hU_QEQ_u hU_QEQ_zb step_k yp).Transcript) :
    let q : ℕ := 2 ^ k_q
    let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
    let hp := mkHashedParams n K M q X W
    let r_slot := hashedRSlot M q X
    let m_slot := hashedMSlot n K M q X W ξ_stage
    let p_coin := hashedPCoin n K M q X W ξ_stage
    let p_cell := hashedPCell n K M q X W ξ_stage
    let Lk := hashedStepSlots n K M q X W step_k.val
    let kk := hashedStepBins n K M q X W step_k.val
    let callsPerSlot : ℕ := 3 * r_slot * (m_slot + 1) * (2 * M) * (2 * j_t.val + 1) * M
    CostedBatchProtocol.transcriptWork τ =
      Lk * (8 * kk + callsPerSlot * (perCallGates + 1) +
        3 * r_slot * (m_slot + 1) *
          (2 * M * (Nat.clog 2 (4 * kk) + Nat.clog 2 M + counterBits (2 * j_t.val + 1) + 4) +
            Nat.clog 2 (m_slot + 2) + 4)) +
      Lk * callsPerSlot * perCallOracles +
      (M * (hp.g * hp.s + 1) * (p_coin + 1) +
        Lk * M * (Nat.clog 2 (4 * kk) + p_coin + p_cell + 4) +
        Lk * M * (p_coin + 2)) := by
  rcases τ with ⟨_, ⟨⟩⟩
  rfl

lemma compiledHashedShotCosted_tvLe {n M k_q X K : ℕ} {A_QEQ : Type}
    [Fintype A_QEQ] [DecidableEq A_QEQ] [Zero A_QEQ] [NeZero M]
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (perCallGates perCallOracles auxQubits : ℕ)
    (QEQ R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hR_eq : ∀ i, R' i = (1 / 2 : ℝ) • QEQ i)
    (hD_eq : ∀ i, D' i = (1 / 4 : ℝ) • QEQ i)
    (hD_ge : ∀ i, R' i ^ 2 ≤ D' i)
    (U_QEQ : Fin M → Matrix (A_QEQ × (Fin K → QubitVec n)) (A_QEQ × (Fin K → QubitVec n)) ℂ)
    (hU_QEQ_u : ∀ i, U_QEQ i ∈ Matrix.unitaryGroup (A_QEQ × (Fin K → QubitVec n)) ℂ)
    (hU_QEQ_zb : ∀ i, zeroBlock (U_QEQ i) = (QEQ i).mat)
    (step_k : Fin ((mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).g *
      (mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).s + 1))
    (yp : Fin step_k.val → Fin M → ℝ)
    (hyp : ∀ j i, |yp j i| ≤ (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * ((2 ^ k_q : ℕ) : ℝ) * (X : ℝ) ^ 3)
    (ω : MState (Fin K → QubitVec n)) :
    let q : ℕ := 2 ^ k_q
    let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
    let hp := mkHashedParams n K M q X W
    let S := hashedFeedbackSpec (W := W) hM
      (by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; omega) hX R' D' hD_ge
    let B_total : ℕ := hashedBTotal n K M q X W
    tvDist ((compiledHashedShotCosted hM hkq hX j_t ξ_stage hξ hξ1 perCallGates perCallOracles auxQubits
        QEQ R' D' hD_ge U_QEQ hU_QEQ_u hU_QEQ_zb step_k yp).protocolLaw ω)
      ((S.oneShotProto step_k yp).protocolLaw ω) ≤ ξ_stage / (B_total : ℝ) := by
  intro q W hp S B_total
  have hq2 : 2 ≤ q := by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; dsimp only [q]; omega
  have hM_pos : 0 < M := by omega
  let _ : NeZero (2 * M) := ⟨by omega⟩
  let α_ub : ℝ := (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4
  let r_slot : ℕ := hashedRSlot M q X
  let ξ_slot : ℝ := hashedXiSlot n K M q X W ξ_stage
  let m_slot : ℕ := hashedMSlot n K M q X W ξ_stage
  let p_coin : ℕ := hashedPCoin n K M q X W ξ_stage
  let p_cell : ℕ := hashedPCell n K M q X W ξ_stage
  let Y_max : ℝ := (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3
  let uk := hashedStepU n K M q X W step_k
  let Lk := hashedStepSlots n K M q X W step_k.val
  let kk := hashedStepBins n K M q X W step_k.val
  have hkk : 1 ≤ kk := hashedStepBins_pos n K M q X W step_k.val
  let lam : ℝ := 2 * uk / Real.sqrt (Lk : ℝ)
  have huk_pos : 0 < uk := S.hu_pos step_k
  have hLk_pos : 0 < (Lk : ℝ) := by exact_mod_cast hashedStepSlots_pos n K M q X W step_k.val
  have hlam_pos : 0 < lam := div_pos (mul_pos (by norm_num) huk_pos) (Real.sqrt_pos.mpr hLk_pos)
  let yp_clamp : Fin step_k.val → Fin M → ℝ := fun j i => max (-Y_max) (min Y_max (yp j i))
  have hclamp_eq : yp_clamp = yp := by
    funext j i
    have hbd := abs_le.mp (hyp j i)
    dsimp only [yp_clamp]
    rw [min_eq_right hbd.2, max_eq_right hbd.1]
  let y_ext : Fin (hp.g * hp.s + 1) → Fin M → ℝ :=
    fun j i => if hj : j.val < step_k.val then yp_clamp ⟨j.val, hj⟩ i else 0
  let cHat : Fin M → ℝ := WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext step_k
  let w : Fin M → ℝ := fun i => if step_k.val = 0 then 0 else 64 * uk ^ 2 * (cHat i - 1 / 4)
  let α_slot : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + lam)
  let U_slot : (Fin M → Fin (4 * kk)) → QubitVec M →
      Matrix ((Fin (2 * M) × A_QEQ) × (QubitVec (4 * kk) × (Fin K → QubitVec n)))
             ((Fin (2 * M) × A_QEQ) × (QubitVec (4 * kk) × (Fin K → QubitVec n))) ℂ := fun b g =>
    (hashedSlotBlockEnc hM_pos w hlam_pos b g QEQ U_QEQ hU_QEQ_u hU_QEQ_zb).choose
  have hU_slot_be : ∀ b g, IsBlockEncoding (U_slot b g) (hashedSlotShiftedHam w lam b g QEQ).mat α_slot 0 :=
    fun b g => (hashedSlotBlockEnc hM_pos w hlam_pos b g QEQ U_QEQ hU_QEQ_u hU_QEQ_zb).choose_spec
  have hα_pos : 0 < α_slot := by
    dsimp only [α_slot]
    have hsum_pos : 0 < ∑ i : Fin M, (|w i| + lam) :=
      Finset.sum_pos (fun i _ => lt_of_lt_of_le hlam_pos (le_add_of_nonneg_left (abs_nonneg _)))
        ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
    linarith
  have hyp_clamp : ∀ j i, |yp_clamp j i| ≤ Y_max := by rw [hclamp_eq]; exact hyp
  have hα_le : α_slot ≤ α_ub := hashedAlphaSlot_le (n := n) (K := K) (W := W) hM hq2 hX step_k yp_clamp hyp_clamp
  have hparams := hashedSimParams_bounds (n := n) (K := K) (W := W) hM hkq hX hξ hξ1
  have hsim : ∀ b g,
      cleanSimUnitary (U_slot b g) α_slot r_slot m_slot ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ {ref : Type} [Fintype ref] [DecidableEq ref]
        (ψ : EuclideanSpace ℂ ((QubitVec (4 * kk) × (Fin K → QubitVec n)) × ref)), ‖ψ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (cleanSimUnitary (U_slot b g) α_slot r_slot m_slot))
            (embedClean ψ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam w lam b g QEQ) 1)) ψ)‖ ≤ ξ_slot :=
    fun b g => by
      have hzb : zeroBlock (U_slot b g) = (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat := by
        have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp (hU_slot_be b g).2)
        have hmul := congrArg (fun X => ((α_slot⁻¹ : ℝ) : ℂ) • X) h0
        simp only [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hα_pos.ne', Complex.ofReal_one, one_smul] at hmul
        rw [HermitianMat.mat_smul]
        exact hmul.symm
      have hcs := clean_sim_general_anc_of_ge (U_slot b g) (hU_slot_be b g).1
        (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ) hzb α_slot
        hparams.1.1 hparams.1.2 (le_max_left _ _)
        (by
          rw [abs_of_pos hα_pos]
          have h1 : 2 * α_slot ≤ 2 * α_ub := by linarith
          exact h1.trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈2 * α_ub⌉₊)))
        (Nat.le_ceil _)
      refine ⟨hcs.1, fun {ref} _ _ ψ hψ => ?_⟩
      have hev : unitaryEvol (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ) α_slot =
          unitaryEvol (hashedSlotShiftedHam w lam b g QEQ) 1 := by
        rw [unitaryEvol_smul_eq, inv_mul_cancel₀ hα_pos.ne']
      rw [← hev]
      exact hcs.2 ψ hψ
  let V_slot := fun b g => cleanSimUnitary (U_slot b g) α_slot r_slot m_slot
  let Λ_comp : POVM (S.RawOut step_k.val) (Fin K → QubitVec n) :=
    compMultiSlotPOVM (L := Lk) hkk p_coin V_slot (fun b g => (hsim b g).1)
  let cell_comp : ProbDistribution (S.CellType step_k.val) :=
    probProdPi (fun q' : Fin (S.S_shot step_k.val) =>
      roundUnifFinDist (S.M_shot step_k.val q') (S.hM_shot step_k.val q') p_cell)
  let _ : Nonempty (S.RawOut step_k.val × S.CellType step_k.val) :=
    ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩
  rw [oneShotProto_protocolLaw_eq_probMap S step_k yp ω]
  have hcomp_law : (compiledHashedShotCosted hM hkq hX j_t ξ_stage hξ hξ1 perCallGates perCallOracles auxQubits
        QEQ R' D' hD_ge U_QEQ hU_QEQ_u hU_QEQ_zb step_k yp).protocolLaw ω =
      probMap (fun p : S.RawOut step_k.val × S.CellType step_k.val => fun q' => (S.decode step_k.val p.1 q', p.2 q'))
        ((prodClassicalPOVM Λ_comp cell_comp).measure ω) := by
    unfold compiledHashedShotCosted
    exact singleStep_singleCopyPOVM_protocolLaw _ _ _ _ _ _ _ _
  rw [hcomp_law]
  refine (tvDist_pushforward_le _ _ _).trans ?_
  refine (tvDist_prodClassicalPOVM_le _ _ _ _ ω).trans ?_
  -- (A) Quantum multi-slot POVM TV bound
  let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i => mkQuantumTestOfRD (R' i) (D' i) (hD_ge i)
  let F_k : HermitianMat (Fin K → QubitVec n) ℂ :=
    if step_k.val = 0 then 0 else WUP.FeedbackInfo.feedbackFieldOp tests uk (1 / 2) cHat
  let c_glob : ℝ := if step_k.val = 0 then 0 else -32 * uk ^ 2 * ∑ i : Fin M, (cHat i) ^ 2
  have hH_eq : ∀ (b : Fin M → Fin (4 * kk)) (g : QubitVec M),
      hashedSlotHam F_k R' lam b g = hashedSlotShiftedHam w lam b g QEQ + c_glob • 1 := by
    intro b g
    have htests_R : ∀ i, (tests i).R = (1 / 2 : ℝ) • QEQ i := fun i =>
      (mkQuantumTestOfRD_R_D (R' i) (D' i) (hD_ge i)).1.trans (hR_eq i)
    have htests_D : ∀ i, (tests i).D = (1 / 4 : ℝ) • QEQ i := fun i =>
      (mkQuantumTestOfRD_R_D (R' i) (D' i) (hD_ge i)).2.trans (hD_eq i)
    have hmatch := hashedSlotHam_of_filteredEffects_eq QEQ tests htests_R htests_D uk lam b g
      (decide (step_k.val = 0)) cHat
    have hR_id : (fun i => (tests i).R) = R' := funext fun i => (mkQuantumTestOfRD_R_D _ _ _).1
    rw [hR_id] at hmatch
    by_cases hk0 : step_k.val = 0
    · simpa [F_k, w, c_glob, hk0] using hmatch
    · simpa [F_k, w, c_glob, hk0] using hmatch
  have hshotPOVM_eq : S.shotPOVM step_k yp = multiSlotPOVM F_k R' lam hkk Lk := by
    have hF : F_k =
        if step_k.val = 0 then 0
        else
          let y_ext' : Fin (hp.g * hp.s + 1) → Fin M → ℝ :=
            fun j i => if hj : j.val < step_k.val then yp ⟨j.val, hj⟩ i else 0
          WUP.FeedbackInfo.feedbackFieldOp tests uk (1 / 2)
            (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext' step_k) := by
      have hy : y_ext = fun j i => if hj : j.val < step_k.val then yp ⟨j.val, hj⟩ i else 0 := by
        funext j i; dsimp only [y_ext]; rw [hclamp_eq]
      dsimp only [F_k, cHat]
      split_ifs with h0
      · rfl
      · congr 1
        exact congrFun (congrArg (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2))) hy) step_k
    rw [hF]
    rfl
  have hQ_tv : tvDist (Λ_comp.measure ω) ((S.shotPOVM step_k yp).measure ω) ≤
      (Lk : ℝ) * ξ_slot + 2 * (M : ℝ) * (Lk : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) := by
    rw [hshotPOVM_eq]
    exact compMultiSlotPOVM_tvDist_le F_k R' lam c_glob hkk p_coin
      (fun b g => hashedSlotShiftedHam w lam b g QEQ) hH_eq
      V_slot (fun b g => (hsim b g).1) (fun b g {ref} _ _ χ hχ => (hsim b g).2 χ hχ) ω
  -- (B) Classical cell rounding TV bound
  have hcell_id : S.cellDist step_k.val =
      probProdPi (fun q' : Fin (S.S_shot step_k.val) =>
        unifFinDist (S.M_shot step_k.val q') (S.hM_shot step_k.val q')) := by
    ext c; rw [probProdPi_apply]; rfl
  have hC_tv : tvDist cell_comp (S.cellDist step_k.val) ≤
      (M : ℝ) * (Lk : ℝ) * ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) * (2 : ℝ) ^ (-(p_cell : ℝ)) := by
    rw [hcell_id]
    refine (tvDist_probProdPi_fin_le _ _).trans ?_
    have hterm : ∀ q' : Fin (S.S_shot step_k.val),
        tvDist (roundUnifFinDist (S.M_shot step_k.val q') (S.hM_shot step_k.val q') p_cell)
          (unifFinDist (S.M_shot step_k.val q') (S.hM_shot step_k.val q')) ≤
        ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) * (2 : ℝ) ^ (-(p_cell : ℝ)) := fun q' => by
      refine (roundUnifFinDist_tvDist_le _ _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hM_le := hashedMCell_le (n := n) (K := K) hM hq2 hX j_t step_k
      dsimp only at hM_le
      change ((max 1 ⌈Real.sqrt ((M : ℝ) * (hashedStepSlots n K M q X W step_k.val : ℝ) /
        ((hashedStepU_nat n K M q X W step_k.val) ^ 2 * W))⌉₊ : ℕ) : ℝ) ≤ _
      rw [Nat.cast_max, Nat.cast_one]
      exact hM_le
    refine (Finset.sum_le_sum fun q' _ => hterm q').trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hSshot : (S.S_shot step_k.val : ℝ) = (M : ℝ) * (Lk : ℝ) := by
      change ((∑ _i : Fin M, Lk : ℕ) : ℝ) = (M : ℝ) * (Lk : ℝ)
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hSshot]; ring
  -- (C) Combine the 3 thirds: ≤ ξ_stage / (3 B_total) + ξ_stage / (3 B_total) + ξ_stage / (3 B_total)
  have hW0 : 0 ≤ W := by dsimp only [W]; positivity
  have hWM : W ≤ (M : ℝ) := div_le_self (Nat.cast_nonneg M) (by exact_mod_cast (show 1 ≤ j_t.val + 1 by omega))
  have hLk_le : (Lk : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) * (M : ℝ) :=
    hashedStepSlots_le (n := n) (K := K) (W := W) hM hq2 hX hW0 hWM step_k.val
  have hBt_pos : (0 : ℝ) < (B_total : ℝ) := by
    exact_mod_cast (hashedTotalShots_bounds (n := n) (K := K) (W := W) hM hq2 hX).1
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h1 : (Lk : ℝ) * ξ_slot ≤ ξ_stage / (3 * (B_total : ℝ)) := by
    calc (Lk : ℝ) * ξ_slot ≤ ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) * ξ_slot :=
          mul_le_mul_of_nonneg_right hLk_le hparams.1.1.le
      _ = ξ_stage / (3 * (B_total : ℝ)) := by
          dsimp only [ξ_slot, hashedXiSlot, B_total]
          have hBt_ne : (hashedBTotal n K M q X W : ℝ) ≠ 0 := hBt_pos.ne'
          have h56 : (2 : ℝ) ^ (56 : ℕ) ≠ 0 := by positivity
          generalize (2 : ℝ) ^ (56 : ℕ) = c56 at h56 ⊢
          field_simp [hBt_ne, hM_posR.ne', h56]
  have h2 : 2 * (M : ℝ) * (Lk : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) ≤ ξ_stage / (3 * (B_total : ℝ)) := by
    calc 2 * (M : ℝ) * (Lk : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ))
        ≤ 2 * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
            (ξ_stage / (6 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)))) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hLk_le (by positivity)) hparams.2.2.2.2.2.2.2.1
            (by positivity) (by positivity)
      _ = ξ_stage / (3 * (B_total : ℝ)) := by
          have h56 : (2 : ℝ) ^ (56 : ℕ) ≠ 0 := by positivity
          generalize (2 : ℝ) ^ (56 : ℕ) = c56 at h56 ⊢
          field_simp [hBt_pos.ne', hM_posR.ne', h56]; ring
  have h3 : (M : ℝ) * (Lk : ℝ) * ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) *
        (2 : ℝ) ^ (-(p_cell : ℝ)) ≤ ξ_stage / (3 * (B_total : ℝ)) := by
    have hX_posR : (0 : ℝ) < (X : ℝ) := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); exact_mod_cast (show 0 < X by omega)
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    calc (M : ℝ) * (Lk : ℝ) * ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) * (2 : ℝ) ^ (-(p_cell : ℝ))
        ≤ (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) * ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) *
            (ξ_stage / (3 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
              ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4))) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLk_le (by positivity)) (by positivity))
            hparams.2.2.2.2.2.2.2.2 (by positivity) (by positivity)
      _ = ξ_stage / (3 * (B_total : ℝ)) := by
          have h56 : (2 : ℝ) ^ (56 : ℕ) ≠ 0 := by positivity
          have h51 : (2 : ℝ) ^ (51 : ℕ) ≠ 0 := by positivity
          generalize (2 : ℝ) ^ (56 : ℕ) = c56 at h56 ⊢
          generalize (2 : ℝ) ^ (51 : ℕ) = c51 at h51 ⊢
          field_simp [hBt_pos.ne', hM_posR.ne', hX_posR.ne', hq_posR.ne', h56, h51]
  have hsum3 : ξ_stage / (3 * (B_total : ℝ)) + ξ_stage / (3 * (B_total : ℝ)) +
      ξ_stage / (3 * (B_total : ℝ)) = ξ_stage / (B_total : ℝ) := by field_simp [hBt_pos.ne']; ring
  linarith only [hQ_tv, hC_tv, h1, h2, h3, hsum3]

/-- Full compiled CountSketch hashed feedback protocol for a fixed pilot survival time `j_t : Fin X`
    and target TV error `0 < ξ_stage < 1`, outputting updated `PeelingSigns M`. -/
def compiledHashedFeedbackCosted {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (perCallGates perCallOracles auxQubits : ℕ) :
    CostedBatchProtocol (Fin K → QubitVec n) (PeelingSigns M) 1 :=
  let q : ℕ := 2 ^ k_q
  have hq2 : 2 ≤ q := by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; dsimp only [q]; omega
  let _ : NeZero M := ⟨by omega⟩
  let acc := stageAccTable z p_mid Δ k σ
  have hacc : ∀ i y, acc i y ≤ 2 ^ 0 := stageAccTable_le_one z p_mid Δ k σ
  let E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
    fun i => compiledEffect (b := 0) V hV acc i
  have hE0 : ∀ i, 0 ≤ E i := fun i => (compiledEffect_bounds V hV acc hacc i).1
  have hE1 : ∀ i, E i ≤ 1 := fun i => (compiledEffect_bounds V hV acc hacc i).2
  let P : HermitianMat (Fin K → QubitVec n) ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
  let Q : HermitianMat (Fin K → QubitVec n) ℂ := hermPow (1 - P) j_t.val
  let QEQ : Fin M → HermitianMat (Fin K → QubitVec n) ℂ := fun i => conjHerm Q (E i)
  let R' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ := fun i => filteredEffect Q (E i)
  let D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ := fun i => (1 / 2 : ℝ) • R' i
  let U_E := effectBlockEnc V acc true
  let U_Ec := effectBlockEnc V acc false
  have hUE : ∀ i, U_E i ∈ Matrix.unitaryGroup _ ℂ := fun i => effectBlockEnc_unitary V hV acc true i
  have hUEc : ∀ i, U_Ec i ∈ Matrix.unitaryGroup _ ℂ := fun i => effectBlockEnc_unitary V hV acc false i
  have hUE_zb : ∀ i, zeroBlock (U_E i) = (E i).mat := fun i => effectBlockEnc_true_zeroBlock V hV acc hacc i
  have hUEc_zb : ∀ i, zeroBlock (U_Ec i) = (1 - E i).mat := fun i => effectBlockEnc_false_zeroBlock V hV acc hacc i
  have hD_ge : ∀ i, R' i ^ 2 ≤ D' i :=
    (filteredEffect_bounds_of_blockEnc (t := j_t.val) hM E hE0 hE1 U_E U_Ec hUE hUEc hUE_zb hUEc_zb).2
  let hQEQ_enc := filteredEffectBlockEnc (t := j_t.val) hM E U_E U_Ec hUE hUEc hUE_zb hUEc_zb
  let U_QEQ := hQEQ_enc.choose_spec.choose_spec.choose
  have hU_QEQ_be : ∀ i, IsBlockEncoding (U_QEQ i) (QEQ i).mat 1 0 :=
    hQEQ_enc.choose_spec.choose_spec.choose_spec.2.2
  have hU_QEQ_u : ∀ i, U_QEQ i ∈ Matrix.unitaryGroup _ ℂ := fun i => (hU_QEQ_be i).1
  have hU_QEQ_zb : ∀ i, zeroBlock (U_QEQ i) = (QEQ i).mat := fun i => by
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp (hU_QEQ_be i).2)
    simpa [Complex.ofReal_one, one_smul] using h0.symm
  let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
  let hp := mkHashedParams n K M q X W
  let u_star := hashedUStar n K M q X W
  let S := hashedFeedbackSpec (W := W) hM hq2 hX R' D' hD_ge
  let B_total : ℕ := hashedBTotal n K M q X W
  let p_cell : ℕ := hashedPCell n K M q X W ξ_stage
  let defaultShot : ∀ step_k : Fin (hp.g * hp.s + 1), S.ShotVal step_k.val :=
    fun step_k q' => (false, ⟨0, S.hM_shot step_k.val q'⟩)
  let compShot := fun step_k yp =>
    compiledHashedShotCosted hM hkq hX j_t ξ_stage hξ hξ1 perCallGates perCallOracles auxQubits
      QEQ R' D' hD_ge U_QEQ hU_QEQ_u hU_QEQ_zb step_k yp
  let postHHatBitOps : ℕ := B_total * M * (2 ^ 56 * M) * (p_cell + 2)
  let postPeelBitOps : ℕ := M * (p_cell + 2)
  CostedBatchProtocol.costedMap (nextPeelingSigns σ) postPeelBitOps 0
    (compiledFeedbackEstCosted S u_star (fun _ _ _ => false) defaultShot compShot postHHatBitOps)

theorem compiledHashedFeedbackCosted_copies_real_le {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
      ξ_stage hξ hξ1 perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
      hashedFeedbackRateSpec_of_feedbackInfo.C_hash * ((2 ^ k_q : ℕ) : ℝ) ^ 2 *
        ((Nat.clog 2 (X ^ 2) : ℝ) + 1) ^ 3 := by
  unfold compiledHashedFeedbackCosted at τ
  let _ : NeZero M := ⟨by omega⟩
  have hq2 : 2 ≤ 2 ^ k_q := by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; omega
  have hnat : CostedBatchProtocol.transcriptCopies τ ≤
      ((mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).g + 1) *
      (mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).s *
      (mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).B := by
    refine CostedBatchProtocol.costedMap_transcriptCopies_le _ _ 0 _ (fun τ' => ?_) τ
    exact compiledFeedbackEstCosted_copies_le _ _ _ _ _ _
      (fun step_k yp t => compiledHashedShotCosted_copies_le hM hkq hX j_t ξ_stage hξ hξ1
        perCallGates perCallOracles auxQubits _ _ _ _ _ _ _ step_k yp t) τ'
  have hR : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
      ((((mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).g + 1) *
        (mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).s *
        (mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).B : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact hR.trans (hashedTotalShots_bounds (n := n) (K := K) (W := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) hM hq2 hX).2.1

theorem compiledHashedFeedbackCosted_tvLe {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (perCallGates perCallOracles auxQubits : ℕ)
    (ω : MState (Fin K → QubitVec n)) :
    let q : ℕ := 2 ^ k_q
    have hq2 : 2 ≤ q := by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; dsimp only [q]; omega
    let E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
      fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let P : HermitianMat (Fin K → QubitVec n) ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    let R' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
      fun i => filteredEffect (hermPow (1 - P) j_t.val) (E i)
    let D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ := fun i => (1 / 2 : ℝ) • R' i
    let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
    ∀ (hD_ge : ∀ i, R' i ^ 2 ≤ D' i),
      let S := hashedFeedbackSpec (W := W) hM hq2 hX R' D' hD_ge
      tvDist ((compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
          ξ_stage hξ hξ1 perCallGates perCallOracles auxQubits).protocolLaw ω)
        ((protoMapOut (nextPeelingSigns σ) (S.estProto (hashedUStar n K M q X W))).protocolLaw ω) ≤
        ξ_stage := by
  intro q hq2 E P R' D' W hD_ge S
  let _ : NeZero M := ⟨by omega⟩
  let acc := stageAccTable z p_mid Δ k σ
  have hacc : ∀ i y, acc i y ≤ 2 ^ 0 := stageAccTable_le_one z p_mid Δ k σ
  let Q : HermitianMat (Fin K → QubitVec n) ℂ := hermPow (1 - P) j_t.val
  let QEQ : Fin M → HermitianMat (Fin K → QubitVec n) ℂ := fun i => conjHerm Q (E i)
  let U_E := effectBlockEnc V acc true
  let U_Ec := effectBlockEnc V acc false
  have hUE : ∀ i, U_E i ∈ Matrix.unitaryGroup _ ℂ := fun i => effectBlockEnc_unitary V hV acc true i
  have hUEc : ∀ i, U_Ec i ∈ Matrix.unitaryGroup _ ℂ := fun i => effectBlockEnc_unitary V hV acc false i
  have hUE_zb : ∀ i, zeroBlock (U_E i) = (E i).mat := fun i => effectBlockEnc_true_zeroBlock V hV acc hacc i
  have hUEc_zb : ∀ i, zeroBlock (U_Ec i) = (1 - E i).mat := fun i => effectBlockEnc_false_zeroBlock V hV acc hacc i
  let hQEQ_enc := filteredEffectBlockEnc (t := j_t.val) hM E U_E U_Ec hUE hUEc hUE_zb hUEc_zb
  let U_QEQ := hQEQ_enc.choose_spec.choose_spec.choose
  have hU_QEQ_be : ∀ i, IsBlockEncoding (U_QEQ i) (QEQ i).mat 1 0 :=
    hQEQ_enc.choose_spec.choose_spec.choose_spec.2.2
  have hU_QEQ_u : ∀ i, U_QEQ i ∈ Matrix.unitaryGroup _ ℂ := fun i => (hU_QEQ_be i).1
  have hU_QEQ_zb : ∀ i, zeroBlock (U_QEQ i) = (QEQ i).mat := fun i => by
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp (hU_QEQ_be i).2)
    simpa [Complex.ofReal_one, one_smul] using h0.symm
  let hp := mkHashedParams n K M q X W
  let B_total : ℕ := hashedBTotal n K M q X W
  have hBt_pos : (0 : ℝ) < (B_total : ℝ) := by
    exact_mod_cast (hashedTotalShots_bounds (n := n) (K := K) (W := W) hM hq2 hX).1
  have hW0 : 0 ≤ W := by dsimp only [W]; positivity
  have hWM : W ≤ (M : ℝ) := div_le_self (Nat.cast_nonneg M) (by exact_mod_cast (show 1 ≤ j_t.val + 1 by omega))
  unfold compiledHashedFeedbackCosted
  have hmain := compiledFeedbackEstCosted_map_tvLe S (hashedUStar n K M q X W)
    (fun _ _ _ => false) (fun _ _ _ _ h => absurd h (by decide))
    (fun step_k q' => (false, ⟨0, S.hM_shot step_k.val q'⟩))
    (fun step_k yp => compiledHashedShotCosted hM hkq hX j_t ξ_stage hξ hξ1
      perCallGates perCallOracles auxQubits QEQ R' D' hD_ge U_QEQ hU_QEQ_u hU_QEQ_zb step_k yp)
    (B_total * M * (2 ^ 56 * M) * (hashedPCell n K M q X W ξ_stage + 2))
    (nextPeelingSigns σ)
    (M * (hashedPCell n K M q X W ξ_stage + 2))
    (fun _ => ξ_stage / (B_total : ℝ))
    (fun _ => div_nonneg hξ.le hBt_pos.le)
    (fun step_k h ω' _ => by
      refine compiledHashedShotCosted_tvLe hM hkq hX j_t ξ_stage hξ hξ1
        perCallGates perCallOracles auxQubits QEQ R' D'
        (fun i => by apply Subtype.ext; rfl)
        (fun i => by
          dsimp only [D', R']; rw [show filteredEffect Q (E i) =
            (1 / 2 : ℝ) • QEQ i from by apply Subtype.ext; rfl,
            smul_smul]; norm_num)
        hD_ge U_QEQ hU_QEQ_u hU_QEQ_zb step_k (S.yPastOfPrefix (Nat.le_of_lt step_k.isLt) h)
        (fun j i => hashedStepReadout_abs_le (n := n) (K := K) (W := W) hM hq2 hX hW0 hWM R' D' hD_ge
          ⟨j.val, lt_trans j.isLt step_k.isLt⟩ _ i) ω')
    ω
  refine hmain.trans_eq ?_
  have hab0 : ∀ {β : Type} [Fintype β] (μ : ProbDistribution β)
      (inst : DecidablePred (fun _ : β => false = true)),
      @probEvent β _ μ (fun _ => false = true) inst = 0 := fun _ _ => by
    unfold probEvent; simp
  rw [hab0, zero_add, ← Finset.sum_mul]
  have hsumB : (∑ step_k : Fin (hp.g * WUP.InfoGain.rotStep hp.r (1 / 2) + 1), (S.B_nat step_k.val : ℝ)) = (B_total : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (S.B_nat k : ℝ))]
    exact_mod_cast hashed_sum_B_nat_eq (n := n) (K := K) (W := W) hM hq2 hX R' D' hD_ge
  rw [hsumB]
  field_simp [hBt_pos.ne']

theorem compiledHashedFeedbackCosted_peakQubits_le {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
      ξ_stage hξ hξ1 perCallGates perCallOracles auxQubits).Transcript) :
    let g_X : ℕ := Nat.clog 2 (X ^ 2)
    let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K + Nat.ceil (Real.logb 2
      (hashedFeedbackRateSpec_of_feedbackInfo.C_star * ((2 ^ k_q : ℕ) : ℝ) * ((g_X : ℝ) + 1))))
    (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
      ((n * K : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + (auxQubits : ℝ) +
        64 * (paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage)) + 1) := by
  intro g_X k_bins_ub
  let q : ℕ := 2 ^ k_q
  let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
  let m_slot : ℕ := hashedMSlot n K M q X W ξ_stage
  let Q_max : ℕ :=
    n * K + (8 * k_bins_ub + 8 * g_X) + (auxQubits + 1) +
      Nat.clog 2 M + counterBits (2 * j_t.val + 1) +
      Nat.clog 2 (2 * M) + (Nat.clog 2 (m_slot + 2) + 1 + counterBits m_slot)
  have hQ_nat : CostedBatchProtocol.transcriptPeakQubits τ ≤ Q_max := by
    unfold compiledHashedFeedbackCosted at τ
    refine (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _ (fun τ' => ?_) τ).trans
      (max_le le_rfl (Nat.zero_le _))
    unfold compiledFeedbackEstCosted at τ'
    refine (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _ (fun τ'' => ?_) τ').trans
      (max_le le_rfl (Nat.zero_le _))
    refine compiledFeedbackPrefixCosted_peakQubits_le _ _ _ _ Q_max (fun step_k yp t => ?_) _ le_rfl τ''
    let _ : NeZero M := ⟨by omega⟩
    rw [compiledHashedShotCosted_peakQubits_eq hM hkq hX j_t ξ_stage hξ hξ1
      perCallGates perCallOracles auxQubits _ _ _ _ _ _ _ step_k yp t]
    have h4R := hashedStepBins_four_le_ub (W := W) hn hK hM hkq hX step_k.val
    dsimp only at h4R
    have h4N : 4 * hashedStepBins n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)) step_k.val ≤
        8 * k_bins_ub + 8 * g_X :=
      Nat.cast_le (α := ℝ).mp (by push_cast; exact h4R)
    dsimp only [Q_max, m_slot, q, W]
    omega
  have hQ_R : (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hQ_nat
  refine hQ_R.trans ?_
  set L_stage : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
  have hL := stageLog_bounds hM hkq hX hξ hξ1
  obtain ⟨_, _, _, hclog_m, hcnt_m, _, _, _, _⟩ :=
    hashedSimParams_bounds (n := n) (K := K) (W := W) hM hkq hX hξ hξ1
  have hL13 : 13 ≤ L_stage := hL.1
  have hLM : Real.logb 2 (M : ℝ) ≤ L_stage := hL.2.2.1
  have hLX : Real.logb 2 (X : ℝ) ≤ L_stage := hL.2.2.2.1
  have hgX : (g_X : ℝ) ≤ 2 * L_stage + 1 := hL.2.2.2.2.2.2
  have hclogM : (Nat.clog 2 M : ℝ) ≤ L_stage + 1 := (clog_two_lt_logb_add_one hM).trans (by linarith)
  have hclog2M : (Nat.clog 2 (2 * M) : ℝ) ≤ L_stage + 2 := by
    have h1 := clog_two_lt_logb_add_one (show 1 ≤ 2 * M by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one one_lt_two] at h1
    linarith
  have hcnt_jt : (counterBits (2 * j_t.val + 1) : ℝ) ≤ L_stage + 2 := by
    have hle : counterBits (2 * j_t.val + 1) ≤ Nat.clog 2 (2 * X) :=
      Nat.clog_mono_right 2 (by have := j_t.isLt; omega)
    have hX1 : 1 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
    have h1 := clog_two_lt_logb_add_one (show 1 ≤ 2 * X by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one one_lt_two] at h1
    have hleR : (counterBits (2 * j_t.val + 1) : ℝ) ≤ (Nat.clog 2 (2 * X) : ℝ) := by exact_mod_cast hle
    linarith
  have hclog_m' : (Nat.clog 2 (m_slot + 2) : ℝ) ≤ L_stage := hclog_m
  have hcnt_m' : (counterBits m_slot : ℝ) ≤ L_stage := hcnt_m
  dsimp only [Q_max]
  push_cast
  linarith

theorem compiledHashedFeedbackCosted_work_le {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
      ξ_stage hξ hξ1 perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
      (2 : ℝ) ^ (168 : ℕ) * hashedFeedbackRateSpec_of_feedbackInfo.C_hash *
        (((n : ℝ) + 1) * (M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) * ((K : ℝ) + 1) *
          paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage))) ^ (18 : ℕ) *
        ((perCallGates : ℝ) + (perCallOracles : ℝ) + 1) := by
  let q : ℕ := 2 ^ k_q
  have hq2 : 2 ≤ q := by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; dsimp only [q]; omega
  let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
  let hp := mkHashedParams n K M q X W
  let B_total : ℕ := hashedBTotal n K M q X W
  let α_ub : ℝ := (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4
  let r_slot : ℕ := hashedRSlot M q X
  let ξ_slot : ℝ := hashedXiSlot n K M q X W ξ_stage
  let m_slot : ℕ := hashedMSlot n K M q X W ξ_stage
  let p_coin : ℕ := hashedPCoin n K M q X W ξ_stage
  let p_cell : ℕ := hashedPCell n K M q X W ξ_stage
  let callsPerSlot : ℕ := 3 * r_slot * (m_slot + 1) * (2 * M) * (2 * j_t.val + 1) * M
  let W_shot : ℕ → ℕ := fun step_k =>
    let Lk := hashedStepSlots n K M q X W step_k
    let kk := hashedStepBins n K M q X W step_k
    Lk * (8 * kk + callsPerSlot * (perCallGates + 1) +
      3 * r_slot * (m_slot + 1) *
        (2 * M * (Nat.clog 2 (4 * kk) + Nat.clog 2 M + counterBits (2 * j_t.val + 1) + 4) +
          Nat.clog 2 (m_slot + 2) + 4)) +
    Lk * callsPerSlot * perCallOracles +
    (M * (hp.g * hp.s + 1) * (p_coin + 1) +
      Lk * M * (Nat.clog 2 (4 * kk) + p_coin + p_cell + 4) +
      Lk * M * (p_coin + 2))
  let postHHatBitOps : ℕ := B_total * M * (2 ^ 56 * M) * (p_cell + 2)
  let postPeelBitOps : ℕ := M * (p_cell + 2)
  let _ : NeZero M := ⟨by omega⟩
  have hW_nat : CostedBatchProtocol.transcriptWork τ ≤
      (∑ step_k ∈ Finset.range (hp.g * hp.s + 1),
        (if step_k = 0 then hp.s * hp.B else hp.B) * W_shot step_k) +
      postHHatBitOps + postPeelBitOps := by
    unfold compiledHashedFeedbackCosted at τ
    refine CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _
      (C := (∑ step_k ∈ Finset.range (hp.g * hp.s + 1),
          (if step_k = 0 then hp.s * hp.B else hp.B) * W_shot step_k) + postHHatBitOps)
      (fun τ' => ?_) τ
    unfold compiledFeedbackEstCosted at τ'
    refine CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _
      (C := ∑ step_k ∈ Finset.range (hp.g * hp.s + 1),
        (if step_k = 0 then hp.s * hp.B else hp.B) * W_shot step_k)
      (fun τ'' => ?_) τ'
    exact compiledFeedbackPrefixCosted_work_le _ _ _ _ W_shot (fun step_k yp t => by
      rw [compiledHashedShotCosted_work_eq hM hkq hX j_t ξ_stage hξ hξ1
        perCallGates perCallOracles auxQubits _ _ _ _ _ _ _ step_k yp t]) _ le_rfl τ''
  have hW_R : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
      (∑ step_k ∈ Finset.range (hp.g * hp.s + 1),
        ((if step_k = 0 then hp.s * hp.B else hp.B : ℕ) : ℝ) * (W_shot step_k : ℝ)) +
      (postHHatBitOps : ℝ) + (postPeelBitOps : ℝ) := by
    have hcast : ((CostedBatchProtocol.transcriptWork τ : ℕ) : ℝ) ≤
        (((∑ step_k ∈ Finset.range (hp.g * hp.s + 1),
          (if step_k = 0 then hp.s * hp.B else hp.B) * W_shot step_k) +
        postHHatBitOps + postPeelBitOps : ℕ) : ℝ) := by exact_mod_cast hW_nat
    simpa [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] using hcast
  exact hW_R.trans (hashedFeedback_workSum_le hn hM hK hkq hX j_t ξ_stage hξ hξ1 perCallGates perCallOracles)

end CompiledHashedFeedback

/-! ## Section 5: Locked Public Exports (`compiledProbeSpaceStageCosted` + Resource & TV Theorems) -/

section LockedExports

/-- Concrete work-bound leading constant (`≥ 1`) for `compiledProbeSpaceStageCosted`. -/
def spaceStageWorkConst : ℝ := (2 : ℝ) ^ (170 : ℕ)

lemma spaceStageWorkConst_ge_one : 1 ≤ spaceStageWorkConst := by
  unfold spaceStageWorkConst; exact one_le_pow₀ (by norm_num)

/-- Concrete polynomial degree for `compiledProbeSpaceStageCosted_work_le`. -/
def spaceStageWorkDeg : ℕ := 18

/-- **Compiled Space-Optimal CountSketch Stage Protocol (`WUP.GeneralTomography.CompiledSpace`):**
    Short-circuits to `.halt σ 0 0` when `1 ≤ ξ_stage`, and otherwise sequentially executes
    `pilotOrderStatCosted` (`4096 * (1 + k_q)` single-batch pilots matching `pilotOrderStatProto`
    with `TV = 0`) followed by `compiledHashedFeedbackCosted` (deferred-measurement Stinespring
    multi-slot clean simulation + `p_coin`-bit extra coins + `p_cell`-bit offset cells). -/
def compiledProbeSpaceStageCosted {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    CostedBatchProtocol (Fin K → QubitVec n) (PeelingSigns M) 1 :=
  if hξ1 : 1 ≤ ξ_stage then
    .halt σ 0 0
  else
    have hX1 : 1 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
    CostedBatchProtocol.costedBind
      (pilotOrderStatCosted (k_q := k_q) hM hX1 V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits)
      (fun j_t => compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
        ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits)

theorem compiledProbeSpaceStageCosted_copies_real_le {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledProbeSpaceStageCosted hn hM hK hkq hX V hV z p_mid Δ k σ
      ξ_stage hξ perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
      (4096 * (1 + k_q) : ℝ) +
        hashedFeedbackRateSpec_of_feedbackInfo.C_hash * ((2 ^ k_q : ℕ) : ℝ) ^ 2 *
          ((Nat.clog 2 (X ^ 2) : ℝ) + 1) ^ 3 := by
  by_cases hξ1 : 1 ≤ ξ_stage
  · have hP : compiledProbeSpaceStageCosted hn hM hK hkq hX V hV z p_mid Δ k σ
        ξ_stage hξ perCallGates perCallOracles auxQubits = .halt σ 0 0 := by
      unfold compiledProbeSpaceStageCosted; exact dite_eq_left hξ1
    revert τ; rw [hP]; intro ⟨⟩
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    have := hashedFeedbackRateSpec_of_feedbackInfo.hC_hash
    positivity
  · have hX1 : 1 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
    have hP : compiledProbeSpaceStageCosted hn hM hK hkq hX V hV z p_mid Δ k σ
        ξ_stage hξ perCallGates perCallOracles auxQubits =
        CostedBatchProtocol.costedBind
          (pilotOrderStatCosted (k_q := k_q) hM hX1 V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits)
          (fun j_t => compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
            ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits) := by
      unfold compiledProbeSpaceStageCosted; exact dite_eq_right hξ1
    revert τ; rw [hP]; intro τ
    rw [CostedBatchProtocol.costedBind_transcriptCopies, Nat.cast_add]
    set e := CostedBatchProtocol.costedBindTranscriptEquiv
      (pilotOrderStatCosted (k_q := k_q) hM hX1 V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits)
      (fun j_t => compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
        ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits) τ
    have h1 : (CostedBatchProtocol.transcriptCopies e.1 : ℝ) ≤ (4096 * (1 + k_q) : ℝ) := by
      exact_mod_cast pilotOrderStatCosted_copies_le (k_q := k_q) hM hX1 V hV z p_mid Δ k σ
        perCallGates perCallOracles auxQubits e.1
    have h2 := compiledHashedFeedbackCosted_copies_real_le hn hM hK hkq hX V hV z p_mid Δ k σ
      (CostedBatchProtocol.transcriptOut e.1) ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits e.2
    linarith only [h1, h2]

theorem compiledProbeSpaceStageCosted_tvLe {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (ω : MState (Fin K → QubitVec n)) :
    tvDist ((compiledProbeSpaceStageCosted hn hM hK hkq hX V hV z p_mid Δ k σ
        ξ_stage hξ perCallGates perCallOracles auxQubits).protocolLaw ω)
      ((probeSpaceBlockStageProto hn hM hK hkq hX V hV z p_mid Δ k σ
        hashedFeedbackRateSpec_of_feedbackInfo).protocolLaw ω) ≤ ξ_stage := by
  unfold compiledProbeSpaceStageCosted
  split_ifs with hξ1
  · exact (tvDist_le_one _ _).trans hξ1
  · have hX1 : 1 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
    have hcomp_law :
        (CostedBatchProtocol.costedBind
          (pilotOrderStatCosted (k_q := k_q) hM hX1 V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits)
          (fun j_t => compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
            ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits)).protocolLaw ω =
        probMap Prod.snd (probBind
          ((pilotOrderStatCosted (k_q := k_q) hM hX1 V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits).protocolLaw ω)
          (fun j_t => (compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
            ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits).protocolLaw ω)) := by
      change AdaptiveBatchProtocol.outputLaw (CostedBatchProtocol.costedBind _ _).toProtocol
          (AdaptiveBatchProtocol.iidSupply ω) = _
      rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind, outputLaw_protoBind]
      rfl
    rw [hcomp_law]
    unfold probeSpaceBlockStageProto
    change tvDist _ (AdaptiveBatchProtocol.outputLaw (protoBind _ _) (AdaptiveBatchProtocol.iidSupply ω)) ≤ ξ_stage
    rw [outputLaw_protoBind]
    have hpil_eq := pilotOrderStatCosted_protocolLaw (k_q := k_q) hM hX1 V hV z p_mid Δ k σ
      perCallGates perCallOracles auxQubits ω
    dsimp only at hpil_eq
    refine (tvDist_probBind_snd_le (ε_K := ξ_stage) (fun j_t => ?_)).trans ?_
    · exact compiledHashedFeedbackCosted_tvLe hn hM hK hkq hX V hV z p_mid Δ k σ j_t
        ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits ω _
    · change tvDist _ (AdaptiveBatchProtocol.protocolLaw (pilotOrderStatProto _ _ _ hX1 k_q) ω) + ξ_stage ≤ ξ_stage
      rw [hpil_eq]; simp [tvDist]

theorem compiledProbeSpaceStageCosted_peakQubits_le {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledProbeSpaceStageCosted hn hM hK hkq hX V hV z p_mid Δ k σ
      ξ_stage hξ perCallGates perCallOracles auxQubits).Transcript) :
    let g_X : ℕ := Nat.clog 2 (X ^ 2)
    let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K + Nat.ceil (Real.logb 2
      (hashedFeedbackRateSpec_of_feedbackInfo.C_star * ((2 ^ k_q : ℕ) : ℝ) * ((g_X : ℝ) + 1))))
    (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
      ((n * K : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + (auxQubits : ℝ) +
        64 * (paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage)) + 1) := by
  intro g_X k_bins_ub
  by_cases hξ1 : 1 ≤ ξ_stage
  · have hP : compiledProbeSpaceStageCosted hn hM hK hkq hX V hV z p_mid Δ k σ
        ξ_stage hξ perCallGates perCallOracles auxQubits = .halt σ 0 0 := by
      unfold compiledProbeSpaceStageCosted; exact dite_eq_left hξ1
    revert τ; rw [hP]; intro ⟨⟩
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    have := paperLog_ge_one (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage))
    positivity
  · have hX1 : 1 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
    have hP : compiledProbeSpaceStageCosted hn hM hK hkq hX V hV z p_mid Δ k σ
        ξ_stage hξ perCallGates perCallOracles auxQubits =
        CostedBatchProtocol.costedBind
          (pilotOrderStatCosted (k_q := k_q) hM hX1 V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits)
          (fun j_t => compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
            ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits) := by
      unfold compiledProbeSpaceStageCosted; exact dite_eq_right hξ1
    revert τ; rw [hP]; intro τ
    rw [CostedBatchProtocol.costedBind_transcriptPeakQubits, Nat.cast_max]
    set e := CostedBatchProtocol.costedBindTranscriptEquiv
      (pilotOrderStatCosted (k_q := k_q) hM hX1 V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits)
      (fun j_t => compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
        ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits) τ
    refine max_le ?_ ?_
    · have hpil : (CostedBatchProtocol.transcriptPeakQubits e.1 : ℝ) ≤
          ((n * K : ℕ) : ℝ) + (auxQubits : ℝ) + (Nat.clog 2 M : ℝ) + 1 := by
        have h := pilotOrderStatCosted_peakQubits_le (k_q := k_q) hM hX1 V hV z p_mid Δ k σ
          perCallGates perCallOracles auxQubits e.1
        have hR : (CostedBatchProtocol.transcriptPeakQubits e.1 : ℝ) ≤
            ((n * K + auxQubits + Nat.clog 2 M + 1 : ℕ) : ℝ) := by exact_mod_cast h
        simpa [Nat.cast_add] using hR
      have hL := stageLog_bounds hM hkq hX hξ (lt_of_not_ge hξ1)
      have hclogM : (Nat.clog 2 M : ℝ) ≤
          paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage)) + 1 :=
        (clog_two_lt_logb_add_one hM).trans (by linarith only [hL.2.2.1])
      have hL13 : 13 ≤ paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage)) := hL.1
      have hkb_nn : (0 : ℝ) ≤ (k_bins_ub : ℝ) := Nat.cast_nonneg _
      linarith only [hpil, hclogM, hL13, hkb_nn]
    · exact compiledHashedFeedbackCosted_peakQubits_le hn hM hK hkq hX V hV z p_mid Δ k σ
        (CostedBatchProtocol.transcriptOut e.1) ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits e.2

theorem compiledProbeSpaceStageCosted_work_le {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (compiledProbeSpaceStageCosted hn hM hK hkq hX V hV z p_mid Δ k σ
      ξ_stage hξ perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
      spaceStageWorkConst * hashedFeedbackRateSpec_of_feedbackInfo.C_hash *
        (((n : ℝ) + 1) * (M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) * ((K : ℝ) + 1) *
          paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage))) ^ spaceStageWorkDeg *
        ((perCallGates : ℝ) + (perCallOracles : ℝ) + 1) := by
  by_cases hξ1 : 1 ≤ ξ_stage
  · have hP : compiledProbeSpaceStageCosted hn hM hK hkq hX V hV z p_mid Δ k σ
        ξ_stage hξ perCallGates perCallOracles auxQubits = .halt σ 0 0 := by
      unfold compiledProbeSpaceStageCosted; exact dite_eq_left hξ1
    revert τ; rw [hP]; intro ⟨⟩
    change ((0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    have := spaceStageWorkConst_ge_one
    have := hashedFeedbackRateSpec_of_feedbackInfo.hC_hash
    have := paperLog_ge_one (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage))
    positivity
  · have hX1 : 1 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
    have hP : compiledProbeSpaceStageCosted hn hM hK hkq hX V hV z p_mid Δ k σ
        ξ_stage hξ perCallGates perCallOracles auxQubits =
        CostedBatchProtocol.costedBind
          (pilotOrderStatCosted (k_q := k_q) hM hX1 V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits)
          (fun j_t => compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
            ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits) := by
      unfold compiledProbeSpaceStageCosted; exact dite_eq_right hξ1
    revert τ; rw [hP]; intro τ
    rw [CostedBatchProtocol.costedBind_transcriptWork, Nat.cast_add]
    let e := CostedBatchProtocol.costedBindTranscriptEquiv
      (pilotOrderStatCosted (k_q := k_q) hM hX1 V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits)
      (fun j_t => compiledHashedFeedbackCosted hn hM hK hkq hX V hV z p_mid Δ k σ j_t
        ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits) τ
    let q : ℕ := 2 ^ k_q
    let L_stage : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    let P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (X : ℝ) * (q : ℝ) * ((K : ℝ) + 1) * L_stage
    let G : ℝ := (perCallGates : ℝ) + (perCallOracles : ℝ) + 1
    have hL := stageLog_bounds hM hkq hX hξ (lt_of_not_ge hξ1)
    have hLM : Real.logb 2 (M : ℝ) ≤ L_stage := hL.2.2.1
    have hLX : Real.logb 2 (X : ℝ) ≤ L_stage := hL.2.2.2.1
    have hG1 : (1 : ℝ) ≤ G := by
      dsimp only [G]
      linarith only [Nat.cast_nonneg (α := ℝ) perCallGates, Nat.cast_nonneg (α := ℝ) perCallOracles]
    obtain ⟨hP1, hM_P, hX_P, hq_P, hL_P⟩ := stagePoly_factor_bounds (n := n) (K := K) hM hkq hX hξ (lt_of_not_ge hξ1)
    have hpil_W : (CostedBatchProtocol.transcriptWork e.1 : ℝ) ≤
        (2 : ℝ) ^ (25 : ℕ) * hashedFeedbackRateSpec_of_feedbackInfo.C_hash * P ^ (18 : ℕ) * G := by
      have hnat := pilotOrderStatCosted_work_le (k_q := k_q) hM hX1 V hV z p_mid Δ k σ
        perCallGates perCallOracles auxQubits e.1
      have hR : (CostedBatchProtocol.transcriptWork e.1 : ℝ) ≤
          4096 * (1 + (k_q : ℝ)) *
            ((X : ℝ) * (M : ℝ) * ((perCallGates : ℝ) + 16 * ((Nat.clog 2 M : ℝ) + 1)) +
             (X : ℝ) * (M : ℝ) * (perCallOracles : ℝ) +
             (X : ℝ) * ((Nat.clog 2 M : ℝ) + 1)) +
          4096 * (1 + (k_q : ℝ)) * (X : ℝ) * ((Nat.clog 2 X : ℝ) + 1) := by
        have hcast : ((CostedBatchProtocol.transcriptWork e.1 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hnat
        simpa [Nat.cast_add, Nat.cast_mul] using hcast
      have hkq_P : 1 + (k_q : ℝ) ≤ 2 * P := by
        have h1 : k_q ≤ q := Nat.lt_two_pow_self.le
        have h1R : (k_q : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
        linarith only [h1R, hq_P, hP1]
      have hclM : (Nat.clog 2 M : ℝ) + 1 ≤ 3 * P := by
        have h1 : (Nat.clog 2 M : ℝ) ≤ L_stage + 1 := (clog_two_lt_logb_add_one hM).trans (by linarith only [hLM])
        linarith only [h1, hP1, hL_P]
      have hclX : (Nat.clog 2 X : ℝ) + 1 ≤ 3 * P := by
        have h1 : (Nat.clog 2 X : ℝ) ≤ L_stage + 1 := (clog_two_lt_logb_add_one hX1).trans (by linarith only [hLX])
        linarith only [h1, hP1, hL_P]
      exact pilotWork_poly_le hP1 hG1 hashedFeedbackRateSpec_of_feedbackInfo.hC_hash
        (Nat.cast_nonneg M) (Nat.cast_nonneg X) (Nat.cast_nonneg k_q)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rfl hM_P hX_P hkq_P hclM hclX hR
    have hfb_W := compiledHashedFeedbackCosted_work_le hn hM hK hkq hX V hV z p_mid Δ k σ
      (CostedBatchProtocol.transcriptOut e.1) ξ_stage hξ (lt_of_not_ge hξ1) perCallGates perCallOracles auxQubits e.2
    change (CostedBatchProtocol.transcriptWork e.2 : ℝ) ≤
      (2 : ℝ) ^ (168 : ℕ) * hashedFeedbackRateSpec_of_feedbackInfo.C_hash * P ^ (18 : ℕ) * G at hfb_W
    change (CostedBatchProtocol.transcriptWork e.1 : ℝ) + (CostedBatchProtocol.transcriptWork e.2 : ℝ) ≤
      spaceStageWorkConst * hashedFeedbackRateSpec_of_feedbackInfo.C_hash * P ^ spaceStageWorkDeg * G
    unfold spaceStageWorkConst spaceStageWorkDeg
    have hP_nn : 0 ≤ P := by linarith only [hP1]
    have hG_nn : 0 ≤ G := by linarith only [hG1]
    have hCh1 : 0 ≤ hashedFeedbackRateSpec_of_feedbackInfo.C_hash :=
      le_trans zero_le_one hashedFeedbackRateSpec_of_feedbackInfo.hC_hash
    have hcoeff : (2 : ℝ) ^ (25 : ℕ) + (2 : ℝ) ^ (168 : ℕ) ≤ (2 : ℝ) ^ (170 : ℕ) :=
      space_two_pow_add_le (a := 25) (b := 168) (c := 170) (by omega) (by omega)
    have hnn : 0 ≤ hashedFeedbackRateSpec_of_feedbackInfo.C_hash * P ^ (18 : ℕ) * G :=
      mul_nonneg (mul_nonneg hCh1 (pow_nonneg hP_nn 18)) hG_nn
    have h1 : (CostedBatchProtocol.transcriptWork e.1 : ℝ) ≤
        (2 : ℝ) ^ (25 : ℕ) * (hashedFeedbackRateSpec_of_feedbackInfo.C_hash * P ^ (18 : ℕ) * G) := by
      simpa only [mul_assoc] using hpil_W
    have h2 : (CostedBatchProtocol.transcriptWork e.2 : ℝ) ≤
        (2 : ℝ) ^ (168 : ℕ) * (hashedFeedbackRateSpec_of_feedbackInfo.C_hash * P ^ (18 : ℕ) * G) := by
      simpa only [mul_assoc] using hfb_W
    simpa only [mul_assoc] using space_add_mul_le_of_coeff h1 h2 hcoeff hnn

end LockedExports

end

end WUP.GeneralTomography
